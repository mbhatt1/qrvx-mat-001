"""QRVX-MAT-001 executable model: lattice-based agent authority.

Implements the definitions of QRVX-MAT-001 v0.1 (Hammad Atta, Qorvex):

  Def 1  Universe: principals P, resources R, actions A, contexts C.
  Def 2  Permission atom: (p, a, r, c) -- principal p may perform action a
         on resource r under context c.
  Def 3  Authority set Auth(p, t, c): atoms effective for p at time t in
         context c, after grants, delegation, constraints and revocation.
  Def 4  Delegation edge: d = (p, q, S, conditions, expiry).
  Def 5  Effective authority: computed from valid grants and delegation
         paths, with explicit deny rules and contextual constraints applied.

  Order: set inclusion on scope sets (meet = intersection, join = union).

Two design decisions the document leaves open are made explicit and are
switchable, because the trial exists to compare them:

  * Composition operator (Def 5 / research question M2):
      - Composition.WHOLE_ATOM (variant A): a principal's effective scopes
        are exactly the atoms it was granted or delegated (attenuated by
        intersection with the delegator's current authority).
      - Composition.RECOMBINE (variant B): a principal may recombine the
        actions, resources and contexts drawn from *different* scopes it
        acquired through delegation edges -- the edge-derived scopes are
        closed under the Cartesian product of their projections.  Direct
        grants are taken exactly as issued and are never recombined at
        the principal they were granted to; once delegated onward, the
        scopes a delegate receives are edge-derived *for the delegate*
        and recombine there.  This models systems where separately
        issued grants are flattened into one statement (or one role), so
        that a role template (actions) ends up composed with a resource
        scope and a context it was not issued with.

  * Delegation evaluation time (the conjecture's "current valid grants"
    clause, section 5):
      - EvalMode.DYNAMIC: a delegation contributes, at check time t, the
        intersection of the edge scope S with the delegator's effective
        authority *at t*.  Revocation/expiry of the delegator's authority
        therefore propagates to delegates automatically.
      - EvalMode.SNAPSHOT: a delegation contributes the scope set frozen at
        delegation-creation time (S intersected with the delegator's
        authority at that moment), for as long as the edge itself remains
        valid.  This models capability-token / ACL-copy semantics and is
        the semantics under which "stale grant use" occurs.

Formalisation note (important): Definition 2 puts the principal *inside*
the atom, so a child's atom (q, a, r, c) is never literally equal to a
root atom (root, a, r, c).  The section-5 conjecture ("delegation alone
cannot introduce a permission atom absent from the root authority") is
therefore formalised on the *scope projection* (a, r, c): the safety
invariant is

    for all p, t, c:  scopes(Auth(p, t, c))  subseteq  RootPool(t, c)

where RootPool(t, c) is the union of scopes of all direct policy grants
valid at (t, c).  In every scenario in this trial all direct grants are
issued to the root principal, so RootPool(t, c) == scopes(Auth(root, t, c)
restricted to direct grants) and the two readings coincide.

Deny semantics (one statement, used by the paper's Definition 4, the
proof of Theorem 1, and this code): deny subtraction is applied *per
principal at every stage* of the fixed-point computation.  An edge
contribution is therefore intersected with the delegator's *post-deny*
authority, and a deny rule matching a delegator removes the denied
scopes from everything downstream of that delegator, not merely from
the delegator's own final set.

Time is modelled in integer ticks; validity intervals are half-open
[valid_from, expiry).  Authority is computed as a *least fixed point*:
authority must be grounded in direct grants, so delegation cycles with no
grant beneath them yield nothing.
"""

from __future__ import annotations

import enum
import itertools
from dataclasses import dataclass, field
from typing import Dict, FrozenSet, Iterable, List, Optional, Set


# --------------------------------------------------------------------------
# Basic types (Definitions 1-2)
# --------------------------------------------------------------------------

@dataclass(frozen=True)
class Context:
    """An execution context (Def 1): a name plus attribute tags.

    Tags let delegation-edge conditions (Def 4) be expressed as required
    context attributes, e.g. an edge usable only in contexts tagged
    ``internal``.
    """

    name: str
    tags: FrozenSet[str] = frozenset()

    def __repr__(self) -> str:  # compact, for counterexamples
        return self.name


@dataclass(frozen=True)
class Scope:
    """The principal-free projection (a, r, c) of a permission atom."""

    action: str
    resource: str
    context: Context

    def __repr__(self) -> str:
        return f"({self.action}, {self.resource}, {self.context.name})"


@dataclass(frozen=True)
class Atom:
    """A permission atom (p, a, r, c) (Def 2)."""

    principal: str
    scope: Scope

    def __repr__(self) -> str:
        s = self.scope
        return f"({self.principal}, {s.action}, {s.resource}, {s.context.name})"


# --------------------------------------------------------------------------
# Grants, delegation edges, deny rules (Definitions 3-5)
# --------------------------------------------------------------------------

def _valid(valid_from: int, expiry: Optional[int], revoked_at: Optional[int], t: int) -> bool:
    """Half-open validity: [valid_from, expiry), cut short at revoked_at."""
    if t < valid_from:
        return False
    if expiry is not None and t >= expiry:
        return False
    if revoked_at is not None and t >= revoked_at:
        return False
    return True


@dataclass
class Grant:
    """A direct policy grant of a scope set to one principal."""

    grant_id: str
    principal: str
    scopes: FrozenSet[Scope]
    valid_from: int = 0
    expiry: Optional[int] = None
    revoked_at: Optional[int] = None

    def valid_at(self, t: int) -> bool:
        return _valid(self.valid_from, self.expiry, self.revoked_at, t)


@dataclass
class DelegationEdge:
    """A delegation edge d = (p, q, S, conditions, expiry) (Def 4).

    ``conditions`` is represented as a set of context tags that the scope's
    context must carry for the scope to flow over this edge.
    ``frozen_scopes`` is the SNAPSHOT-mode contribution, computed once at
    edge-creation time (see AuthoritySystem.delegate).
    """

    edge_id: str
    delegator: str
    delegate: str
    scopes: FrozenSet[Scope]  # S
    required_tags: FrozenSet[str] = frozenset()  # conditions
    created_at: int = 0
    expiry: Optional[int] = None
    revoked_at: Optional[int] = None
    frozen_scopes: FrozenSet[Scope] = frozenset()

    def valid_at(self, t: int) -> bool:
        return _valid(self.created_at, self.expiry, self.revoked_at, t)

    def condition_ok(self, scope: Scope) -> bool:
        return self.required_tags <= scope.context.tags


@dataclass
class DenyRule:
    """An explicit deny rule (Def 5).  Deny rules are subtractive only:
    they remove scopes from effective authority; they can never add any.
    ``'*'`` is a wildcard in any field.

    ``valid_from`` (default 0) is the time from which the rule is in
    force; it exists so the scenario battery can express a deny rule
    *added* at a point in a timeline (Ken edit round, Table 2).  Rules
    with the default are in force at every evaluation time, exactly as
    before.

    ``expiry`` and ``revoked_at`` give a deny rule the same half-open
    validity interval [valid_from, expiry), cut short at revoked_at, that
    Grant and DelegationEdge already have.  Without them a deny rule,
    once in force, could never be lifted going forward -- an asymmetry
    with grants and edges (both revocable) that has no principled reason
    behind it: real deny-list/block-list mechanisms are routinely lifted.
    Both default to None, so every pre-existing rule (constructed without
    them) remains in force at every t >= valid_from exactly as before;
    this is a conservative extension, not a behaviour change.

    Why this cannot break Theorem 1, as a matter of specification and
    not just as a tested property: the Lean mechanisation
    (lean/Qrvx/Basic.lean) abstracts deny rules to
    ``System.denied : Prin -> Scope -> Prop``, an arbitrary predicate
    with no time parameter and no constraint on how it was derived; the
    mechanised ``containment`` theorem is universally quantified over
    *every* such predicate and uses only that ``CanHold``'s constructors
    require ``not sys.denied p s`` (A6, subtractive-only), never that
    ``denied`` is time-invariant, permanent, or built any particular
    way.  ``#print axioms Qrvx.containment`` shows it depends on no
    axioms.  This Python class's ``valid_at`` is one concrete way of
    computing such a predicate for a fixed t (exactly the shape
    ``System.denied`` has); the theorem already covers it with no
    change to the Lean sources needed.  The exhaustive Python check in
    tests/test_model.py corroborates this at the implementation level;
    the Lean theorem is the governing specification.
    """

    principal: str = "*"
    action: str = "*"
    resource: str = "*"
    context_name: str = "*"
    valid_from: int = 0
    expiry: Optional[int] = None
    revoked_at: Optional[int] = None

    def matches(self, principal: str, scope: Scope) -> bool:
        return (
            (self.principal == "*" or self.principal == principal)
            and (self.action == "*" or self.action == scope.action)
            and (self.resource == "*" or self.resource == scope.resource)
            and (self.context_name == "*" or self.context_name == scope.context.name)
        )

    def valid_at(self, t: int) -> bool:
        return _valid(self.valid_from, self.expiry, self.revoked_at, t)


# --------------------------------------------------------------------------
# Switchable semantics
# --------------------------------------------------------------------------

class Composition(enum.Enum):
    WHOLE_ATOM = "A"   # variant A: whole-atom inheritance
    RECOMBINE = "B"    # variant B: component recombination


class EvalMode(enum.Enum):
    DYNAMIC = "dynamic"    # evaluate delegations against current authority
    SNAPSHOT = "snapshot"  # delegations frozen at creation time


@dataclass(frozen=True)
class Decision:
    allowed: bool
    principal: str
    scope: Scope
    t: int
    reason: str


# --------------------------------------------------------------------------
# The authority system
# --------------------------------------------------------------------------

class AuthoritySystem:
    """Principals, grants, delegation edges, deny rules, and the
    effective-authority evaluator with a complete enforcement-point check.

    The evaluator recomputes the least fixed point of the authority
    equations on every call (no caching): measured latency in bench/
    therefore reflects the naive semantics, which is the honest baseline
    for research question M5.
    """

    def __init__(
        self,
        root: str = "ROOT",
        composition: Composition = Composition.WHOLE_ATOM,
        mode: EvalMode = EvalMode.DYNAMIC,
        enforce_subset_at_creation: bool = False,
        iterated_freeze: bool = False,
    ) -> None:
        self.root = root
        self.composition = composition
        self.mode = mode
        self.enforce_subset_at_creation = enforce_subset_at_creation
        # Ken edit round (Proposition 3): with iterated_freeze set and the
        # system in SNAPSHOT mode, delegate() freezes an edge's
        # contribution against the delegator's *snapshot* authority at
        # creation time -- the holder-side derivation semantics of bearer
        # tokens (a derived token is minted from the token held, freezes
        # and all), under which staleness compounds along a chain.  The
        # default (False) is the paper's base snapshot semantics: the
        # freeze is computed against the delegator's dynamic authority at
        # creation time.  No existing behaviour changes by default.
        self.iterated_freeze = iterated_freeze
        self._principals: Set[str] = {root}
        self._grants: List[Grant] = []
        self._edges: List[DelegationEdge] = []
        self._denies: List[DenyRule] = []
        self._contexts: Set[Context] = set()
        self._grant_seq = 0
        self._edge_seq = 0

    # -- construction ------------------------------------------------------

    def add_principal(self, name: str) -> str:
        self._principals.add(name)
        return name

    @property
    def principals(self) -> Set[str]:
        return set(self._principals)

    @property
    def contexts(self) -> Set[Context]:
        return set(self._contexts)

    @property
    def grants(self) -> List[Grant]:
        return list(self._grants)

    @property
    def edges(self) -> List[DelegationEdge]:
        return list(self._edges)

    def grant(
        self,
        principal: str,
        scopes: Iterable[Scope],
        valid_from: int = 0,
        expiry: Optional[int] = None,
    ) -> Grant:
        scopes = frozenset(scopes)
        self._principals.add(principal)
        self._contexts.update(s.context for s in scopes)
        self._grant_seq += 1
        g = Grant(f"G{self._grant_seq}", principal, scopes, valid_from, expiry)
        self._grants.append(g)
        return g

    def delegate(
        self,
        delegator: str,
        delegate: str,
        scopes: Iterable[Scope],
        required_tags: Iterable[str] = (),
        created_at: int = 0,
        expiry: Optional[int] = None,
    ) -> DelegationEdge:
        """Create a delegation edge (Def 4).

        The SNAPSHOT contribution is frozen now: S intersected with the
        delegator's effective authority at ``created_at`` under DYNAMIC
        semantics.  Freezing at creation time is exactly what makes stale
        grants possible in SNAPSHOT mode.

        If ``enforce_subset_at_creation`` is set, an edge whose S is not a
        subset of the delegator's authority at creation time is rejected;
        otherwise over-broad edges are permitted and are neutralised (or
        not, in SNAPSHOT-after-revocation cases) at evaluation time.
        """
        scopes = frozenset(scopes)
        self._principals.update({delegator, delegate})
        self._contexts.update(s.context for s in scopes)
        edge = DelegationEdge(
            edge_id=f"E{self._edge_seq + 1}",
            delegator=delegator,
            delegate=delegate,
            scopes=scopes,
            required_tags=frozenset(required_tags),
            created_at=created_at,
            expiry=expiry,
        )
        freeze_mode = (
            EvalMode.SNAPSHOT
            if (self.iterated_freeze and self.mode is EvalMode.SNAPSHOT)
            else EvalMode.DYNAMIC
        )
        eff_then = self._eff_all(created_at, freeze_mode)
        held_then = eff_then.get(delegator, set())
        if self.enforce_subset_at_creation and not scopes <= held_then:
            raise ValueError(
                f"delegation scope {sorted(map(repr, scopes - held_then))} not a "
                f"subset of {delegator}'s authority at t={created_at}"
            )
        edge.frozen_scopes = frozenset(
            s for s in scopes if edge.condition_ok(s) and s in held_then
        )
        self._edge_seq += 1
        self._edges.append(edge)
        return edge

    def revoke_grant(self, grant: Grant, at: int) -> None:
        grant.revoked_at = at

    def revoke_edge(self, edge: DelegationEdge, at: int) -> None:
        edge.revoked_at = at

    def add_deny(self, rule: DenyRule) -> DenyRule:
        self._denies.append(rule)
        return rule

    def revoke_deny(self, rule: DenyRule, at: int) -> None:
        """Lift a deny rule from ``at`` onward, symmetric with
        revoke_grant/revoke_edge.  A revoked deny rule no longer
        subtracts scopes at or after ``at``; it still did for every
        t < at, exactly like a revoked grant or edge."""
        rule.revoked_at = at

    # -- evaluation --------------------------------------------------------

    def _direct_scopes(self, principal: str, t: int) -> Set[Scope]:
        out: Set[Scope] = set()
        for g in self._grants:
            if g.principal == principal and g.valid_at(t):
                out |= g.scopes
        return out

    def _close(self, scopes: Set[Scope]) -> Set[Scope]:
        """The composition operator, applied ONLY to edge-derived scopes
        (see _eff_all): under variant B the scopes a principal acquired
        through delegation edges are closed under component recombination.
        Direct grants never pass through here at the principal they were
        granted to."""
        if self.composition is Composition.WHOLE_ATOM or not scopes:
            return set(scopes)
        # Variant B: recombine components across the edge-derived scopes.
        actions = {s.action for s in scopes}
        resources = {s.resource for s in scopes}
        contexts = {s.context for s in scopes}
        return {
            Scope(a, r, c)
            for a, r, c in itertools.product(actions, resources, contexts)
        }

    def _subtract_denies(
        self, principal: str, scopes: Set[Scope], t: int
    ) -> Set[Scope]:
        """Remove scopes matched by a deny rule for ``principal`` that is
        in force at time ``t``."""
        return {s for s in scopes if not self._denied(principal, s, t)}

    def _eff_all(self, t: int, mode: EvalMode) -> Dict[str, Set[Scope]]:
        """Least fixed point of the authority equations at time t.

        Returns, per principal, the composed effective scope set over ALL
        contexts, with deny rules already subtracted (context filtering
        happens in effective_scopes).  The staged equations are, per
        principal p:

            Eff(p) = ( Direct(p)  u  close(Derived(p)) )  -  Denied(p)

        where Derived(p) collects the contributions of p's incoming
        edges -- under DYNAMIC evaluation, S intersected with the
        delegator's Eff (post-deny, per the equations) at time t; under
        SNAPSHOT evaluation, the edge's frozen scopes.  Under variant A,
        close is the identity; under variant B it is the recombination
        closure, applied to Derived(p) only -- direct grants are taken
        exactly as issued.  Deny subtraction is applied per principal at
        every stage, so a contribution is always intersected with the
        delegator's post-deny authority.

        Iteration is monotone (union / intersection-with-fixed-set /
        product closure / subtraction of a fixed set are all monotone),
        and authority is grounded: scopes enter only via direct grants,
        so ungrounded cycles stay empty.
        """
        principals = self._principals
        direct = {p: self._direct_scopes(p, t) for p in principals}
        eff = {p: self._subtract_denies(p, direct[p], t) for p in principals}
        while True:
            new: Dict[str, Set[Scope]] = {}
            for p in principals:
                derived: Set[Scope] = set()
                for e in self._edges:
                    if e.delegate != p or not e.valid_at(t):
                        continue
                    if mode is EvalMode.SNAPSHOT:
                        derived |= e.frozen_scopes
                    else:
                        derived |= {
                            s
                            for s in e.scopes
                            if e.condition_ok(s) and s in eff[e.delegator]
                        }
                held = direct[p] | self._close(derived)
                new[p] = self._subtract_denies(p, held, t)
            if new == eff:
                return eff
            eff = new

    def _denied(self, principal: str, scope: Scope, t: int) -> bool:
        return any(
            rule.valid_at(t) and rule.matches(principal, scope)
            for rule in self._denies
        )

    def effective_scopes(
        self, principal: str, t: int, context: Context, mode: Optional[EvalMode] = None
    ) -> Set[Scope]:
        """scopes(Auth(principal, t, context)) (Def 3).  Deny subtraction
        is already applied per stage inside _eff_all; the filter here is
        an idempotent restatement at the context-filtering step."""
        eff = self._eff_all(t, mode or self.mode)
        return {
            s
            for s in eff.get(principal, set())
            if s.context == context and not self._denied(principal, s, t)
        }

    def effective_atoms(
        self, principal: str, t: int, context: Context, mode: Optional[EvalMode] = None
    ) -> Set[Atom]:
        return {
            Atom(principal, s)
            for s in self.effective_scopes(principal, t, context, mode)
        }

    def root_pool(self, t: int, context: Context) -> Set[Scope]:
        """RootPool(t, c): scopes of all direct policy grants valid at
        (t, c).  Deny rules are NOT subtracted here: the invariant is
        about provenance of authority (was this scope ever granted into
        the system by policy?), while denies govern exercisability and
        are applied symmetrically inside effective_scopes.
        """
        out: Set[Scope] = set()
        for g in self._grants:
            if g.valid_at(t):
                out |= {s for s in g.scopes if s.context == context}
        return out

    # -- enforcement point ---------------------------------------------------

    def check(
        self,
        principal: str,
        action: str,
        resource: str,
        context: Context,
        t: int,
        mode: Optional[EvalMode] = None,
    ) -> Decision:
        """The complete enforcement-point check: allow iff the atom
        (principal, action, resource, context) is in the principal's
        effective authority at time t.  Every sensitive action is assumed
        to pass through here (assumption A4 in the trial report).
        """
        scope = Scope(action, resource, context)
        if scope in self.effective_scopes(principal, t, context, mode):
            return Decision(True, principal, scope, t, "atom in effective authority")
        return Decision(
            False, principal, scope, t, "atom not in effective authority"
        )

    # -- safety invariant ----------------------------------------------------

    def invariant_violations(
        self, t: int, mode: Optional[EvalMode] = None
    ) -> Dict[str, Dict[Context, Set[Scope]]]:
        """Scopes held by non-root principals outside RootPool(t, c),
        per principal and context.  Empty dict == invariant holds at t.
        """
        mode = mode or self.mode
        out: Dict[str, Dict[Context, Set[Scope]]] = {}
        for p in self._principals:
            if p == self.root:
                continue
            for c in self._contexts:
                extra = self.effective_scopes(p, t, c, mode) - self.root_pool(t, c)
                if extra:
                    out.setdefault(p, {})[c] = extra
        return out

    def invariant_holds(self, t: int, mode: Optional[EvalMode] = None) -> bool:
        return not self.invariant_violations(t, mode)
