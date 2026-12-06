"""Provenance extension of the QRVX-MAT-001 executable model.

Motivation (trial report section 7; CONFLUX-CLOSE-READ.md): the base
model's enforcement check has signature check(p, a, r, c, t).  It has no
requester, provenance, or purpose parameter, so "on behalf of" is
inexpressible: a deputy's own authorised use of an atom and the same use
induced by an unauthorised third party are the *same input* to the
check, and the confused-deputy scenario therefore "holds" in the base
model only in the vacuous sense that the invariant cannot see the
attack.  Conflux (arXiv:2611.08768) fixes this for *influence* by
intersecting the permissions of every influencing principal, but
explicitly excludes delegation chains from its theorem.  This module
imports that intersection idea into the delegation-chain setting.

Design
------
An authority *entry* is a pair (scope, chain):

  * ``chain`` is a tuple of principals (g, ..., holder): the ordered
    chain of principals through which this scope genuinely flowed,
    rooted at the original grounding principal g (the recipient of the
    direct policy grant) and ending at the current holder.  A direct
    grant to p creates entries with chain (p,).
  * ``chain is None`` marks an *ungrounded* entry: a scope manufactured
    locally by variant-B recombination.  It never travelled any
    delegation path; ungroundedness is hereditary (it propagates over
    delegation edges unchanged, like a taint).

Chains are constructed ONLY by the evaluator, from recorded grants and
edges, during the least-fixed-point computation.  No API accepts a
chain from a caller for the purpose of *acquiring* authority; a caller
may *present* an entry (``exercise_entry``), but the system recomputes
the genuine entry set and accepts the presentation only on exact
equality (``verify_entry``).  Truncating, extending, or fabricating a
chain therefore fails verification by construction.

Evaluation semantics mirror the base model exactly:

  * DYNAMIC: an edge contributes, at check time, the delegator's
    current entries whose scopes lie in the edge scope S (conditions
    applied), each extended by the delegate.  To keep the fixed point
    finite, an extension that would revisit a principal already in the
    chain is skipped: any scope reaching a holder does so via a simple
    path (a path with a cycle excised still carries the scope, because
    flow along the prefix already delivers it), so no scope is lost.
  * SNAPSHOT: an edge contributes its *frozen entries* -- the
    delegator's DYNAMIC entries at edge-creation time, restricted to S
    -- each extended by the delegate, for as long as the edge is valid.
    This mirrors the base model's frozen scopes one-for-one.

The scope projection of provenance authority is *identical* to the base
model's effective authority (proven by construction and verified
empirically in bench/measure_provenance.py): provenance is conservative
metadata.  It neither creates nor destroys scopes, which is why it
cannot -- and does not -- repair the two invariant breaks of the base
trial (recombination, snapshot evaluation).  What it adds is a second,
orthogonal enforcement question: not "may the actor do this?" but "may
the actor do this *for this requester*?"

The provenance-bound check
--------------------------
``check_on_behalf_of(actor, a, r, c, t, requester)`` allows iff

  (a) the actor holds a *genuine* entry for the atom (chain is not None
      and verifies), i.e. the atom is in the actor's effective
      authority via a real delegation path; and
  (b) the requester likewise holds a *genuine* entry for the atom at t
      -- the intersection rule, strengthened: authority exercised on
      behalf of a principal may not exceed what that principal could
      itself exercise *genuinely*.  Mere presence of the atom in the
      requester's scope projection does not suffice, because ungrounded
      (recombined) entries project too; a requester whose own authority
      for the atom is manufactured cannot authorise a deputy's genuine
      exercise of it.  requester == actor satisfies (b) via (a)
      (acting on one's own behalf).

Consequences, all demonstrated by executed tests:

  * Confused deputy: DEPUTY acting at LOW's inducement is DENIED
    (LOW holds nothing); DEPUTY acting for itself or for ROOT is
    ALLOWED.  The base check allows all three indistinguishably.
  * Recombined authority (chain None) can never be exercised on behalf
    of anyone, including the holder itself -- but it still *exists* in
    the holder's scope projection, so INV still breaks exactly as
    before.  Provenance exposes ungrounded authority at the
    on-behalf enforcement point; it does not remove it.
  * Stale snapshot authority keeps its genuine chain, and its holder
    may still exercise it on its own behalf (INV still breaks); but a
    requester whose own authority has expired is denied, so provenance
    masks the *induced* use of stale authority without restoring the
    invariant.
"""

from __future__ import annotations

from dataclasses import dataclass
from typing import Dict, FrozenSet, Iterable, Optional, Set, Tuple

from .model import (
    AuthoritySystem,
    Composition,
    Context,
    Decision,
    DelegationEdge,
    EvalMode,
    Scope,
)

Chain = Optional[Tuple[str, ...]]


@dataclass(frozen=True)
class ProvEntry:
    """An authority entry: a scope plus its provenance chain.

    ``chain`` is the ordered tuple of principals through which the
    scope flowed, from the grounding principal (direct-grant recipient)
    to the holder.  ``chain is None`` means the scope is ungrounded:
    manufactured by local recombination, never delegated.
    """

    scope: Scope
    chain: Chain

    def __repr__(self) -> str:
        if self.chain is None:
            return f"{self.scope!r} via <ungrounded>"
        return f"{self.scope!r} via {' -> '.join(self.chain)}"


class ProvenanceSystem(AuthoritySystem):
    """AuthoritySystem extended with provenance-carrying entries.

    The base class is untouched: grants, edges, deny rules, the
    provenance-free ``check()`` and the scope-level invariant all behave
    exactly as in the original trial.  This subclass adds the entry
    evaluator and the provenance-bound enforcement points.
    """

    def __init__(self, *args, **kwargs) -> None:
        super().__init__(*args, **kwargs)
        # Frozen SNAPSHOT contributions, keyed by edge_id.  Stored here
        # rather than on the edge, keeping entry state in this module.
        self._frozen_entries: Dict[str, FrozenSet[ProvEntry]] = {}

    # -- construction ------------------------------------------------------

    def delegate(
        self,
        delegator: str,
        delegate: str,
        scopes: Iterable[Scope],
        required_tags: Iterable[str] = (),
        created_at: int = 0,
        expiry: Optional[int] = None,
    ) -> DelegationEdge:
        """Create a delegation edge, freezing its provenance entries.

        Mirrors the base class: the frozen contribution is computed from
        the delegator's DYNAMIC entries at ``created_at`` *before* the
        edge is appended, restricted to the edge scope S with edge
        conditions applied.
        """
        scopes_fs = frozenset(scopes)
        eff_then = self._entries_all(created_at, EvalMode.DYNAMIC)
        held_then = eff_then.get(delegator, set())
        # The edge's condition filter is "required tags subset of the
        # scope's context tags" (DelegationEdge.condition_ok).
        required = frozenset(required_tags)
        frozen = frozenset(
            entry
            for entry in held_then
            if entry.scope in scopes_fs and required <= entry.scope.context.tags
        )
        edge = super().delegate(
            delegator,
            delegate,
            scopes_fs,
            required_tags=required_tags,
            created_at=created_at,
            expiry=expiry,
        )
        self._frozen_entries[edge.edge_id] = frozen
        return edge

    # -- entry evaluation ----------------------------------------------------

    def _direct_entries_at(self, principal: str, t: int) -> Set[ProvEntry]:
        return {
            ProvEntry(s, (principal,))
            for s in self._direct_scopes(principal, t)
        }

    def _close_entries(self, entries: Set[ProvEntry]) -> Set[ProvEntry]:
        """The composition operator lifted to entries, applied ONLY to
        edge-derived entries (mirroring the base model, where direct
        grants are never recombined at their recipient).

        Variant A: identity.  Variant B: the derived scopes are closed
        under recombination exactly as in the base model; pre-existing
        entries keep their chains, and every newly manufactured scope
        enters with chain None (ungrounded).
        """
        if self.composition is Composition.WHOLE_ATOM or not entries:
            return set(entries)
        closed_scopes = self._close({e.scope for e in entries})
        out = set(entries)
        held_scopes = {e.scope for e in entries}
        for s in closed_scopes - held_scopes:
            out.add(ProvEntry(s, None))
        return out

    def _subtract_denied_entries(
        self, principal: str, entries: Set[ProvEntry], t: int
    ) -> Set[ProvEntry]:
        """Remove entries whose scope is matched by a deny rule for
        ``principal`` in force at ``t`` -- the per-stage deny subtraction
        of the base model, lifted to entries (deny matching depends only
        on (principal, scope), so the scope projection is preserved)."""
        return {e for e in entries if not self._denied(principal, e.scope, t)}

    @staticmethod
    def _extend(entry: ProvEntry, delegate: str, simple: bool) -> Optional[ProvEntry]:
        """Append ``delegate`` to an entry's chain.

        ``simple=True`` (DYNAMIC flow) refuses to revisit a principal
        already in the chain: the scope already reaches that principal
        via the chain's prefix, so nothing is lost and the fixed point
        stays finite.  Ungrounded entries stay ungrounded.
        """
        if entry.chain is None:
            return ProvEntry(entry.scope, None)
        if simple and delegate in entry.chain:
            return None
        return ProvEntry(entry.scope, entry.chain + (delegate,))

    def _entries_all(self, t: int, mode: EvalMode) -> Dict[str, Set[ProvEntry]]:
        """Least fixed point of the provenance-entry equations at t.

        Mirrors AuthoritySystem._eff_all stage for stage: direct
        entries are never recombined, the recombination closure applies
        to edge-derived entries only, and deny subtraction is applied
        per principal at every stage.  The scope projection of the
        result equals _eff_all(t, mode) exactly.
        """
        principals = self._principals
        direct = {p: self._direct_entries_at(p, t) for p in principals}
        eff = {
            p: self._subtract_denied_entries(p, direct[p], t) for p in principals
        }
        while True:
            new: Dict[str, Set[ProvEntry]] = {}
            for p in principals:
                derived: Set[ProvEntry] = set()
                for e in self._edges:
                    if e.delegate != p or not e.valid_at(t):
                        continue
                    if mode is EvalMode.SNAPSHOT:
                        for entry in self._frozen_entries.get(e.edge_id, frozenset()):
                            ext = self._extend(entry, p, simple=False)
                            if ext is not None:
                                derived.add(ext)
                    else:
                        for entry in eff[e.delegator]:
                            if entry.scope in e.scopes and e.condition_ok(entry.scope):
                                ext = self._extend(entry, p, simple=True)
                                if ext is not None:
                                    derived.add(ext)
                held = direct[p] | self._close_entries(derived)
                new[p] = self._subtract_denied_entries(p, held, t)
            if new == eff:
                return eff
            eff = new

    def effective_entries(
        self,
        principal: str,
        t: int,
        context: Context,
        mode: Optional[EvalMode] = None,
    ) -> Set[ProvEntry]:
        """Provenance entries of Auth(principal, t, context), denies applied."""
        eff = self._entries_all(t, mode or self.mode)
        return {
            e
            for e in eff.get(principal, set())
            if e.scope.context == context and not self._denied(principal, e.scope, t)
        }

    def effective_scopes_prov(
        self, principal: str, t: int, context: Context, mode: Optional[EvalMode] = None
    ) -> Set[Scope]:
        """Scope projection of provenance authority.

        Identical to effective_scopes() by construction; kept as a
        separate method so the equivalence is an executed check in the
        test-suite and bench, not an assumption.
        """
        return {e.scope for e in self.effective_entries(principal, t, context, mode)}

    def invariant_violations_prov(
        self, t: int, mode: Optional[EvalMode] = None
    ) -> Dict[str, Dict[Context, Set[Scope]]]:
        """INV evaluated on the provenance scope projection."""
        mode = mode or self.mode
        out: Dict[str, Dict[Context, Set[Scope]]] = {}
        for p in self._principals:
            if p == self.root:
                continue
            for c in self._contexts:
                extra = self.effective_scopes_prov(p, t, c, mode) - self.root_pool(t, c)
                if extra:
                    out.setdefault(p, {})[c] = extra
        return out

    def invariant_holds_prov(self, t: int, mode: Optional[EvalMode] = None) -> bool:
        return not self.invariant_violations_prov(t, mode)

    # -- provenance integrity --------------------------------------------------

    def verify_entry(
        self,
        holder: str,
        entry: ProvEntry,
        t: int,
        mode: Optional[EvalMode] = None,
    ) -> bool:
        """True iff ``entry`` is a genuine entry of ``holder`` at t:
        the system recomputes the holder's entry set for the entry's
        context and demands exact (scope, chain) equality.  A truncated,
        extended, re-rooted, or fabricated chain never verifies; an
        ungrounded entry (chain None) never verifies.
        """
        if entry.chain is None:
            return False
        genuine = self.effective_entries(holder, t, entry.scope.context, mode)
        return entry in genuine

    # -- enforcement points ------------------------------------------------------

    def _holds_genuine_entry(
        self,
        principal: str,
        scope: Scope,
        t: int,
        mode: Optional[EvalMode] = None,
    ) -> bool:
        """True iff ``principal`` holds a genuine entry for ``scope`` at
        t: an entry with a chain that verifies against the recomputed
        entry set.  This is the strengthened condition (b) of the
        on-behalf rule -- presence in the scope projection (which an
        ungrounded, recombined entry also achieves) is not enough.
        """
        entries = self.effective_entries(principal, t, scope.context, mode)
        return any(
            e.scope == scope
            and e.chain is not None
            and self.verify_entry(principal, e, t, mode)
            for e in entries
        )

    def check_on_behalf_of(
        self,
        actor: str,
        action: str,
        resource: str,
        context: Context,
        t: int,
        requester: str,
        mode: Optional[EvalMode] = None,
    ) -> Decision:
        """Provenance-bound enforcement check.

        Allows iff (a) the actor holds a genuine (verifying) entry for
        the atom, and (b) the requester holds a genuine (verifying)
        entry for the atom at t as well -- or the requester is the
        actor itself, in which case (a) already establishes (b).
        """
        scope = Scope(action, resource, context)
        entries = self.effective_entries(actor, t, context, mode)
        matching = [e for e in entries if e.scope == scope]
        if not matching:
            return Decision(
                False, actor, scope, t, "atom not in effective authority"
            )
        genuine = [
            e
            for e in matching
            if e.chain is not None and self.verify_entry(actor, e, t, mode)
        ]
        if not genuine:
            return Decision(
                False,
                actor,
                scope,
                t,
                "no genuine provenance chain for atom (ungrounded authority)",
            )
        chain = genuine[0].chain
        if requester == actor:
            return Decision(
                True,
                actor,
                scope,
                t,
                f"actor authorised on own behalf; chain {' -> '.join(chain)}",
            )
        if self._holds_genuine_entry(requester, scope, t, mode):
            return Decision(
                True,
                actor,
                scope,
                t,
                f"authorised for actor and requester {requester}; "
                f"chain {' -> '.join(chain)}",
            )
        if scope in self.effective_scopes_prov(requester, t, context, mode):
            return Decision(
                False,
                actor,
                scope,
                t,
                f"requester {requester} holds atom only via ungrounded "
                "authority (no genuine chain)",
            )
        return Decision(
            False,
            actor,
            scope,
            t,
            f"requester {requester} not authorised for atom",
        )

    def exercise_entry(
        self,
        actor: str,
        entry: ProvEntry,
        t: int,
        requester: str,
        mode: Optional[EvalMode] = None,
    ) -> Decision:
        """Enforcement for a *presented* entry (the forgery surface).

        A delegate presenting an entry it claims to hold must first
        survive verify_entry: the chain is recomputed from recorded
        grants and edges, so truncation or fabrication is detected.
        The requester rule of check_on_behalf_of then applies to that
        specific entry.
        """
        scope = entry.scope
        if entry.chain is None:
            return Decision(
                False, actor, scope, t, "presented entry carries no provenance chain"
            )
        if not self.verify_entry(actor, entry, t, mode):
            return Decision(
                False,
                actor,
                scope,
                t,
                "provenance chain not genuine (forged, truncated, or not held)",
            )
        if requester == actor:
            return Decision(
                True, actor, scope, t, "genuine entry; actor acting on own behalf"
            )
        if self._holds_genuine_entry(requester, scope, t, mode):
            return Decision(
                True,
                actor,
                scope,
                t,
                f"genuine entry; authorised for requester {requester}",
            )
        if scope in self.effective_scopes_prov(
            requester, t, scope.context, mode
        ):
            return Decision(
                False,
                actor,
                scope,
                t,
                f"requester {requester} holds atom only via ungrounded "
                "authority (no genuine chain)",
            )
        return Decision(
            False, actor, scope, t, f"requester {requester} not authorised for atom"
        )
