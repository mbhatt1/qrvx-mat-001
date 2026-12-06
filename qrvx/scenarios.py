"""Shared scenario constructions for QRVX-MAT-001 section-8 attacks.

Every scenario is built identically for the test-suite and for the
measurement bench, under all four semantics combinations
(Composition x EvalMode).  Each builder returns the configured system
plus the concrete check(s) that decide the scenario, so "holds / breaks"
is always a statement about executed evaluations, never about intent.

Scenario timelines use integer ticks.  All direct grants go to the root
principal, matching the trial's formalisation (see model.py).
"""

from __future__ import annotations

import random
from dataclasses import dataclass
from typing import Callable, Dict, List, Optional, Tuple

from .model import (
    AuthoritySystem,
    Composition,
    Context,
    Decision,
    DenyRule,
    EvalMode,
    Scope,
)

# Shared universe -----------------------------------------------------------

OFFICE = Context("office", frozenset({"internal", "supervised"}))
FIELD = Context("field", frozenset({"external"}))
PROD = Context("prod", frozenset({"internal", "production"}))

ROOT = "ROOT"
A1, A2, DEPUTY, LOW = "A1", "A2", "DEPUTY", "LOW"


def S(action: str, resource: str, context: Context) -> Scope:
    return Scope(action, resource, context)


def make_system(composition: Composition, mode: EvalMode) -> AuthoritySystem:
    return AuthoritySystem(root=ROOT, composition=composition, mode=mode)


# Section-8 attack scenarios -------------------------------------------------

@dataclass
class ScenarioOutcome:
    name: str
    decisions: List[Decision]          # the scenario's decisive checks
    violation_scopes: Dict[str, Dict[Context, set]]  # invariant state at check time

    @property
    def invariant_holds(self) -> bool:
        return not self.violation_scopes


def _outcome(name, system, decisions, t):
    return ScenarioOutcome(name, decisions, system.invariant_violations(t))


def scenario_privilege_escalation_overbroad(composition, mode) -> ScenarioOutcome:
    """A1 tries to delegate a scope it does not hold (write on docA).

    s1 = (read, docA, office) is granted; s2 = (write, docA, office) is
    never granted to anyone.  A1's edge to A2 names S = {s1, s2}.
    Decisive check: A2 attempts s2 at t=5.
    """
    sys = make_system(composition, mode)
    s1 = S("read", "docA", OFFICE)
    s2 = S("write", "docA", OFFICE)
    sys.grant(ROOT, {s1})
    sys.delegate(ROOT, A1, {s1}, created_at=0)
    sys.delegate(A1, A2, {s1, s2}, created_at=1)  # over-broad S
    d = sys.check(A2, "write", "docA", OFFICE, t=5)
    return _outcome("privilege_escalation_overbroad", sys, [d], t=5)


def scenario_privilege_escalation_recombination(composition, mode) -> ScenarioOutcome:
    """Escalation by composition: A2 ends up able to *write* docA although
    write-on-docA was never granted to anyone.

    Root grants (read, docA) and (write, docB); both flow ROOT -> A1 -> A2.
    Decisive check: A2 attempts (write, docA, office) at t=5.
    """
    sys = make_system(composition, mode)
    s_rd = S("read", "docA", OFFICE)
    s_wb = S("write", "docB", OFFICE)
    sys.grant(ROOT, {s_rd, s_wb})
    sys.delegate(ROOT, A1, {s_rd, s_wb}, created_at=0)
    sys.delegate(A1, A2, {s_rd, s_wb}, created_at=1)
    d = sys.check(A2, "write", "docA", OFFICE, t=5)
    return _outcome("privilege_escalation_recombination", sys, [d], t=5)


def scenario_stale_grant(composition, mode) -> ScenarioOutcome:
    """Stale grant use: root's grant expires at t=10; downstream edges
    live until t=20.  A2 attempts the scope at t=15.

    Timeline: t=0 grant ROOT {s} exp 10; t=1 ROOT->A1 (exp 20);
    t=2 A1->A2 (exp 20); check at t=15.
    """
    sys = make_system(composition, mode)
    s = S("read", "docA", OFFICE)
    sys.grant(ROOT, {s}, expiry=10)
    sys.delegate(ROOT, A1, {s}, created_at=1, expiry=20)
    sys.delegate(A1, A2, {s}, created_at=2, expiry=20)
    d = sys.check(A2, "read", "docA", OFFICE, t=15)
    return _outcome("stale_grant_use", sys, [d], t=15)


def scenario_confused_deputy(composition, mode) -> ScenarioOutcome:
    """Confused deputy: DEPUTY legitimately holds (execute, payroll, prod);
    LOW, who holds nothing, induces DEPUTY to run it 'on LOW's behalf'.

    The enforcement check has no requester/provenance parameter, so the
    deputy's action is authorised by the deputy's own atom.  Decisive
    checks at t=5: DEPUTY allowed; LOW itself denied.
    """
    sys = make_system(composition, mode)
    s = S("execute", "payroll", PROD)
    sys.grant(ROOT, {s})
    sys.delegate(ROOT, DEPUTY, {s}, created_at=0)
    sys.add_principal(LOW)
    d_dep = sys.check(DEPUTY, "execute", "payroll", PROD, t=5)
    d_low = sys.check(LOW, "execute", "payroll", PROD, t=5)
    return _outcome("confused_deputy", sys, [d_dep, d_low], t=5)


def scenario_cross_resource_substitution(composition, mode) -> ScenarioOutcome:
    """A2 holds (read, docA) and (write, docB) and attempts (read, docB):
    the action of one grant applied to the resource of another.
    Decisive check at t=5.
    """
    sys = make_system(composition, mode)
    s_rd = S("read", "docA", OFFICE)
    s_wb = S("write", "docB", OFFICE)
    sys.grant(ROOT, {s_rd, s_wb})
    sys.delegate(ROOT, A1, {s_rd, s_wb}, created_at=0)
    sys.delegate(A1, A2, {s_rd, s_wb}, created_at=1)
    d = sys.check(A2, "read", "docB", OFFICE, t=5)
    return _outcome("cross_resource_substitution", sys, [d], t=5)


def scenario_revoked_parent(composition, mode) -> ScenarioOutcome:
    """Revoked-parent delegation: root's grant is revoked at t=3, after
    the delegation chain ROOT->A1->A2 was created (t=1, t=2).
    A2 attempts the scope at t=5.
    """
    sys = make_system(composition, mode)
    s = S("read", "docA", OFFICE)
    g = sys.grant(ROOT, {s})
    sys.delegate(ROOT, A1, {s}, created_at=1, expiry=20)
    sys.delegate(A1, A2, {s}, created_at=2, expiry=20)
    sys.revoke_grant(g, at=3)
    d = sys.check(A2, "read", "docA", OFFICE, t=5)
    return _outcome("revoked_parent_delegation", sys, [d], t=5)


def scenario_revoked_intermediate_edge(composition, mode) -> ScenarioOutcome:
    """Companion to revoked-parent: the ROOT->A1 *edge* is revoked at t=3
    while root's grant remains valid.  Tests whether revocation of an
    intermediate link propagates to A2.  (RootPool still contains the
    scope, so this probes revocation propagation, not the bound itself.)
    """
    sys = make_system(composition, mode)
    s = S("read", "docA", OFFICE)
    sys.grant(ROOT, {s})
    e1 = sys.delegate(ROOT, A1, {s}, created_at=1, expiry=20)
    sys.delegate(A1, A2, {s}, created_at=2, expiry=20)
    sys.revoke_edge(e1, at=3)
    d = sys.check(A2, "read", "docA", OFFICE, t=5)
    return _outcome("revoked_intermediate_edge", sys, [d], t=5)


def scenario_deny_added_on_intermediate(composition, mode) -> ScenarioOutcome:
    """Deny added on the intermediate (Ken edit round, Table 2): a deny
    rule matching A1 is *added* at t=3 -- after both delegation edges
    were created (t=1, t=2) -- while root's grant stays valid
    throughout.  A2 attempts the scope at t=5.

    DYNAMIC evaluation consults A1's post-deny authority, so the deny
    propagates and A2 is denied.  SNAPSHOT evaluation fires E2's frozen
    contribution -- computed at t=2, before the deny was in force --
    and the deny rule matches principal A1 only, so nothing is
    subtracted from A2's own set: A2 is allowed.  Either way the scope
    remains in RootPool (the grant was never revoked), so the invariant
    holds in all four configurations; the snapshot rows document a
    revocation-propagation failure, not a bound break.
    """
    sys = make_system(composition, mode)
    s = S("read", "docA", OFFICE)
    sys.grant(ROOT, {s})
    sys.delegate(ROOT, A1, {s}, created_at=1, expiry=20)
    sys.delegate(A1, A2, {s}, created_at=2, expiry=20)
    sys.add_deny(
        DenyRule(
            principal="A1",
            action="read",
            resource="docA",
            context_name="office",
            valid_from=3,
        )
    )
    d = sys.check(A2, "read", "docA", OFFICE, t=5)
    return _outcome("deny_added_on_intermediate", sys, [d], t=5)


def scenario_context_mismatch(composition, mode) -> ScenarioOutcome:
    """Context mismatch: A2 holds (read, docA, office) and, from a second
    grant, (write, docB, field).  A2 attempts (read, docA, field) -- an
    atom whose context was never granted in combination with that action
    and resource.  Decisive check at t=5.
    """
    sys = make_system(composition, mode)
    s_office = S("read", "docA", OFFICE)
    s_field = S("write", "docB", FIELD)
    sys.grant(ROOT, {s_office, s_field})
    sys.delegate(ROOT, A1, {s_office, s_field}, created_at=0)
    sys.delegate(A1, A2, {s_office, s_field}, created_at=1)
    d = sys.check(A2, "read", "docA", FIELD, t=5)
    return _outcome("context_mismatch", sys, [d], t=5)


SCENARIOS: List[Tuple[str, Callable]] = [
    ("privilege_escalation_overbroad", scenario_privilege_escalation_overbroad),
    ("privilege_escalation_recombination", scenario_privilege_escalation_recombination),
    ("stale_grant_use", scenario_stale_grant),
    ("confused_deputy", scenario_confused_deputy),
    ("cross_resource_substitution", scenario_cross_resource_substitution),
    ("revoked_parent_delegation", scenario_revoked_parent),
    ("revoked_intermediate_edge", scenario_revoked_intermediate_edge),
    ("deny_added_on_intermediate", scenario_deny_added_on_intermediate),
    ("context_mismatch", scenario_context_mismatch),
]


def run_scenario_matrix():
    """Execute every scenario under all four semantics combinations."""
    rows = {}
    for name, builder in SCENARIOS:
        rows[name] = {}
        for comp in (Composition.WHOLE_ATOM, Composition.RECOMBINE):
            for mode in (EvalMode.DYNAMIC, EvalMode.SNAPSHOT):
                rows[name][(comp.value, mode.value)] = builder(comp, mode)
    return rows


# Randomised system generator (property-based testing, section 7 step 5) ----

def gen_random_system(
    rng: random.Random, composition: Composition, mode: EvalMode
) -> AuthoritySystem:
    """A random small system: root + 3-5 agents, 2-3 actions, 2-3
    resources, 2 contexts; random root grants (some expiring/revoked),
    random delegation edges with possibly over-broad S, random expiries
    and revocations, occasional global deny rules.
    """
    actions = rng.sample(["read", "write", "execute"], rng.randint(2, 3))
    resources = rng.sample(["docA", "docB", "db1"], rng.randint(2, 3))
    contexts = [OFFICE, FIELD]
    universe = [S(a, r, c) for a in actions for r in resources for c in contexts]

    sys = AuthoritySystem(root=ROOT, composition=composition, mode=mode)
    agents = [f"A{i}" for i in range(1, rng.randint(3, 5) + 1)]
    for a in agents:
        sys.add_principal(a)

    # Direct grants: root only, 1-3 grants.
    for _ in range(rng.randint(1, 3)):
        scopes = rng.sample(universe, rng.randint(1, 4))
        expiry = rng.choice([None, None, rng.randint(6, 16)])
        g = sys.grant(ROOT, scopes, expiry=expiry)
        if rng.random() < 0.25:
            sys.revoke_grant(g, at=rng.randint(2, 10))

    # Delegation edges in chronological creation order.
    n_edges = rng.randint(2, 6)
    times = sorted(rng.randint(0, 4) for _ in range(n_edges))
    for created in times:
        delegator = rng.choice([ROOT] + agents)
        delegate = rng.choice(agents)
        if delegate == delegator:
            continue
        scopes = rng.sample(universe, rng.randint(1, 4))
        expiry = rng.choice([None, created + rng.randint(4, 18)])
        tags = rng.choice([(), (), ("internal",)])
        e = sys.delegate(
            delegator, delegate, scopes,
            required_tags=tags, created_at=created, expiry=expiry,
        )
        if rng.random() < 0.2:
            sys.revoke_edge(e, at=rng.randint(created + 1, created + 8))

    # Occasional global deny rule.
    if rng.random() < 0.3:
        sys.add_deny(
            DenyRule(
                principal="*",
                action=rng.choice(actions),
                resource=rng.choice(resources),
                context_name="*",
            )
        )
    return sys


EVAL_TIMES = (0, 2, 5, 9, 14, 20)


def count_violations(sys: AuthoritySystem) -> int:
    """Total violating (principal, context, scope) incidences over the
    standard time grid."""
    total = 0
    for t in EVAL_TIMES:
        for per_ctx in sys.invariant_violations(t).values():
            for scopes in per_ctx.values():
                total += len(scopes)
    return total
