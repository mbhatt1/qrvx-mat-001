"""Scenario constructions for the provenance extension.

The deputy scenarios mirror qrvx/scenarios.py constructions on
ProvenanceSystem, so the provenance-free and provenance-bound outcomes
are statements about the *same* grant/edge history, differing only in
the enforcement check applied.  The randomised generator is a verbatim
copy of scenarios.gen_random_system with ProvenanceSystem substituted;
it consumes the RNG in exactly the same order, so a given seed produces
structurally identical systems in the base and provenance models and
their invariant counts are directly comparable.
"""

from __future__ import annotations

import random

from .model import Composition, DenyRule, EvalMode
from .provenance import ProvenanceSystem
from .scenarios import A1, A2, DEPUTY, EVAL_TIMES, FIELD, LOW, OFFICE, PROD, ROOT, S

PAYROLL = S("execute", "payroll", PROD)


def make_prov_system(composition: Composition, mode: EvalMode) -> ProvenanceSystem:
    return ProvenanceSystem(root=ROOT, composition=composition, mode=mode)


# Confused-deputy constructions ---------------------------------------------

def build_deputy_single_hop(composition, mode) -> ProvenanceSystem:
    """ROOT grants (execute, payroll, prod) and delegates it to DEPUTY.
    LOW holds nothing.  Identical history to scenarios.scenario_confused_deputy.
    """
    sys = make_prov_system(composition, mode)
    sys.grant(ROOT, {PAYROLL})
    sys.delegate(ROOT, DEPUTY, {PAYROLL}, created_at=0)
    sys.add_principal(LOW)
    return sys


def build_deputy_two_hop(composition, mode) -> ProvenanceSystem:
    """ROOT -> A1 -> DEPUTY chain for the same payroll scope; LOW holds
    nothing.  DEPUTY's genuine chain is (ROOT, A1, DEPUTY)."""
    sys = make_prov_system(composition, mode)
    sys.grant(ROOT, {PAYROLL})
    sys.delegate(ROOT, A1, {PAYROLL}, created_at=0)
    sys.delegate(A1, DEPUTY, {PAYROLL}, created_at=1)
    sys.add_principal(LOW)
    return sys


# The two known-breaking constructions, rebuilt on ProvenanceSystem ---------

def build_recombination_prov(composition, mode) -> ProvenanceSystem:
    """Identical history to scenarios.scenario_privilege_escalation_recombination."""
    sys = make_prov_system(composition, mode)
    s_rd = S("read", "docA", OFFICE)
    s_wb = S("write", "docB", OFFICE)
    sys.grant(ROOT, {s_rd, s_wb})
    sys.delegate(ROOT, A1, {s_rd, s_wb}, created_at=0)
    sys.delegate(A1, A2, {s_rd, s_wb}, created_at=1)
    return sys


def build_stale_prov(composition, mode) -> ProvenanceSystem:
    """Identical history to scenarios.scenario_stale_grant."""
    sys = make_prov_system(composition, mode)
    s = S("read", "docA", OFFICE)
    sys.grant(ROOT, {s}, expiry=10)
    sys.delegate(ROOT, A1, {s}, created_at=1, expiry=20)
    sys.delegate(A1, A2, {s}, created_at=2, expiry=20)
    return sys


# Randomised generator (verbatim copy, ProvenanceSystem substituted) --------

def gen_random_system_prov(
    rng: random.Random, composition: Composition, mode: EvalMode
) -> ProvenanceSystem:
    """Verbatim copy of scenarios.gen_random_system with the system
    class substituted.  RNG consumption order is unchanged, so seed
    20261205 yields the same grant/edge histories as the base trial.
    """
    actions = rng.sample(["read", "write", "execute"], rng.randint(2, 3))
    resources = rng.sample(["docA", "docB", "db1"], rng.randint(2, 3))
    contexts = [OFFICE, FIELD]
    universe = [S(a, r, c) for a in actions for r in resources for c in contexts]

    sys = ProvenanceSystem(root=ROOT, composition=composition, mode=mode)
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


def count_violations_prov(sys: ProvenanceSystem) -> int:
    """Total violating (principal, context, scope) incidences over the
    standard time grid, on the provenance scope projection."""
    total = 0
    for t in EVAL_TIMES:
        for per_ctx in sys.invariant_violations_prov(t).values():
            for scopes in per_ctx.values():
                total += len(scopes)
    return total
