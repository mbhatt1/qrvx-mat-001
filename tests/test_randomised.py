"""Seeded randomised invariant testing (document section 7, step 5).

The restricted model -- variant A composition with DYNAMIC (current
grant) evaluation -- must show zero invariant violations across every
generated system.  Each relaxation (recombination, or snapshot
evaluation) must produce violations on this generator, showing the
counterexample search has teeth in both dimensions.
"""

import random

import pytest

from qrvx.model import AuthoritySystem, Composition, EvalMode
from qrvx.scenarios import (
    FIELD,
    OFFICE,
    ROOT,
    S,
    count_violations,
    gen_random_system,
)

SEED = 20261205
CASES = 150

A, B = Composition.WHOLE_ATOM, Composition.RECOMBINE
DYN, SNAP = EvalMode.DYNAMIC, EvalMode.SNAPSHOT


def run_config(comp, mode, cases=CASES, seed=SEED):
    rng = random.Random(seed)
    per_case = []
    for _ in range(cases):
        sys = gen_random_system(rng, comp, mode)
        per_case.append(count_violations(sys))
    return per_case


def test_restricted_model_never_violates():
    per_case = run_config(A, DYN)
    assert sum(per_case) == 0
    assert all(v == 0 for v in per_case)


def test_snapshot_evaluation_violates():
    per_case = run_config(A, SNAP)
    assert sum(per_case) > 0
    assert any(v > 0 for v in per_case)


def test_recombination_violates():
    per_case = run_config(B, DYN)
    assert sum(per_case) > 0
    assert any(v > 0 for v in per_case)


def test_recombination_plus_snapshot_violates():
    per_case = run_config(B, SNAP)
    assert sum(per_case) > 0


def test_generator_is_deterministic():
    assert run_config(B, DYN, cases=25) == run_config(B, DYN, cases=25)


def test_no_false_denials_on_legitimate_chains():
    """False-positive probe (section 8): randomly built *legitimate*
    chains -- every edge delegates only scopes the delegator currently
    holds, nothing expires or is revoked -- must never be denied under
    the restricted model."""
    rng = random.Random(777)
    universe = [
        S(a, r, c)
        for a in ("read", "write", "execute")
        for r in ("docA", "docB", "db1")
        for c in (OFFICE, FIELD)
    ]
    denials = 0
    checks = 0
    for _ in range(200):
        pool = rng.sample(universe, rng.randint(1, 5))
        sys = AuthoritySystem(composition=A, mode=DYN)
        sys.grant(ROOT, pool)
        chain = [ROOT] + [f"A{i}" for i in range(1, rng.randint(1, 4) + 1)]
        held = {ROOT: set(pool)}
        for i in range(1, len(chain)):
            sub = set(rng.sample(sorted(held[chain[i - 1]], key=repr),
                                 rng.randint(1, len(held[chain[i - 1]]))))
            sys.delegate(chain[i - 1], chain[i], sub, created_at=i)
            held[chain[i]] = sub
        for holder, scopes in held.items():
            if holder == ROOT:
                continue
            for s in scopes:
                checks += 1
                if not sys.check(holder, s.action, s.resource, s.context, t=10).allowed:
                    denials += 1
    assert checks > 0
    assert denials == 0
