"""Proposition 1' (safe recombination), Ken edit round.

Under variant-B composition with DYNAMIC evaluation, INV holds at
(p, t, c) iff Ken's condition holds there: with D_p(t) p's pre-closure
edge-derived scope set, pi_A(D_p) x pi_R(D_p) x {c} subseteq
RootPool(t, c) whenever c in pi_C(D_p) -- counting a recombined scope
as violating only when it is not denied at p.

Tests:
  1. the full paper corpus (400 seeded systems, B/dynamic): the
     equivalence holds at every (system, t, p, c) cell, and the run
     reproduces the paper's B/dynamic row (21 violating systems, 152
     incidences) as a sanity anchor;
  2. Proposition 1's concrete construction: the condition fails exactly
     on the two manufactured scopes, at both delegates;
  3. negative control: the same construction with a single granted
     scope -- the condition holds and there are no violations.
"""

import random

from qrvx.model import Composition, EvalMode
from qrvx.prop1prime import check_corpus, condition_failures, derived_scopes
from qrvx.scenarios import (
    A1,
    A2,
    EVAL_TIMES,
    OFFICE,
    ROOT,
    S,
    count_violations,
    gen_random_system,
    make_system,
)

B = Composition.RECOMBINE
DYN = EvalMode.DYNAMIC


def test_corpus_equivalence_and_anchor():
    outcome = check_corpus()
    # Sanity anchor: the paper's B/dynamic randomised row.
    assert outcome["violating_systems"] == 21
    assert outcome["total_violating_incidences"] == 152
    # The equivalence itself: no cell disagrees.
    assert outcome["systems_checked"] == 400
    assert outcome["cells_checked"] == 19038
    assert outcome["mismatches"] == 0
    assert outcome["mismatch_details"] == []


def test_corpus_anchor_recomputed_independently():
    """The anchor numbers come from the bench procedure itself, not
    from the checker under test."""
    rng = random.Random(20261205)
    violating = incidences = 0
    for _ in range(400):
        sys = gen_random_system(rng, B, DYN)
        v = count_violations(sys)
        incidences += v
        violating += 1 if v else 0
    assert (violating, incidences) == (21, 152)


def _prop1_system():
    """Proposition 1's construction: ROOT grants (read, docA, office)
    and (write, docB, office); edges ROOT->A1, A1->A2."""
    sys = make_system(B, DYN)
    s_rd = S("read", "docA", OFFICE)
    s_wb = S("write", "docB", OFFICE)
    sys.grant(ROOT, {s_rd, s_wb})
    sys.delegate(ROOT, A1, {s_rd, s_wb}, created_at=0)
    sys.delegate(A1, A2, {s_rd, s_wb}, created_at=1)
    return sys


def test_prop1_construction_condition_fails_exactly_on_manufactured():
    sys = _prop1_system()
    manufactured = {S("write", "docA", OFFICE), S("read", "docB", OFFICE)}
    failures = condition_failures(sys, t=5)
    assert failures == {
        (p, OFFICE, s) for p in (A1, A2) for s in manufactured
    }
    # And the derived sets are exactly the two granted scopes at both
    # delegates (nothing manufactured enters D itself).
    derived = derived_scopes(sys, t=5)
    granted = {S("read", "docA", OFFICE), S("write", "docB", OFFICE)}
    assert derived[A1] == granted
    assert derived[A2] == granted
    # The failures coincide with the actual invariant violations.
    violations = sys.invariant_violations(t=5)
    assert violations == {p: {OFFICE: manufactured} for p in (A1, A2)}


def test_negative_control_single_scope_condition_holds():
    """Prop-1 construction with the second grant removed: a single
    scope flows down the chain, the product is that scope alone, it is
    in RootPool, so the condition holds and INV holds at every t."""
    sys = make_system(B, DYN)
    s = S("read", "docA", OFFICE)
    sys.grant(ROOT, {s})
    sys.delegate(ROOT, A1, {s}, created_at=0)
    sys.delegate(A1, A2, {s}, created_at=1)
    for t in EVAL_TIMES:
        assert condition_failures(sys, t) == set()
        assert sys.invariant_holds(t)
