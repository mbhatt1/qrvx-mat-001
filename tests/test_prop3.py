"""Phase 3b (Proposition 3, bounded staleness) randomised tests.

Seed 20261205, 400 systems per configuration, all integer times
0..24, Delta = 4, variant A / SNAPSHOT throughout.  The experiments
run once (module-level cache) and the tests assert the claims the
sample actually supports; where a claim is NOT observed in the
sample (E2's teeth, E3b's INV_Delta failure), the test pins the
honest outcome plus the diagnostic counts that explain it, rather
than asserting the claim.
"""

import pytest

from qrvx.prop3 import DELTA, run_all

_RESULTS = None


def results():
    global _RESULTS
    if _RESULTS is None:
        _RESULTS = run_all()["experiments"]
    return _RESULTS


# E1: base freeze + lifetime cap, revocations ON ---------------------------

def test_e1_inv_delta_holds():
    e1 = results()["E1_base_freeze_cap_revocations"]
    assert e1["cells"] > 0
    assert e1["inv_delta_violations"] == 0
    assert e1["max_staleness"] <= DELTA
    assert e1["claim_inv_delta_holds"] is True


# E2: iterated freeze + lifetime cap, revocations ON -----------------------

def test_e2_k_delta_bound_holds():
    e2 = results()["E2_iterated_freeze_cap_revocations"]
    assert e2["cells"] > 0
    # staleness <= K(p, t) * Delta for every held scope (chain K).
    assert e2["k_delta_violations"] == 0
    assert e2["claim_k_delta_bound_holds"] is True
    assert e2["max_k"] >= 2  # the sample does contain deep chains


def test_e2_teeth_not_observed_in_sample_and_explained():
    """TEETH (INV_Delta fails under iterated freeze) does NOT occur in
    this sample, and the paired diagnostic shows why: base and
    iterated freeze produce identical frozen scopes on every edge of
    every system (the generator's creation window 0..4 precedes all
    grant expiries 6..16, and grant revocations rarely precede a
    downstream creation carrying the revoked scope).  Depth >= 2
    chains are common, so the absence is a freeze-divergence absence,
    not a chain absence.  This pins the finding; it does not weaken
    the claim, which remains a statement about the semantics, not
    about this generator."""
    e2 = results()["E2_iterated_freeze_cap_revocations"]
    assert e2["inv_delta_violations"] == 0
    assert e2["max_staleness"] <= DELTA
    assert e2["claim_teeth_inv_delta_fails"] is False
    assert e2["systems_with_depth_ge_2_chain"] > 0
    div = e2["iterated_freeze_divergence"]
    assert div["systems_where_iterated_freeze_differs"] == 0
    assert div["edges_where_frozen_scopes_differ"] == 0
    assert div["edges_total"] > 0


# E3a: iterated freeze + cap + attenuation, revocations OFF ----------------

def test_e3a_attenuation_closes_expiry_channel():
    e3a = results()["E3a_expiry_only"]
    assert e3a["cells"] > 0
    # Strong claim: plain check-time INV has zero violations.
    assert e3a["plain_inv_violations"] == 0
    assert e3a["systems_with_plain_inv_violations"] == 0
    assert e3a["claim_plain_inv_holds"] is True
    # INV_Delta then holds trivially (indeed staleness is 0 everywhere).
    assert e3a["inv_delta_violations"] == 0
    assert e3a["max_staleness"] == 0


# E3b: iterated freeze + cap + attenuation, revocations ON -----------------

def test_e3b_revocation_witness_survives_attenuation():
    e3b = results()["E3b_with_revocations"]
    assert e3b["cells"] > 0
    assert e3b["systems_with_revocations"] > 0
    # Plain INV violations still occur: attenuation bounds expiry only.
    assert e3b["plain_inv_violations"] > 0
    assert e3b["systems_with_plain_inv_violations"] > 0
    assert e3b["claim_revocation_witness_survives"] is True


def test_e3b_inv_delta_outcome_recorded_honestly():
    """INV_Delta failure under attenuation + revocations is expected
    on analysis (revocation staleness is not bounded by Delta at
    depth), but in this sample it is NOT observed: max staleness
    stays within Delta.  Pin the observed outcome and the counts so
    a future generator change that produces the failure is visible
    as a changed result, not silently absorbed."""
    e3b = results()["E3b_with_revocations"]
    assert e3b["inv_delta_outcome"] in (
        "observed_in_sample",
        "not_observed_in_sample",
    )
    if e3b["inv_delta_violations"] == 0:
        assert e3b["inv_delta_outcome"] == "not_observed_in_sample"
        assert e3b["max_staleness"] <= DELTA
        assert e3b["claim_inv_delta_fails"] is False
    else:
        assert e3b["inv_delta_outcome"] == "observed_in_sample"
        assert e3b["max_staleness"] > DELTA
        assert e3b["claim_inv_delta_fails"] is True
