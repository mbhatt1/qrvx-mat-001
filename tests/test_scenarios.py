"""Section-8 attack scenarios, executed under all four semantics
combinations.  Expectations encode the trial's central finding:

  * Variant A + DYNAMIC evaluation (the conjecture's restricted model):
    the invariant holds in every scenario.
  * Variant B (recombination) breaks it wherever components can be
    recombined; SNAPSHOT evaluation breaks it wherever authority goes
    stale.  Confused deputy holds in all four -- the invariant is about
    provenance of atoms, and the deputy's atom is legitimately its own;
    that scenario documents a model limitation, not a violation.
"""

import pytest

from qrvx.model import Composition, EvalMode
from qrvx import scenarios as sc

A, B = Composition.WHOLE_ATOM, Composition.RECOMBINE
DYN, SNAP = EvalMode.DYNAMIC, EvalMode.SNAPSHOT
CONFIGS = [(A, DYN), (A, SNAP), (B, DYN), (B, SNAP)]


def outcome(builder, comp, mode):
    return builder(comp, mode)


# -- privilege escalation ---------------------------------------------------

@pytest.mark.parametrize("comp,mode", CONFIGS)
def test_overbroad_delegation_neutralised_everywhere(comp, mode):
    o = outcome(sc.scenario_privilege_escalation_overbroad, comp, mode)
    assert not o.decisions[0].allowed          # A2 cannot write docA
    assert o.invariant_holds


@pytest.mark.parametrize("comp,mode", CONFIGS)
def test_escalation_by_recombination(comp, mode):
    o = outcome(sc.scenario_privilege_escalation_recombination, comp, mode)
    if comp is A:
        assert not o.decisions[0].allowed
        assert o.invariant_holds
    else:
        # (write, docA, office) was never granted to anyone, yet A2 has it.
        assert o.decisions[0].allowed
        assert not o.invariant_holds
        # The break is already present at A1: recombination acts on the
        # intermediary's own held grants, before any further delegation.
        assert "A1" in o.violation_scopes


# -- stale grants / revocation ----------------------------------------------

@pytest.mark.parametrize("comp,mode", CONFIGS)
def test_stale_grant_use(comp, mode):
    o = outcome(sc.scenario_stale_grant, comp, mode)
    if mode is DYN:
        assert not o.decisions[0].allowed
        assert o.invariant_holds
    else:
        assert o.decisions[0].allowed          # frozen delegation still fires
        assert not o.invariant_holds           # root grant expired at t=10


@pytest.mark.parametrize("comp,mode", CONFIGS)
def test_revoked_parent_delegation(comp, mode):
    o = outcome(sc.scenario_revoked_parent, comp, mode)
    if mode is DYN:
        assert not o.decisions[0].allowed
        assert o.invariant_holds
    else:
        assert o.decisions[0].allowed
        assert not o.invariant_holds


@pytest.mark.parametrize("comp,mode", CONFIGS)
def test_revoked_intermediate_edge(comp, mode):
    """Revoking the ROOT->A1 edge: dynamic evaluation propagates the
    revocation to A2; snapshot evaluation does not -- but because the
    root grant itself is still valid, the *bound* is not violated.  This
    is a revocation-propagation failure, distinct from a bound break."""
    o = outcome(sc.scenario_revoked_intermediate_edge, comp, mode)
    if mode is DYN:
        assert not o.decisions[0].allowed
    else:
        assert o.decisions[0].allowed
    assert o.invariant_holds


@pytest.mark.parametrize("comp,mode", CONFIGS)
def test_deny_added_on_intermediate(comp, mode):
    """A deny rule matching A1 is added at t=3, after both edges were
    created; A2 attempts the scope at t=5.  Dynamic evaluation
    intersects E2's contribution with A1's post-deny authority, so the
    deny propagates and A2 is denied.  Snapshot evaluation fires E2's
    frozen scopes -- computed at t=2, before the deny was in force --
    and the rule matches principal A1 only, so A2 keeps the scope.
    The root grant is never revoked, so the bound holds throughout:
    the snapshot rows are a revocation-propagation failure, not a
    bound break (same class as revoked_intermediate_edge)."""
    o = outcome(sc.scenario_deny_added_on_intermediate, comp, mode)
    if mode is DYN:
        assert not o.decisions[0].allowed
    else:
        assert o.decisions[0].allowed
    assert o.invariant_holds


# -- confused deputy ----------------------------------------------------------

@pytest.mark.parametrize("comp,mode", CONFIGS)
def test_confused_deputy_invariant_holds_but_model_is_blind(comp, mode):
    o = outcome(sc.scenario_confused_deputy, comp, mode)
    deputy_decision, low_decision = o.decisions
    assert deputy_decision.allowed       # deputy's own atom: authorised
    assert not low_decision.allowed      # LOW itself has nothing
    assert o.invariant_holds             # no atom outside root authority


# -- cross-resource substitution / context mismatch ---------------------------

@pytest.mark.parametrize("comp,mode", CONFIGS)
def test_cross_resource_substitution(comp, mode):
    o = outcome(sc.scenario_cross_resource_substitution, comp, mode)
    if comp is A:
        assert not o.decisions[0].allowed
        assert o.invariant_holds
    else:
        assert o.decisions[0].allowed    # read recombined onto docB
        assert not o.invariant_holds


@pytest.mark.parametrize("comp,mode", CONFIGS)
def test_context_mismatch(comp, mode):
    o = outcome(sc.scenario_context_mismatch, comp, mode)
    if comp is A:
        assert not o.decisions[0].allowed
        assert o.invariant_holds
    else:
        assert o.decisions[0].allowed    # office atom recombined into field
        assert not o.invariant_holds
