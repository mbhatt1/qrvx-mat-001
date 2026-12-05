"""Provenance extension tests (PROVENANCE-EXTENSION.md).

Centrepiece: the confused deputy.  The base model's check has no
requester parameter, so DEPUTY's own authorised use of
(execute, payroll, prod) and the same use induced by LOW -- who holds
nothing -- are the *same input* to the decision function and cannot be
separated.  The provenance-bound check separates them: the induced use
is denied, the deputy's own use and use for an authorised requester
remain allowed.

Also covered: chain recording, chain unforgeability (truncation /
fabrication / re-rooting presented entries are rejected), conservativity
(the scope projection of provenance authority equals base authority, so
INV outcomes are unchanged), and the honest non-effects: provenance
does not repair recombination or snapshot evaluation at the invariant
level.
"""

import random

import pytest

from qrvx.model import Composition, EvalMode
from qrvx.provenance import ProvEntry, ProvenanceSystem
from qrvx import prov_scenarios as ps
from qrvx.scenarios import (
    A1,
    A2,
    DEPUTY,
    EVAL_TIMES,
    LOW,
    OFFICE,
    PROD,
    ROOT,
    S,
    count_violations,
    gen_random_system,
)

A, B = Composition.WHOLE_ATOM, Composition.RECOMBINE
DYN, SNAP = EvalMode.DYNAMIC, EvalMode.SNAPSHOT
CONFIGS = [(A, DYN), (A, SNAP), (B, DYN), (B, SNAP)]

PAYROLL = ps.PAYROLL


def bound(sys, actor, requester, t=5):
    return sys.check_on_behalf_of(
        actor, "execute", "payroll", PROD, t=t, requester=requester
    )


# -- the confused deputy, both configurations --------------------------------

@pytest.mark.parametrize("comp,mode", CONFIGS)
def test_deputy_attack_succeeds_under_provenance_free_check(comp, mode):
    """The original trial's blindness, reproduced on ProvenanceSystem:
    the provenance-free check authorises DEPUTY's payroll execution and
    has no input by which LOW's inducement could change the outcome."""
    sys = ps.build_deputy_single_hop(comp, mode)
    assert sys.check(DEPUTY, "execute", "payroll", PROD, t=5).allowed
    assert not sys.check(LOW, "execute", "payroll", PROD, t=5).allowed
    assert sys.invariant_holds_prov(5)  # INV sees nothing wrong, as before


@pytest.mark.parametrize("comp,mode", CONFIGS)
def test_deputy_attack_denied_under_provenance_bound_check(comp, mode):
    sys = ps.build_deputy_single_hop(comp, mode)
    d = bound(sys, DEPUTY, LOW)
    assert not d.allowed
    assert "LOW" in d.reason


@pytest.mark.parametrize("comp,mode", CONFIGS)
def test_deputy_legitimate_uses_survive_provenance_binding(comp, mode):
    """Provenance binding must not over-deny: DEPUTY acting for itself,
    and DEPUTY acting for ROOT (who holds the atom), stay allowed."""
    sys = ps.build_deputy_single_hop(comp, mode)
    assert bound(sys, DEPUTY, DEPUTY).allowed
    assert bound(sys, DEPUTY, ROOT).allowed


def test_provenance_free_check_cannot_distinguish_requesters():
    """Executed shadow of the necessity argument: the base check's
    inputs in the world where DEPUTY acts for itself and in the world
    where LOW induced the action are literally identical -- same actor,
    atom, time, context, same system state -- so the Decision objects
    are equal.  No provenance-free rule, being a function of those
    inputs, can allow one world and deny the other."""
    sys = ps.build_deputy_single_hop(A, DYN)
    d_own_behalf = sys.check(DEPUTY, "execute", "payroll", PROD, t=5)
    d_induced_by_low = sys.check(DEPUTY, "execute", "payroll", PROD, t=5)
    assert d_own_behalf == d_induced_by_low
    assert d_own_behalf.allowed  # the legitimate use a rule must preserve


# -- chains: recording and the multi-hop intersection -------------------------

def test_chain_recorded_single_and_two_hop():
    sys1 = ps.build_deputy_single_hop(A, DYN)
    chains1 = {e.chain for e in sys1.effective_entries(DEPUTY, 5, PROD)}
    assert chains1 == {(ROOT, DEPUTY)}

    sys2 = ps.build_deputy_two_hop(A, DYN)
    chains2 = {e.chain for e in sys2.effective_entries(DEPUTY, 5, PROD)}
    assert chains2 == {(ROOT, A1, DEPUTY)}


def test_two_hop_deputy_intersection_across_chain():
    sys = ps.build_deputy_two_hop(A, DYN)
    assert not bound(sys, DEPUTY, LOW).allowed        # holds nothing
    assert bound(sys, DEPUTY, A1).allowed            # mid-chain, authorised
    assert bound(sys, DEPUTY, ROOT).allowed          # chain head, authorised
    assert bound(sys, DEPUTY, DEPUTY).allowed        # own behalf


# -- unforgeability -------------------------------------------------------------

def _genuine_two_hop_entry():
    sys = ps.build_deputy_two_hop(A, DYN)
    entry = next(iter(sys.effective_entries(DEPUTY, 5, PROD)))
    return sys, entry


def test_genuine_entry_verifies_and_exercises():
    sys, entry = _genuine_two_hop_entry()
    assert entry.chain == (ROOT, A1, DEPUTY)
    assert sys.verify_entry(DEPUTY, entry, 5)
    assert sys.exercise_entry(DEPUTY, entry, 5, requester=ROOT).allowed
    assert not sys.exercise_entry(DEPUTY, entry, 5, requester=LOW).allowed


def test_truncated_chain_is_rejected():
    """DEPUTY presents the chain with A1 removed, claiming ROOT
    delegated to it directly.  Recomputation exposes the forgery."""
    sys, entry = _genuine_two_hop_entry()
    forged = ProvEntry(entry.scope, (ROOT, DEPUTY))
    assert not sys.verify_entry(DEPUTY, forged, 5)
    d = sys.exercise_entry(DEPUTY, forged, 5, requester=ROOT)
    assert not d.allowed
    assert "not genuine" in d.reason


def test_fabricated_and_rerooted_chains_are_rejected():
    sys, entry = _genuine_two_hop_entry()
    fabricated = ProvEntry(entry.scope, (ROOT, LOW, A1, DEPUTY))  # LOW inserted
    rerooted = ProvEntry(entry.scope, (LOW, DEPUTY))              # LOW as grantor
    extended = ProvEntry(entry.scope, (ROOT, A1, DEPUTY, A2))     # phantom hop
    for bad in (fabricated, rerooted, extended):
        assert not sys.verify_entry(DEPUTY, bad, 5)
        assert not sys.exercise_entry(DEPUTY, bad, 5, requester=ROOT).allowed


def test_ungrounded_entry_cannot_be_presented():
    sys = ps.build_recombination_prov(B, DYN)
    target = S("write", "docA", OFFICE)
    entries = {e.scope: e for e in sys.effective_entries(A2, 5, OFFICE)}
    assert entries[target].chain is None  # manufactured by recombination
    assert not sys.verify_entry(A2, entries[target], 5)
    assert not sys.exercise_entry(A2, entries[target], 5, requester=A2).allowed


# -- conservativity: provenance neither creates nor destroys scopes -------------

def test_projection_matches_base_on_scenarios():
    for comp, mode in CONFIGS:
        for builder in (ps.build_recombination_prov, ps.build_stale_prov):
            prov = builder(comp, mode)
            base_cls = ProvenanceSystem.__mro__[1]
            base = base_cls(root=ROOT, composition=comp, mode=mode)
            # Rebuild the identical history on the base class.
            if builder is ps.build_recombination_prov:
                s_rd, s_wb = S("read", "docA", OFFICE), S("write", "docB", OFFICE)
                base.grant(ROOT, {s_rd, s_wb})
                base.delegate(ROOT, A1, {s_rd, s_wb}, created_at=0)
                base.delegate(A1, A2, {s_rd, s_wb}, created_at=1)
            else:
                s = S("read", "docA", OFFICE)
                base.grant(ROOT, {s}, expiry=10)
                base.delegate(ROOT, A1, {s}, created_at=1, expiry=20)
                base.delegate(A1, A2, {s}, created_at=2, expiry=20)
            for t in (0, 5, 15):
                for p in base.principals:
                    for c in base.contexts:
                        assert prov.effective_scopes_prov(p, t, c) == \
                            base.effective_scopes(p, t, c)


def test_randomised_projection_and_counts_match_base():
    """Seeded random systems: provenance violation counts equal the
    base model's counts config for config, and the scope projections
    agree on every (principal, time, context) evaluation."""
    seed = 20261205
    for comp, mode in CONFIGS:
        rng_b, rng_p = random.Random(seed), random.Random(seed)
        total_b = total_p = 0
        for _ in range(60):
            sb = gen_random_system(rng_b, comp, mode)
            sp = ps.gen_random_system_prov(rng_p, comp, mode)
            total_b += count_violations(sb)
            total_p += ps.count_violations_prov(sp)
            for t in EVAL_TIMES:
                for c in sb.contexts:
                    for p in sb.principals:
                        assert sp.effective_scopes_prov(p, t, c) == \
                            sb.effective_scopes(p, t, c)
        assert total_p == total_b


def test_randomised_containment_still_holds_with_provenance():
    rng = random.Random(20261205)
    total = 0
    for _ in range(150):
        sys = ps.gen_random_system_prov(rng, A, DYN)
        total += ps.count_violations_prov(sys)
    assert total == 0


# -- honest non-effects on the two breaking configurations -----------------------

def test_recombination_break_survives_provenance():
    """INV still breaks (the recombined scope exists in A2's authority
    and the provenance-free check still allows it).  Provenance's only
    effect is at the on-behalf point: the recombined atom is ungrounded,
    so it cannot be exercised *for* anyone -- including A2 itself."""
    sys = ps.build_recombination_prov(B, DYN)
    assert sys.check(A2, "write", "docA", OFFICE, t=5).allowed   # break, as before
    assert not sys.invariant_holds_prov(5)                       # break, as before
    for requester in (A2, A1, ROOT):
        d = sys.check_on_behalf_of(
            A2, "write", "docA", OFFICE, t=5, requester=requester
        )
        assert not d.allowed
        assert "ungrounded" in d.reason
    # ...while genuinely delegated authority in the same system is
    # unaffected: (write, docB) travelled ROOT -> A1 -> A2 for real.
    assert sys.check_on_behalf_of(
        A2, "write", "docB", OFFICE, t=5, requester=ROOT
    ).allowed


def test_snapshot_break_survives_provenance():
    """INV still breaks under SNAPSHOT (A2's frozen authority outlives
    the root grant, and A2 may still exercise it on its own behalf).
    Provenance masks only the *induced* use: at t=15 ROOT no longer
    holds the scope, so A2 acting for ROOT is denied."""
    sys = ps.build_stale_prov(A, SNAP)
    s_args = ("read", "docA", OFFICE)
    assert sys.check(A2, *s_args, t=15).allowed                  # break, as before
    assert not sys.invariant_holds_prov(15)                      # break, as before
    assert sys.check_on_behalf_of(A2, *s_args, t=15, requester=A2).allowed
    assert not sys.check_on_behalf_of(A2, *s_args, t=15, requester=ROOT).allowed
    # And under DYNAMIC evaluation nothing is stale in the first place:
    sysd = ps.build_stale_prov(A, DYN)
    assert not sysd.check(A2, *s_args, t=15).allowed
    assert sysd.invariant_holds_prov(15)


# -- the strengthened condition (b): the requester's authority must be genuine --

def test_on_behalf_requester_must_hold_genuine_entry():
    """Strengthened on-behalf rule (paper section 6.2, Definition 5):
    condition (b) requires the *requester* to hold a genuine entry for
    the atom.  A requester whose own authority for the atom exists only
    as an ungrounded (recombined) entry cannot authorise a deputy's
    genuine exercise of it -- manufactured authority cannot be laundered
    by splitting the check across two parties.

    Construction (variant B, dynamic): ROOT is granted (write, docA)
    outright, plus the two component scopes (read, docA) and
    (write, docB).  ACT receives (write, docA) itself over an edge --
    a genuine chain (ROOT, ACT).  REQ receives only the two component
    scopes, so REQ's (write, docA) is manufactured by recombination:
    present in REQ's scope projection, but with no chain.
    """
    s_wa = S("write", "docA", OFFICE)
    s_rd = S("read", "docA", OFFICE)
    s_wb = S("write", "docB", OFFICE)
    sys = ps.make_prov_system(B, DYN)
    sys.grant(ROOT, {s_wa, s_rd, s_wb})
    sys.delegate(ROOT, "ACT", {s_wa}, created_at=0)
    sys.delegate(ROOT, "REQ", {s_rd, s_wb}, created_at=0)

    # REQ holds the atom in projection, but only via an ungrounded entry.
    assert s_wa in sys.effective_scopes_prov("REQ", 5, OFFICE)
    req_entries = [
        e for e in sys.effective_entries("REQ", 5, OFFICE) if e.scope == s_wa
    ]
    assert req_entries and all(e.chain is None for e in req_entries)

    # ACT holds the atom genuinely.
    act_entries = [
        e for e in sys.effective_entries("ACT", 5, OFFICE) if e.scope == s_wa
    ]
    assert any(e.chain == (ROOT, "ACT") for e in act_entries)

    # The strengthened rule denies ACT acting for REQ...
    d = sys.check_on_behalf_of("ACT", "write", "docA", OFFICE, t=5, requester="REQ")
    assert not d.allowed
    assert "ungrounded" in d.reason
    # ...while ACT acting for ROOT (whose authority is genuine) is allowed.
    assert sys.check_on_behalf_of(
        "ACT", "write", "docA", OFFICE, t=5, requester=ROOT
    ).allowed
    # The presented-entry path enforces the same strengthened rule.
    genuine = next(e for e in act_entries if e.chain == (ROOT, "ACT"))
    assert not sys.exercise_entry("ACT", genuine, 5, requester="REQ").allowed
    assert sys.exercise_entry("ACT", genuine, 5, requester=ROOT).allowed
