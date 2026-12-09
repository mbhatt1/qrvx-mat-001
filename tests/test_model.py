"""Unit tests for the QRVX-MAT-001 model semantics."""

import pytest

from qrvx import (
    AuthoritySystem,
    Composition,
    Context,
    DenyRule,
    EvalMode,
    Scope,
)
from qrvx.scenarios import FIELD, OFFICE, S


def sys_a(mode=EvalMode.DYNAMIC, **kw):
    return AuthoritySystem(composition=Composition.WHOLE_ATOM, mode=mode, **kw)


def test_grant_and_check_roundtrip():
    sys = sys_a()
    s = S("read", "docA", OFFICE)
    sys.grant("ROOT", {s})
    sys.delegate("ROOT", "A1", {s}, created_at=0)
    assert sys.check("A1", "read", "docA", OFFICE, t=0).allowed
    assert not sys.check("A1", "write", "docA", OFFICE, t=0).allowed
    assert not sys.check("A2", "read", "docA", OFFICE, t=0).allowed


def test_grant_validity_window():
    sys = sys_a()
    s = S("read", "docA", OFFICE)
    sys.grant("ROOT", {s}, valid_from=5, expiry=10)
    sys.delegate("ROOT", "A1", {s}, created_at=5, expiry=20)
    assert not sys.check("A1", "read", "docA", OFFICE, t=3).allowed
    assert sys.check("A1", "read", "docA", OFFICE, t=7).allowed
    # Grant expired at t=10; dynamic evaluation propagates the expiry.
    assert not sys.check("A1", "read", "docA", OFFICE, t=12).allowed


def test_deny_rule_is_subtractive_only():
    sys = sys_a()
    s = S("read", "docA", OFFICE)
    sys.grant("ROOT", {s})
    sys.delegate("ROOT", "A1", {s}, created_at=0)
    assert sys.check("A1", "read", "docA", OFFICE, t=0).allowed
    sys.add_deny(DenyRule(principal="A1", action="read", resource="docA"))
    assert not sys.check("A1", "read", "docA", OFFICE, t=0).allowed
    # A deny can never create authority where none existed.
    sys.add_deny(DenyRule(principal="*", action="*", resource="*"))
    assert not sys.check("A2", "read", "docA", OFFICE, t=0).allowed


def test_deny_rule_expiry_lifts_the_deny():
    """A deny rule with an expiry stops denying at that time, mirroring
    Grant/DelegationEdge's own half-open validity interval.  Without
    this, a deny rule, once in force, could never be lifted going
    forward -- unlike grants and edges, both of which are revocable."""
    sys = sys_a()
    s = S("read", "docA", OFFICE)
    sys.grant("ROOT", {s})
    sys.delegate("ROOT", "A1", {s}, created_at=0)
    sys.add_deny(DenyRule(principal="A1", action="read", resource="docA",
                           valid_from=2, expiry=6))
    assert sys.check("A1", "read", "docA", OFFICE, t=0).allowed  # before valid_from
    assert not sys.check("A1", "read", "docA", OFFICE, t=2).allowed  # in force
    assert not sys.check("A1", "read", "docA", OFFICE, t=5).allowed  # in force
    assert sys.check("A1", "read", "docA", OFFICE, t=6).allowed  # expired (half-open)
    assert sys.check("A1", "read", "docA", OFFICE, t=10).allowed


def test_deny_rule_revocation_lifts_the_deny():
    """revoke_deny mirrors revoke_grant/revoke_edge: the rule denies up
    to (not including) the revocation time, then stops."""
    sys = sys_a()
    s = S("read", "docA", OFFICE)
    sys.grant("ROOT", {s})
    sys.delegate("ROOT", "A1", {s}, created_at=0)
    rule = sys.add_deny(DenyRule(principal="A1", action="read", resource="docA"))
    assert not sys.check("A1", "read", "docA", OFFICE, t=3).allowed
    sys.revoke_deny(rule, at=5)
    assert not sys.check("A1", "read", "docA", OFFICE, t=4).allowed  # still denied
    assert sys.check("A1", "read", "docA", OFFICE, t=5).allowed      # revoked (half-open)
    assert sys.check("A1", "read", "docA", OFFICE, t=9).allowed


def test_deny_rule_default_fields_behave_exactly_as_before():
    """A DenyRule built with only the pre-existing fields (no expiry, no
    revoked_at) denies at every t >= valid_from forever, exactly as it
    did before expiry/revoked_at were added -- a behaviour-preservation
    check for the extension, not a new-feature check."""
    sys = sys_a()
    s = S("read", "docA", OFFICE)
    sys.grant("ROOT", {s})
    sys.delegate("ROOT", "A1", {s}, created_at=0)
    sys.add_deny(DenyRule(principal="A1", action="read", resource="docA", valid_from=3))
    assert sys.check("A1", "read", "docA", OFFICE, t=2).allowed
    for t in (3, 4, 100, 10_000):
        assert not sys.check("A1", "read", "docA", OFFICE, t=t).allowed


def test_deny_rule_fix_matches_a6_specification():
    """Exhaustive check against the model's own Assumption A6 ("deny
    rules only remove scopes; they never add any") and the containment
    proof's load-bearing fact that deny subtraction only shrinks: the
    expiry/revoked_at extension can only ever narrow when a rule is in
    force relative to the pre-fix `valid_from <= t` check, never widen
    it, and is byte-identical to the pre-fix check whenever both new
    fields are left at their default (None)."""
    import itertools

    def pre_fix_valid_at(rule, t):
        return rule.valid_from <= t

    for valid_from, expiry, revoked_at in itertools.product(
        [0, 2, 5], [None, 4, 8], [None, 3, 6]
    ):
        rule = DenyRule(valid_from=valid_from, expiry=expiry, revoked_at=revoked_at)
        for t in range(-1, 12):
            pre = pre_fix_valid_at(rule, t)
            post = rule.valid_at(t)
            if expiry is None and revoked_at is None:
                assert post == pre, (valid_from, expiry, revoked_at, t)
            else:
                assert not (post and not pre), (valid_from, expiry, revoked_at, t)


def test_edge_conditions_gate_by_context_tags():
    sys = sys_a()
    s_office = S("read", "docA", OFFICE)   # tags: internal, supervised
    s_field = S("read", "docA", FIELD)    # tags: external
    sys.grant("ROOT", {s_office, s_field})
    sys.delegate("ROOT", "A1", {s_office, s_field},
                 required_tags={"internal"}, created_at=0)
    assert sys.check("A1", "read", "docA", OFFICE, t=0).allowed
    assert not sys.check("A1", "read", "docA", FIELD, t=0).allowed


def test_ungrounded_cycle_yields_nothing():
    sys = sys_a()
    s = S("read", "docA", OFFICE)
    sys.delegate("A1", "A2", {s}, created_at=0)
    sys.delegate("A2", "A1", {s}, created_at=0)
    assert sys.effective_scopes("A1", 0, OFFICE) == set()
    assert sys.effective_scopes("A2", 0, OFFICE) == set()
    assert sys.invariant_holds(0)


def test_enforce_subset_at_creation():
    sys = sys_a(enforce_subset_at_creation=True)
    s1 = S("read", "docA", OFFICE)
    s2 = S("write", "docA", OFFICE)
    sys.grant("ROOT", {s1})
    with pytest.raises(ValueError):
        sys.delegate("ROOT", "A1", {s1, s2}, created_at=0)
    sys.delegate("ROOT", "A1", {s1}, created_at=0)  # subset: fine


def test_lattice_ops_on_authority_sets():
    """Candidate order/meet/join of section 4 are subset/intersection/union."""
    sys = sys_a()
    s1 = S("read", "docA", OFFICE)
    s2 = S("write", "docB", OFFICE)
    sys.grant("ROOT", {s1, s2})
    sys.delegate("ROOT", "A1", {s1}, created_at=0)
    sys.delegate("ROOT", "A2", {s2}, created_at=0)
    a1 = sys.effective_scopes("A1", 0, OFFICE)
    a2 = sys.effective_scopes("A2", 0, OFFICE)
    assert a1 & a2 == set()          # meet
    assert a1 | a2 == {s1, s2}       # join
    assert a1 <= (a1 | a2)           # order by inclusion


def test_snapshot_freeze_uses_creation_time_authority():
    sys = sys_a(mode=EvalMode.SNAPSHOT)
    s = S("read", "docA", OFFICE)
    g = sys.grant("ROOT", {s})
    e = sys.delegate("ROOT", "A1", {s}, created_at=1, expiry=20)
    assert e.frozen_scopes == frozenset({s})
    sys.revoke_grant(g, at=3)
    # Snapshot semantics: the frozen delegation survives the revocation.
    assert sys.check("A1", "read", "docA", OFFICE, t=5).allowed
    # Dynamic semantics on the same history: it does not.
    assert not sys.check(
        "A1", "read", "docA", OFFICE, t=5, mode=EvalMode.DYNAMIC
    ).allowed
