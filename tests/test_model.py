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
