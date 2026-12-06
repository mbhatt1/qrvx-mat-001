"""QRVX-MAT-001, Ken edit round, Phase 3b: Proposition 3 (bounded
staleness) -- randomised measurement of the expiry / revocation channels
under snapshot (capability-token) semantics, variant A (WHOLE_ATOM)
throughout.

Definitions (see PAPER-1-FINAL.md, Proposition 3):

  * INV_Delta at (p, t, c): every scope in Auth(p, t, c) lies in the
    union of RootPool(tau, c) over tau in [t - Delta, t].
  * Staleness of a held scope s at (p, t, c):
        t - max{ tau <= t : s in RootPool(tau, c) }.
    INV_Delta is exactly "staleness <= Delta everywhere".  Under variant
    A every held scope traces to a direct grant, so the max exists;
    the measurement asserts this rather than assuming it silently.
  * K(p, t): length of the longest delegation chain ending at p,
    computed over edges valid at t by following delegator links
    backwards from p (DFS, simple paths).  A secondary diagnostic,
    K_root(p, t), counts only chains that still reach ROOT over edges
    valid at t; it collapses to 0 once the first link of a chain has
    expired, even while a downstream edge still carries a stale scope,
    so the per-principal bound is stated with K.  Both are recorded.

Experiments (seed 20261205, 400 systems each, all integer times
0..24, Delta = 4):

  E1  base freeze (iterated_freeze=False) + edge lifetime cap Delta,
      revocations ON.  Claim: INV_Delta holds everywhere (the freeze
      rests on the delegator's *dynamic* authority at creation, plus
      Theorem 1, and the cap bounds the freeze's lifetime).
  E2  iterated freeze (holder-side token derivation) + cap Delta,
      revocations ON.  Claims: (i) staleness <= K(p, t) * Delta for
      every held scope; (ii) TEETH: INV_Delta fails somewhere --
      staleness compounds along iterated chains.  Whether (ii) is
      observed in this sample is reported with diagnostics, never
      forced: the generator's edge-creation window (t = 0..4) precedes
      every grant expiry (6..16), so base and iterated freezes can
      coincide on a sample even though the semantics differ.
  E3a iterated freeze + cap + expiry attenuation, revocations OFF.
      Claim (strong): plain check-time INV has ZERO violations --
      attenuation closes the expiry channel completely (a scope flowing
      at t is grounded in a grant unexpired at t, since along its chain
      edge_k.expiry <= ... <= edge_1.expiry <= grant.expiry and edge_k
      is valid at t).  INV_Delta then holds trivially.
  E3b iterated freeze + cap + expiry attenuation, revocations ON.
      Claims: plain INV violations occur in > 0 systems (the
      revocation witness survives attenuation -- attenuation bounds the
      expiry channel only, revocation does not shorten edges); and
      INV_Delta is *expected* to fail somewhere (revocation staleness
      is not bounded by Delta at depth).  If the sample does not show
      staleness > Delta, the observed maximum and the depth /
      revocation counts are reported as-is.

The generator below is a parameterised copy of
qrvx.scenarios.gen_random_system (same universe, grant / edge
distributions and seed discipline), with knobs for iterated freeze,
an edge lifetime cap (edge.expiry := min(chosen expiry, created_at +
Delta), assigned at creation), expiry attenuation (assigned at
creation; see _attenuated_expiry), and revocations on/off.  The
original generator constructs AuthoritySystem itself and cannot carry
these knobs, hence the copy.
"""

from __future__ import annotations

import bisect
import json
import math
import os
import random
from typing import Dict, List, Optional

from .model import AuthoritySystem, Composition, DenyRule, EvalMode, Scope
from .scenarios import FIELD, OFFICE, ROOT, S

SEED = 20261205
N_SYSTEMS = 400
DELTA = 4
T_MAX = 24
EVAL_TIMES = tuple(range(T_MAX + 1))


# ---------------------------------------------------------------------------
# Parameterised generator (copy of scenarios.gen_random_system + knobs)
# ---------------------------------------------------------------------------

def _chain_bound(sys: AuthoritySystem, q: str, s: Scope, tau: int, cutoff: int):
    """bound(q, s, tau): the earliest time the grounding of scope ``s``
    for principal ``q`` can end through the *expiry* channel, looking at
    grants and at edges strictly earlier than ``cutoff`` in creation
    order (the edges that existed when the edge being attenuated was
    created).  Returns math.inf when no finite bound is known.

    bound(q, s, tau) = min of
      * expiries of grants to q valid at tau containing s
        (None expiry = +inf), and
      * for each edge e' into q created <= tau with s in
        e'.frozen_scopes: min(e'.expiry or +inf,
                               bound(e'.delegator, s, e'.created_at)).
    The recursion is over strictly earlier edges (cutoff decreases), so
    it terminates even on cyclic delegation graphs.  Revocation times
    deliberately do NOT enter the bound: attenuation governs expiry
    only, which is exactly why the revocation witness survives it.
    """
    best = math.inf
    for g in sys.grants:
        if g.principal == q and s in g.scopes and g.valid_at(tau):
            best = min(best, g.expiry if g.expiry is not None else math.inf)
    for i, e in enumerate(sys.edges):
        if i >= cutoff:
            break
        if e.delegate == q and e.created_at <= tau and s in e.frozen_scopes:
            sub = _chain_bound(sys, e.delegator, s, e.created_at, i)
            best = min(best, e.expiry if e.expiry is not None else math.inf, sub)
    return best


def _attenuated_expiry(sys: AuthoritySystem, edge, cutoff: int) -> Optional[int]:
    """Expiry for ``edge`` under cap + attenuation, computed from the
    state at its creation (grants / earlier edges as they then were,
    earlier edges already carrying their own attenuated expiries):

        min(edge.expiry or +inf, created_at + DELTA, chain_bound)

    where chain_bound = min over the edge's frozen scopes s of
    bound(delegator, s, created_at).  +inf is written back as None.
    """
    chain_bound = math.inf
    for s in edge.frozen_scopes:
        chain_bound = min(
            chain_bound, _chain_bound(sys, edge.delegator, s, edge.created_at, cutoff)
        )
    new = min(
        edge.expiry if edge.expiry is not None else math.inf,
        edge.created_at + DELTA,
        chain_bound,
    )
    return None if math.isinf(new) else int(new)


def gen_random_system_p3(
    rng: random.Random,
    *,
    iterated_freeze: bool = False,
    lifetime_cap: Optional[int] = DELTA,
    attenuation: bool = False,
    revocations: bool = True,
) -> AuthoritySystem:
    """Parameterised copy of scenarios.gen_random_system under SNAPSHOT
    semantics, variant A.  Cap / attenuation are applied by assigning
    edge.expiry immediately after each delegate() call, before later
    edges are created, so later freezes see earlier edges' final
    expiries.  (Mutating edge.expiry after creation is legitimate:
    snapshot evaluation reads only frozen_scopes + edge validity.)
    """
    actions = rng.sample(["read", "write", "execute"], rng.randint(2, 3))
    resources = rng.sample(["docA", "docB", "db1"], rng.randint(2, 3))
    contexts = [OFFICE, FIELD]
    universe = [S(a, r, c) for a in actions for r in resources for c in contexts]

    sys = AuthoritySystem(
        root=ROOT,
        composition=Composition.WHOLE_ATOM,
        mode=EvalMode.SNAPSHOT,
        iterated_freeze=iterated_freeze,
    )
    agents = [f"A{i}" for i in range(1, rng.randint(3, 5) + 1)]
    for a in agents:
        sys.add_principal(a)

    # Direct grants: root only, 1-3 grants.
    for _ in range(rng.randint(1, 3)):
        scopes = rng.sample(universe, rng.randint(1, 4))
        expiry = rng.choice([None, None, rng.randint(6, 16)])
        g = sys.grant(ROOT, scopes, expiry=expiry)
        if revocations and rng.random() < 0.25:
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
        edge_index = len(sys.edges) - 1
        if attenuation:
            e.expiry = _attenuated_expiry(sys, e, edge_index)
        elif lifetime_cap is not None:
            capped = min(
                e.expiry if e.expiry is not None else math.inf,
                created + lifetime_cap,
            )
            e.expiry = int(capped)
        if revocations and rng.random() < 0.2:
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


# ---------------------------------------------------------------------------
# Path lengths K(p, t)
# ---------------------------------------------------------------------------

def path_lengths_chain(sys: AuthoritySystem, t: int) -> Dict[str, int]:
    """K(p, t): longest delegation chain ending at p over edges valid
    at t, following delegator links backwards from p (DFS over simple
    paths).  K(ROOT, t) = 0; a principal with no valid incoming edge
    has K = 0."""
    incoming: Dict[str, List[str]] = {}
    for e in sys.edges:
        if e.valid_at(t):
            incoming.setdefault(e.delegate, []).append(e.delegator)
    out: Dict[str, int] = {}
    for p in sys.principals:
        best = 0
        stack = [(p, 0, frozenset({p}))]
        while stack:
            node, depth, seen = stack.pop()
            best = max(best, depth)
            for prev in incoming.get(node, []):
                if prev not in seen:
                    stack.append((prev, depth + 1, seen | {prev}))
        out[p] = best
    return out


def path_lengths_root(sys: AuthoritySystem, t: int) -> Dict[str, int]:
    """K_root(p, t) (diagnostic): longest chain ROOT -> ... -> p over
    edges valid at t; 0 for principals no longer reachable from ROOT at
    t.  Recorded because it collapses exactly when a chain's first link
    expires, which is when stale scopes are most interesting."""
    outgoing: Dict[str, List[str]] = {}
    for e in sys.edges:
        if e.valid_at(t):
            outgoing.setdefault(e.delegator, []).append(e.delegate)
    out = {p: 0 for p in sys.principals}
    stack = [(ROOT, 0, frozenset({ROOT}))]
    while stack:
        node, depth, seen = stack.pop()
        out[node] = max(out[node], depth)
        for nxt in outgoing.get(node, []):
            if nxt not in seen:
                stack.append((nxt, depth + 1, seen | {nxt}))
    return out


# ---------------------------------------------------------------------------
# Measurement
# ---------------------------------------------------------------------------

def measure_system(sys: AuthoritySystem) -> Dict:
    """Staleness / invariant measurements for one system over all
    integer times 0..T_MAX.  RootPool(tau, c) sets are precomputed once
    per system and reused across principals and times (the naive
    per-cell evaluator would redo this work hundreds of times).
    Effective authority is taken from sys._eff_all once per time --
    the same fixed point effective_scopes() filters per context.
    """
    # Per context: scope -> sorted list of times tau with s in RootPool(tau, c).
    pool_times: Dict = {}
    for c in sys.contexts:
        seen: Dict[Scope, List[int]] = {}
        for tau in EVAL_TIMES:
            for s in sys.root_pool(tau, c):
                seen.setdefault(s, []).append(tau)
        pool_times[c] = seen

    cells = 0
    max_staleness = 0
    inv_delta_violations = 0
    plain_inv_violations = 0
    k_delta_violations = 0
    k_root_delta_violations = 0
    max_k = 0
    max_k_root = 0
    has_depth_ge_2 = False

    for t in EVAL_TIMES:
        eff = sys._eff_all(t, EvalMode.SNAPSHOT)
        k_chain = path_lengths_chain(sys, t)
        k_root = path_lengths_root(sys, t)
        max_k = max(max_k, max(k_chain.values(), default=0))
        max_k_root = max(max_k_root, max(k_root.values(), default=0))
        if any(v >= 2 for v in k_chain.values()):
            has_depth_ge_2 = True
        for p, scopes in eff.items():
            for s in scopes:
                taus = pool_times[s.context].get(s)
                assert taus, (
                    f"held scope {s!r} for {p} at t={t} traces to no grant"
                )
                i = bisect.bisect_right(taus, t) - 1
                assert i >= 0, (
                    f"held scope {s!r} for {p} at t={t} has no RootPool "
                    f"time <= t"
                )
                staleness = t - taus[i]
                cells += 1
                max_staleness = max(max_staleness, staleness)
                if staleness > DELTA:
                    inv_delta_violations += 1
                if staleness > 0:
                    plain_inv_violations += 1
                if staleness > k_chain.get(p, 0) * DELTA:
                    k_delta_violations += 1
                if staleness > k_root.get(p, 0) * DELTA:
                    k_root_delta_violations += 1

    return {
        "cells": cells,
        "max_staleness": max_staleness,
        "inv_delta_violations": inv_delta_violations,
        "plain_inv_violations": plain_inv_violations,
        "k_delta_violations": k_delta_violations,
        "k_root_delta_violations": k_root_delta_violations,
        "max_k": max_k,
        "max_k_root": max_k_root,
        "has_depth_ge_2_chain": has_depth_ge_2,
        "revoked_grants": sum(1 for g in sys.grants if g.revoked_at is not None),
        "revoked_edges": sum(1 for e in sys.edges if e.revoked_at is not None),
    }


def run_experiment(n_systems: int = N_SYSTEMS, seed: int = SEED, **knobs) -> Dict:
    """Generate ``n_systems`` systems under one configuration and
    aggregate the per-system measurements."""
    rng = random.Random(seed)
    agg = {
        "systems": n_systems,
        "cells": 0,
        "max_staleness": 0,
        "inv_delta_violations": 0,
        "plain_inv_violations": 0,
        "k_delta_violations": 0,
        "k_root_delta_violations": 0,
        "max_k": 0,
        "max_k_root": 0,
        "systems_with_inv_delta_violations": 0,
        "systems_with_plain_inv_violations": 0,
        "systems_with_depth_ge_2_chain": 0,
        "systems_with_revocations": 0,
        "revoked_grants": 0,
        "revoked_edges": 0,
    }
    for _ in range(n_systems):
        m = measure_system(gen_random_system_p3(rng, **knobs))
        agg["cells"] += m["cells"]
        agg["max_staleness"] = max(agg["max_staleness"], m["max_staleness"])
        agg["inv_delta_violations"] += m["inv_delta_violations"]
        agg["plain_inv_violations"] += m["plain_inv_violations"]
        agg["k_delta_violations"] += m["k_delta_violations"]
        agg["k_root_delta_violations"] += m["k_root_delta_violations"]
        agg["max_k"] = max(agg["max_k"], m["max_k"])
        agg["max_k_root"] = max(agg["max_k_root"], m["max_k_root"])
        agg["systems_with_inv_delta_violations"] += bool(m["inv_delta_violations"])
        agg["systems_with_plain_inv_violations"] += bool(m["plain_inv_violations"])
        agg["systems_with_depth_ge_2_chain"] += bool(m["has_depth_ge_2_chain"])
        agg["systems_with_revocations"] += bool(
            m["revoked_grants"] or m["revoked_edges"]
        )
        agg["revoked_grants"] += m["revoked_grants"]
        agg["revoked_edges"] += m["revoked_edges"]
    return agg


def iterated_freeze_divergence(n_systems: int = N_SYSTEMS, seed: int = SEED) -> Dict:
    """Paired diagnostic for E2's teeth: generate the base-freeze and
    iterated-freeze systems from the *same* seed stream and compare
    every edge's frozen scopes.  If the two semantics never diverge on
    this generator, compounding staleness cannot appear in the sample
    no matter how the downstream measurement is sliced."""
    rng_base = random.Random(seed)
    rng_iter = random.Random(seed)
    systems_differing = 0
    edges_differing = 0
    edges_total = 0
    for _ in range(n_systems):
        base = gen_random_system_p3(
            rng_base, iterated_freeze=False, lifetime_cap=DELTA, revocations=True
        )
        it = gen_random_system_p3(
            rng_iter, iterated_freeze=True, lifetime_cap=DELTA, revocations=True
        )
        fb = [e.frozen_scopes for e in base.edges]
        fi = [e.frozen_scopes for e in it.edges]
        edges_total += len(fb)
        d = sum(1 for x, y in zip(fb, fi) if x != y)
        edges_differing += d
        systems_differing += bool(d)
    return {
        "systems_compared": n_systems,
        "systems_where_iterated_freeze_differs": systems_differing,
        "edges_where_frozen_scopes_differ": edges_differing,
        "edges_total": edges_total,
    }


def run_all(n_systems: int = N_SYSTEMS, seed: int = SEED) -> Dict:
    """Run E1, E2, E3a, E3b and assemble the results document, with each
    claim's outcome recorded from the measured numbers."""
    e1 = run_experiment(
        n_systems, seed,
        iterated_freeze=False, lifetime_cap=DELTA, attenuation=False,
        revocations=True,
    )
    e1["claim_inv_delta_holds"] = e1["inv_delta_violations"] == 0

    e2 = run_experiment(
        n_systems, seed,
        iterated_freeze=True, lifetime_cap=DELTA, attenuation=False,
        revocations=True,
    )
    e2["claim_k_delta_bound_holds"] = e2["k_delta_violations"] == 0
    e2["claim_teeth_inv_delta_fails"] = e2["inv_delta_violations"] > 0
    e2["iterated_freeze_divergence"] = iterated_freeze_divergence(n_systems, seed)

    e3a = run_experiment(
        n_systems, seed,
        iterated_freeze=True, lifetime_cap=DELTA, attenuation=True,
        revocations=False,
    )
    e3a["claim_plain_inv_holds"] = e3a["plain_inv_violations"] == 0
    e3a["claim_inv_delta_holds"] = e3a["inv_delta_violations"] == 0

    e3b = run_experiment(
        n_systems, seed,
        iterated_freeze=True, lifetime_cap=DELTA, attenuation=True,
        revocations=True,
    )
    e3b["claim_revocation_witness_survives"] = (
        e3b["systems_with_plain_inv_violations"] > 0
    )
    e3b["claim_inv_delta_fails"] = e3b["inv_delta_violations"] > 0
    e3b["inv_delta_outcome"] = (
        "observed_in_sample" if e3b["claim_inv_delta_fails"]
        else "not_observed_in_sample"
    )

    return {
        "seed": seed,
        "systems_per_configuration": n_systems,
        "delta": DELTA,
        "eval_times": list(EVAL_TIMES),
        "composition": "A (WHOLE_ATOM)",
        "mode": "SNAPSHOT",
        "experiments": {
            "E1_base_freeze_cap_revocations": e1,
            "E2_iterated_freeze_cap_revocations": e2,
            "E3a_expiry_only": e3a,
            "E3b_with_revocations": e3b,
        },
    }


def main() -> None:
    results = run_all()
    out_path = os.path.join(
        os.path.dirname(os.path.dirname(os.path.abspath(__file__))),
        "results",
        "prop3_measurements.json",
    )
    with open(out_path, "w") as f:
        json.dump(results, f, indent=2)
    for name, r in results["experiments"].items():
        print(
            f"{name}: systems={r['systems']} cells={r['cells']} "
            f"max_staleness={r['max_staleness']} "
            f"inv_delta_violations={r['inv_delta_violations']} "
            f"plain_inv_violations={r['plain_inv_violations']} "
            f"k_delta_violations={r['k_delta_violations']} "
            f"max_k={r['max_k']}"
        )
    print(f"wrote {out_path}")


if __name__ == "__main__":
    main()
