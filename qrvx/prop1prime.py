"""QRVX-MAT-001, Ken edit round: executable checker for Proposition 1'.

Proposition 1' (safe recombination).  Under variant-B composition
(Composition.RECOMBINE) with DYNAMIC evaluation, the safety invariant
INV holds at (p, t, c) if and only if Ken's condition holds there:

    letting D_p(t) be p's edge-derived scope set at time t (the
    pre-closure ``derived`` set of the fixed point), if
    c in pi_C(D_p(t)) then

        pi_A(D_p(t)) x pi_R(D_p(t)) x {c}  subseteq  RootPool(t, c),

where a recombined scope counts as violating only if it is not denied
at p (deny rules subtract it from Auth, so it is never held).

Why the characterisation is exact in this model: the evaluator computes
derived sets over ALL contexts and filters at query time, so D_p(t) is
context-free and the variant-B closure at context c is exactly
pi_A(D_p) x pi_R(D_p) x {c} whenever some derived scope carries context
c.  A principal's effective set is (Direct(p) u close(D_p)) - Denied(p);
direct grants are in RootPool by definition, and every whole derived
scope is inductively grounded in direct grants valid at t, hence also
in RootPool.  So under B/dynamic the only possible violations are
manufactured (recombined) scopes, and the product characterisation
above must match ``invariant_violations`` cell by cell.  The corpus
test in tests/test_prop1prime.py asserts exactly that equivalence, and
the corpus run below (``python -m qrvx.prop1prime``) reproduces the
paper's B/dynamic randomised row (21 violating systems, 152
incidences) as a sanity anchor before checking the equivalence.
"""

from __future__ import annotations

import itertools
import json
import random
from pathlib import Path
from typing import Dict, Set, Tuple

from .model import AuthoritySystem, Composition, Context, EvalMode, Scope
from .scenarios import EVAL_TIMES, count_violations, gen_random_system

SEED = 20261205
CORPUS_CASES = 400
RESULTS = Path(__file__).resolve().parent.parent / "results" / "prop1prime_check.json"


def derived_scopes(sys: AuthoritySystem, t: int) -> Dict[str, Set[Scope]]:
    """D_p(t) for every principal p: the pre-closure edge-derived scope
    set at the DYNAMIC fixed point.

    Recomputed from the converged effective sets exactly as _eff_all's
    dynamic branch defines it: at convergence,

        derived_p = union over valid incoming edges e of
                    {s in e.scopes : e.condition_ok(s), s in eff[e.delegator]}

    where eff is the converged (post-deny, post-closure) fixed point.
    """
    eff = sys._eff_all(t, EvalMode.DYNAMIC)
    derived: Dict[str, Set[Scope]] = {p: set() for p in sys.principals}
    for e in sys.edges:
        if not e.valid_at(t):
            continue
        held_by_delegator = eff.get(e.delegator, set())
        derived[e.delegate] |= {
            s for s in e.scopes if e.condition_ok(s) and s in held_by_delegator
        }
    return derived


def condition_failures(
    sys: AuthoritySystem, t: int
) -> Set[Tuple[str, Context, Scope]]:
    """All (principal, context, scope) triples where Ken's condition
    fails at time t: s = Scope(a, r, c) with a in pi_A(D_p(t)),
    r in pi_R(D_p(t)), c in pi_C(D_p(t)), s not in RootPool(t, c), and
    s not denied at p at t."""
    derived = derived_scopes(sys, t)
    failures: Set[Tuple[str, Context, Scope]] = set()
    pools: Dict[Context, Set[Scope]] = {}
    for p, d_p in derived.items():
        if not d_p:
            continue
        actions = {s.action for s in d_p}
        resources = {s.resource for s in d_p}
        contexts = {s.context for s in d_p}
        for c in contexts:
            if c not in pools:
                pools[c] = sys.root_pool(t, c)
            pool = pools[c]
            for a, r in itertools.product(actions, resources):
                s = Scope(a, r, c)
                if s not in pool and not sys._denied(p, s, t):
                    failures.add((p, c, s))
    return failures


def check_corpus(cases: int = CORPUS_CASES, seed: int = SEED) -> dict:
    """Run the paper's corpus procedure (bench/measure.py
    randomised_json) restricted to B/dynamic -- rng seeded once and
    shared sequentially across all systems -- and check, for every
    system, every t in EVAL_TIMES, and every non-root (p, c) cell, that
    invariant violations are non-empty iff Ken's condition fails there.
    """
    rng = random.Random(seed)
    cells_checked = 0
    mismatches = []
    violating_systems = 0
    total_incidences = 0
    for i in range(cases):
        sys = gen_random_system(rng, Composition.RECOMBINE, EvalMode.DYNAMIC)
        incidences = count_violations(sys)
        total_incidences += incidences
        violating_systems += 1 if incidences else 0
        for t in EVAL_TIMES:
            violations = sys.invariant_violations(t)
            failures = condition_failures(sys, t)
            fail_cells = {(p, c) for (p, c, _s) in failures}
            for p in sys.principals:
                if p == sys.root:
                    continue
                for c in sys.contexts:
                    cells_checked += 1
                    has_violation = bool(violations.get(p, {}).get(c))
                    has_failure = (p, c) in fail_cells
                    if has_violation != has_failure:
                        mismatches.append(
                            {
                                "system": i,
                                "t": t,
                                "principal": p,
                                "context": c.name,
                                "violation_scopes": sorted(
                                    repr(s)
                                    for s in violations.get(p, {}).get(c, set())
                                ),
                                "condition_failure_scopes": sorted(
                                    repr(s)
                                    for (fp, fc, s) in failures
                                    if fp == p and fc == c
                                ),
                            }
                        )
    return {
        "proposition": "1' (safe recombination): B/dynamic INV iff Ken's condition",
        "seed": seed,
        "systems_checked": cases,
        "cells_checked": cells_checked,
        "mismatches": len(mismatches),
        "mismatch_details": mismatches,
        "violating_systems": violating_systems,
        "total_violating_incidences": total_incidences,
        "paper_b_dynamic_row": {
            "cases_with_violation": 21,
            "total_violating_incidences": 152,
        },
    }


def main() -> None:
    outcome = check_corpus()
    RESULTS.parent.mkdir(parents=True, exist_ok=True)
    RESULTS.write_text(json.dumps(outcome, indent=2))
    print(json.dumps(outcome, indent=2))


if __name__ == "__main__":
    main()
