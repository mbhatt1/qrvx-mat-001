"""QRVX-MAT-001 section-8 measurements.

Runs, and writes to results/measurements.json:
  * the section-8 scenario matrix under all four semantics combinations;
  * seeded randomised invariant testing (400 systems per combination):
    cases run, cases with >= 1 violation, total violating incidences,
    and evaluation coverage (principal x time x context evaluations);
  * enforcement-check decision latency on a fixed benchmark system
    (naive evaluator: full fixed-point recomputation per check);
  * the legitimate-chain false-denial probe.

Run:  .venv/bin/python -m bench.measure
"""

from __future__ import annotations

import json
import platform
import random
import statistics
import sys
import time
from pathlib import Path

sys.path.insert(0, str(Path(__file__).resolve().parent.parent))

from qrvx.model import AuthoritySystem, Composition, EvalMode  # noqa: E402
from qrvx.scenarios import (  # noqa: E402
    EVAL_TIMES,
    FIELD,
    OFFICE,
    PROD,
    ROOT,
    S,
    count_violations,
    gen_random_system,
    run_scenario_matrix,
)

SEED = 20261205
RANDOM_CASES = 400
RESULTS = Path(__file__).resolve().parent.parent / "results" / "measurements.json"

A, B = Composition.WHOLE_ATOM, Composition.RECOMBINE
DYN, SNAP = EvalMode.DYNAMIC, EvalMode.SNAPSHOT
CONFIGS = [(A, DYN), (A, SNAP), (B, DYN), (B, SNAP)]


def scenario_matrix_json():
    rows = run_scenario_matrix()
    out = {}
    for name, per_config in rows.items():
        out[name] = {}
        for (comp, mode), o in per_config.items():
            out[name][f"{comp}/{mode}"] = {
                "decisions": [
                    {"principal": d.principal, "scope": repr(d.scope),
                     "allowed": d.allowed}
                    for d in o.decisions
                ],
                "invariant_holds": o.invariant_holds,
                "violating_scopes": {
                    p: {c.name: sorted(repr(s) for s in ss)
                        for c, ss in per_ctx.items()}
                    for p, per_ctx in o.violation_scopes.items()
                },
            }
    return out


def randomised_json():
    out = {}
    for comp, mode in CONFIGS:
        rng = random.Random(SEED)
        cases_with_violation = 0
        total_incidences = 0
        evaluations = 0
        for _ in range(RANDOM_CASES):
            sys = gen_random_system(rng, comp, mode)
            v = count_violations(sys)
            total_incidences += v
            cases_with_violation += 1 if v else 0
            evaluations += (
                len(EVAL_TIMES) * len(sys.contexts) * (len(sys.principals) - 1)
            )
        out[f"{comp.value}/{mode.value}"] = {
            "cases_run": RANDOM_CASES,
            "cases_with_violation": cases_with_violation,
            "total_violating_incidences": total_incidences,
            "authority_evaluations": evaluations,
        }
    return out


def latency_json():
    """Benchmark system: root + 5 agents, 27-scope universe
    (3 actions x 3 resources x 3 contexts), full delegation mesh plus a
    chain.  Each check() recomputes the least fixed point from scratch.
    """
    contexts = [OFFICE, FIELD, PROD]
    universe = [
        S(a, r, c)
        for a in ("read", "write", "execute")
        for r in ("docA", "docB", "db1")
        for c in contexts
    ]
    sys = AuthoritySystem(composition=A, mode=DYN)
    sys.grant(ROOT, universe[:9])
    sys.grant(ROOT, universe[9:18])
    sys.grant(ROOT, universe[18:])
    agents = [f"A{i}" for i in range(1, 6)]
    for ag in agents:
        sys.delegate(ROOT, ag, universe, created_at=0, expiry=100)
    sys.delegate("A1", "A2", universe, created_at=1, expiry=100)
    sys.delegate("A2", "A3", universe, created_at=2, expiry=100)

    rng = random.Random(42)
    probes = [
        (rng.choice(agents + [ROOT]), rng.choice(universe))
        for _ in range(3000)
    ]
    samples_ns = []
    for principal, scope in probes:
        start = time.perf_counter_ns()
        sys.check(principal, scope.action, scope.resource, scope.context, t=50)
        samples_ns.append(time.perf_counter_ns() - start)
    samples_us = sorted(x / 1000.0 for x in samples_ns)
    return {
        "checks": len(samples_us),
        "mean_us": round(statistics.fmean(samples_us), 2),
        "median_us": round(statistics.median(samples_us), 2),
        "p95_us": round(samples_us[int(0.95 * len(samples_us))], 2),
        "max_us": round(samples_us[-1], 2),
        "note": "naive evaluator: full least-fixed-point recomputation per check, no caching",
    }


def false_denial_json(trials=200):
    rng = random.Random(777)
    universe = [
        S(a, r, c)
        for a in ("read", "write", "execute")
        for r in ("docA", "docB", "db1")
        for c in (OFFICE, FIELD)
    ]
    denials = checks = 0
    for _ in range(trials):
        pool = rng.sample(universe, rng.randint(1, 5))
        sys = AuthoritySystem(composition=A, mode=DYN)
        sys.grant(ROOT, pool)
        chain = [ROOT] + [f"A{i}" for i in range(1, rng.randint(1, 4) + 1)]
        held = {ROOT: set(pool)}
        for i in range(1, len(chain)):
            prev = sorted(held[chain[i - 1]], key=repr)
            sub = set(rng.sample(prev, rng.randint(1, len(prev))))
            sys.delegate(chain[i - 1], chain[i], sub, created_at=i)
            held[chain[i]] = sub
        for holder, scopes in held.items():
            if holder == ROOT:
                continue
            for s in scopes:
                checks += 1
                if not sys.check(holder, s.action, s.resource, s.context, t=10).allowed:
                    denials += 1
    return {"chains": trials, "legitimate_checks": checks, "false_denials": denials}


def main():
    results = {
        "trial": "QRVX-MAT-001 first executable trial",
        "date": "2026-12-05",
        "python": platform.python_version(),
        "seed": SEED,
        "scenario_matrix": scenario_matrix_json(),
        "randomised": randomised_json(),
        "check_latency": latency_json(),
        "false_denials": false_denial_json(),
    }
    RESULTS.parent.mkdir(parents=True, exist_ok=True)
    RESULTS.write_text(json.dumps(results, indent=2))
    print(json.dumps(results, indent=2))


if __name__ == "__main__":
    main()
