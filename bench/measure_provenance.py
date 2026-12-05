"""QRVX-MAT-001 provenance-extension measurements.

Runs, and writes to results/provenance_measurements.json:
  * the confused-deputy battery (single-hop and two-hop) under the
    provenance-free check and the provenance-bound check;
  * the chain-forgery battery (truncation, insertion, re-rooting,
    extension of a presented entry);
  * provenance outcomes on the two known-breaking constructions
    (recombination, stale/snapshot), at both the invariant level and
    the on-behalf enforcement level;
  * seeded randomised invariant testing with provenance enabled
    (400 systems per configuration, seed 20261205 -- the same seed and
    generator history as bench/measure.py), including a full-grid
    scope-projection equality check against the base model on every
    (principal, time, context) evaluation.

Run:  .venv/bin/python -m bench.measure_provenance
"""

from __future__ import annotations

import json
import platform
import random
import sys
from pathlib import Path

sys.path.insert(0, str(Path(__file__).resolve().parent.parent))

from qrvx.model import Composition, EvalMode  # noqa: E402
from qrvx.provenance import ProvEntry  # noqa: E402
from qrvx import prov_scenarios as ps  # noqa: E402
from qrvx.scenarios import (  # noqa: E402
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

SEED = 20261205
RANDOM_CASES = 400
RESULTS = Path(__file__).resolve().parent.parent / "results" / "provenance_measurements.json"
BASE_RESULTS = Path(__file__).resolve().parent.parent / "results" / "measurements.json"

A, B = Composition.WHOLE_ATOM, Composition.RECOMBINE
DYN, SNAP = EvalMode.DYNAMIC, EvalMode.SNAPSHOT
CONFIGS = [(A, DYN), (A, SNAP), (B, DYN), (B, SNAP)]


def _dec(d):
    return {"allowed": d.allowed, "reason": d.reason}


def deputy_json():
    out = {}
    for label, builder in (
        ("single_hop", ps.build_deputy_single_hop),
        ("two_hop", ps.build_deputy_two_hop),
    ):
        sys = builder(A, DYN)
        out[label] = {
            "provenance_free_check": {
                "deputy_own_atom": _dec(sys.check(DEPUTY, "execute", "payroll", PROD, t=5)),
                "low_direct": _dec(sys.check(LOW, "execute", "payroll", PROD, t=5)),
            },
            "provenance_bound_check": {
                f"deputy_for_{r.lower()}": _dec(
                    sys.check_on_behalf_of(
                        DEPUTY, "execute", "payroll", PROD, t=5, requester=r
                    )
                )
                for r in (LOW, ROOT, A1, DEPUTY)
            },
            "deputy_chains": sorted(
                " -> ".join(e.chain) for e in sys.effective_entries(DEPUTY, 5, PROD)
            ),
            "invariant_holds": sys.invariant_holds_prov(5),
        }
    return out


def forgery_json():
    sys = ps.build_deputy_two_hop(A, DYN)
    genuine = next(iter(sys.effective_entries(DEPUTY, 5, PROD)))
    attempts = {
        "genuine": genuine,
        "truncated (A1 removed)": ProvEntry(genuine.scope, (ROOT, DEPUTY)),
        "inserted (LOW in chain)": ProvEntry(genuine.scope, (ROOT, LOW, A1, DEPUTY)),
        "rerooted (LOW as grantor)": ProvEntry(genuine.scope, (LOW, DEPUTY)),
        "extended (phantom hop)": ProvEntry(genuine.scope, (ROOT, A1, DEPUTY, A2)),
    }
    return {
        name: {
            "verify_entry": sys.verify_entry(DEPUTY, entry, 5),
            "exercise_for_root": _dec(sys.exercise_entry(DEPUTY, entry, 5, requester=ROOT)),
        }
        for name, entry in attempts.items()
    }


def breaking_configs_json():
    # Recombination (B / dynamic)
    sysb = ps.build_recombination_prov(B, DYN)
    recomb = {
        "plain_check_write_docA_by_A2": _dec(sysb.check(A2, "write", "docA", OFFICE, t=5)),
        "invariant_holds": sysb.invariant_holds_prov(5),
        "on_behalf": {
            f"for_{r.lower()}": _dec(
                sysb.check_on_behalf_of(A2, "write", "docA", OFFICE, t=5, requester=r)
            )
            for r in (A2, A1, ROOT)
        },
        "genuine_atom_still_exercisable": _dec(
            sysb.check_on_behalf_of(A2, "write", "docB", OFFICE, t=5, requester=ROOT)
        ),
    }
    # Stale grant (A / snapshot), decisive time t=15
    syss = ps.build_stale_prov(A, SNAP)
    stale = {
        "plain_check_read_docA_by_A2_t15": _dec(syss.check(A2, "read", "docA", OFFICE, t=15)),
        "invariant_holds_t15": syss.invariant_holds_prov(15),
        "on_behalf": {
            f"for_{r.lower()}": _dec(
                syss.check_on_behalf_of(A2, "read", "docA", OFFICE, t=15, requester=r)
            )
            for r in (A2, ROOT)
        },
    }
    return {"recombination_B_dynamic": recomb, "stale_A_snapshot": stale}


def randomised_json():
    base = json.loads(BASE_RESULTS.read_text())["randomised"]
    out = {}
    for comp, mode in CONFIGS:
        rng_b, rng_p = random.Random(SEED), random.Random(SEED)
        cases_with = 0
        incidences = 0
        evaluations = 0
        projection_comparisons = 0
        projection_mismatches = 0
        for _ in range(RANDOM_CASES):
            sb = gen_random_system(rng_b, comp, mode)
            sp = ps.gen_random_system_prov(rng_p, comp, mode)
            v = ps.count_violations_prov(sp)
            incidences += v
            cases_with += 1 if v else 0
            evaluations += (
                len(EVAL_TIMES) * len(sp.contexts) * (len(sp.principals) - 1)
            )
            for t in EVAL_TIMES:
                for c in sb.contexts:
                    for p in sb.principals:
                        projection_comparisons += 1
                        if sb.effective_scopes(p, t, c) != sp.effective_scopes_prov(p, t, c):
                            projection_mismatches += 1
        key = f"{comp.value}/{mode.value}"
        out[key] = {
            "cases_run": RANDOM_CASES,
            "cases_with_violation": cases_with,
            "total_violating_incidences": incidences,
            "authority_evaluations": evaluations,
            "projection_comparisons_vs_base": projection_comparisons,
            "projection_mismatches_vs_base": projection_mismatches,
            "base_trial_cases_with_violation": base[key]["cases_with_violation"],
            "base_trial_total_violating_incidences": base[key]["total_violating_incidences"],
            "counts_match_base_trial": (
                cases_with == base[key]["cases_with_violation"]
                and incidences == base[key]["total_violating_incidences"]
            ),
        }
    return out


def main():
    results = {
        "trial": "QRVX-MAT-001 provenance extension",
        "date": "2026-12-05",
        "python": platform.python_version(),
        "seed": SEED,
        "confused_deputy": deputy_json(),
        "chain_forgery": forgery_json(),
        "breaking_configurations": breaking_configs_json(),
        "randomised": randomised_json(),
    }
    RESULTS.parent.mkdir(parents=True, exist_ok=True)
    RESULTS.write_text(json.dumps(results, indent=2))
    print(json.dumps(results, indent=2))


if __name__ == "__main__":
    main()
