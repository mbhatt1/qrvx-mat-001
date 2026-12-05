# Case study: IAM statement merging at the delegation hop (Paper 1, §7.5)

**Claim demonstrated.** Variant-B recombination is not a strawman
semantics, and — as the paper's §4 states — it is a failure that
*requires delegation*. AWS IAM's evaluation rules are: *within* one
statement, every listed action applies to every listed resource (the
cross product); *across* statements, permissions union. ROOT issues
the two grants of Proposition 1 as two statements and delegates both
to a delegate A1. If A1's role carries the inherited grants over as
two statements, A1 holds exactly the granted pairs. The escalation
appears only when A1's role is *generated* by a flattener/consolidator
that merges the inherited statements into a single statement at the
delegation hop: the within-statement cross product then permits
(write, docA), granted to no one. No policy document is malformed;
the manufacturing step is the flattening of delegated grants.

**Mapping to the paper's model.** read ↔ `s3:GetObject`,
write ↔ `s3:PutObject`; docA / docB are two objects in one bucket
(`arn:aws:s3:::qorvex-docs/docA`, `.../docB`). The two grants of
Proposition 1 — {(read, docA), (write, docB)} — are issued by ROOT in
`policy_separate.json`, delegated to A1 in
`policy_delegate_separate.json` (statement boundaries preserved), and
flattened at the hop in `policy_delegate_merged.json`.

**Artefacts.**

| File | Content |
|---|---|
| `policy_separate.json` | ROOT's issued policy: the two grants as two statements |
| `policy_delegate_separate.json` | A1's role when delegation preserves the two inherited statements |
| `policy_delegate_merged.json` | A1's role when a flattener merges the inherited statements into one |
| `iam_evaluator.py` | Minimal evaluator implementing the two AWS rules above (exact/`*` matching; explicit Deny overrides Allow) |
| `results.txt` | Executed output of `iam_evaluator.py` |

**Result** (from `results.txt`, executed 2026-12-05): ROOT's policy
and the boundary-preserving delegate role each allow exactly the two
granted pairs and deny both never-granted pairs. The flattened
delegate role allows all four pairs — (write, docA), the Proposition 1
witness, included. Delegation occurs in both delegate variants; what
differs is whether the delegate's role is produced by flattening the
inherited grants. (This study replaces the v0.2 version, in which the
merge was applied to the root's own policy with no delegation — the
root-level construction the corrected model rules out; see
`FIX-LOG-2.md`.)

Run: `../.venv/bin/python iam_evaluator.py` (rewrites `results.txt`).
