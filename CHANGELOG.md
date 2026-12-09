# Changelog — QRVX-MAT-001 Paper 1

## Deny-rule lifetime fix (2026-12-08)

Code-only fix, found in independent review, not mentioned in the paper
text: `DenyRule` had `valid_from` but no `expiry`/`revoked_at`, so a
deny rule, once in force, could never be lifted going forward — an
asymmetry with `Grant` and `DelegationEdge`, both of which already
support revocation. Real deny-list/block-list mechanisms are routinely
lifted, so this was a modelling gap, not an intentional restriction.

- `qrvx/model.py`: `DenyRule` gains `expiry: Optional[int] = None` and
  `revoked_at: Optional[int] = None`, plus a `valid_at(t)` method
  mirroring `Grant.valid_at`/`DelegationEdge.valid_at` (both built on
  the same `_valid()` half-open-interval helper). `DenyRule` is no
  longer `frozen=True` (needed for `revoked_at` mutation, matching
  `Grant`/`DelegationEdge`); it is never hashed or used as a set/dict
  key anywhere in the codebase, so this has no behavioural effect.
  `AuthoritySystem._denied` now calls `rule.valid_at(t)` instead of the
  bare `rule.valid_from <= t` check. `AuthoritySystem.revoke_deny(rule,
  at)` added, symmetric with `revoke_grant`/`revoke_edge`.
- Behaviour-preserving for every pre-existing rule: both new fields
  default to `None`, under which `valid_at` reduces to the old
  `valid_from <= t` check exactly. Verified: the committed
  `results/measurements.json` randomised table (0/47/21/64 violating
  systems), the Proposition 1′ corpus check (19,038 cells, 0
  mismatches), and `case-study/iam_evaluator.py`'s output are all
  byte-for-byte unchanged after the fix.
- Test suite: 85 → 89 tests, all passing. Four new tests in
  `tests/test_model.py` cover deny-rule expiry, `revoke_deny`, an
  explicit behaviour-preservation check for rules built with only the
  pre-existing fields, and an exhaustive check (3×3×3×13 = 351
  `(valid_from, expiry, revoked_at, t)` combinations) against the
  model's own Assumption A6 ("deny rules only remove scopes; they never
  add any"): the extension never makes `_denied` true where the
  pre-fix `valid_from <= t` check made it false, and is byte-identical
  to that check whenever both new fields are left at their default.
- Specification, not just test, for why this cannot break Theorem 1:
  `lean/Qrvx/Basic.lean`'s `System.denied : Prin -> Scope -> Prop` has
  no time parameter and no constraint on how it is derived, and the
  mechanised `containment` theorem is universally quantified over
  *every* such predicate, using only that it is applied subtractively
  (A6). `#print axioms Qrvx.containment` shows it depends on no axioms.
  `DenyRule.valid_at` is one concrete instance of exactly that
  predicate shape for a fixed t, so the existing, axiom-free theorem
  already covers this change — no Lean file needed to be touched.
  `qrvx/model.py`'s `DenyRule` docstring now cites this directly.
- `latex/paper.tex`: §7's test-count sentence updated to 89 and now
  describes the fix. Separately, found and fixed a pre-existing,
  unrelated build defect while verifying the edit: `\blacksquare` (used
  for every QED mark in §3/§6) is an undefined control sequence under
  a plain TeX Live install — the file's own comment claiming acmart
  provides it via "newtx math fonts" is incorrect for this toolchain.
  Added `\usepackage{amssymb}` and corrected the comment. Verified by
  an actual compile, not a brace-balance heuristic: installed `acmart`,
  `xstring`, `totpages`, `everyshi`, `hyperxmp`, `ncctools`, `cmap`,
  `comment`, `preprint` via `tlmgr`, then ran `pdflatex` twice from
  `latex/`. Result: 0 errors, a 14-page PDF, with the edited test-count
  sentence confirmed present in the rendered text (`pdftotext`). Build
  byproducts (`*.aux`, `*.log`, `*.out`) and the Lean `.lake/` cache are
  now covered by a new top-level `.gitignore`; `paper.pdf` itself is
  left untracked but present as compiled evidence.
- `results/measurements.json` was regenerated once during verification
  and found to differ only in incidental `dict`/`set` iteration order
  (Python 3.9.6 here vs. 3.12.3 originally) and the recorded `python`
  version string — never in content (same violating principals/scopes).
  Reverted to the original committed file; the randomised table was
  instead re-checked in isolation (calling `bench.measure.randomised_json()`
  without writing to disk) and matches the committed file exactly.
- Lean mechanisation: rebuilt clean (`lake build`, 18/18 jobs, no
  `sorry`); unaffected, since it does not model deny-rule revocation.

## Ken Huang edit round (2026-12-06)

Reviewer: Ken Huang — verdict "ready for arXiv after one round of edits".
Every entry maps to his comment. Fact-checks were run before any prose moved;
verdicts and sources are in `FACT-CHECKS.md` (detail files in `factchecks/`).

### A. New results

- **A1 — Proposition 1′ (Safe recombination), §4.** Exact iff criterion for safe
  flattening under variant-B composition + dynamic evaluation, stated modulo
  deny rules (a product element that is denied at p does not break
  containment); reduces to Ken's π_A(D_p) × π_R(D_p) × {c} ⊆ RootPool(t, c)
  when no deny rule matches. Decidable from policy documents. Verified against
  the existing 400-system corpus (seed 20261205): 19,038 (p, t, c) cells,
  0 mismatches; violating population exactly the paper's B/dynamic row
  (21 systems, 152 incidences). Checker: `qrvx/prop1prime.py`,
  `tests/test_prop1prime.py`, `results/prop1prime_check.json`. Mechanised in
  Lean as `prop1prime_characterisation` (`lean/Qrvx/Prop1prime.lean`) —
  depends on no axioms.
- **A2 — Proposition 3 (Bounded staleness), §5.** Definition INV_Δ; three-part
  statement distinguishing the two freeze conventions: (1) holder-derivation +
  per-edge lifetime cap Δ ⇒ INV_{kΔ} along paths of length ≤ k; (2)
  holder-derivation + cap + expiry attenuation ⇒ plain INV at every depth
  absent revocation, and INV_Δ at every depth with revocation; (3) Definition
  4's base freeze + cap ⇒ INV_Δ at every depth. **Divergence from Ken's
  letter, recorded:** his draft did not distinguish the freeze conventions,
  and the claim that revocation staleness is unbounded by Δ does not survive
  under expiry attenuation — attenuation caps a chain's total lifetime by its
  first edge's expiry, and a carried scope's revocation necessarily postdates
  that edge, so staleness stays within Δ; what revocation breaks is INV
  itself. The Macaroons paragraph after Proposition 2 was rewritten
  accordingly: for tokens carrying an expiry caveat/check, the expiry witness
  does not bite (attenuation); the live witness is revocation. Model variants
  and measurements: `qrvx/prop3.py`, `tests/test_prop3.py`,
  `results/prop3_measurements.json` (Δ = 4, t ∈ 0..24, 400 systems per
  configuration). Part (3) mechanised in Lean as `prop3_base_bound`
  (`lean/Qrvx/Prop3.lean`; axioms: propext, Quot.sound only). Parts (1)–(2)
  are prose proofs, labelled as such in §9; the corpus confirms the kΔ bound
  but does not exercise compounding (in this generator edges are created
  before grants expire, so base and iterated freezes coincide on all
  400 systems) — recorded in §7.6.
- **A3 — Agent-grounding paragraph, §1.** Sub-agent tool/resource allow-lists
  stored as separate fields = variant-B product; orchestrator passing its
  OAuth token to a sub-agent/tool server = snapshot evaluation; MCP
  authorisation specification prohibits token passthrough (verified against
  the specification text).

### B. Related-work edits (§8, §5)

- **Conflux.** Last three sentences of the paragraph replaced: freshness is
  Conflux's hypothesis (its A4, action binding and atomic recheck = our A2
  taken as a premise); Proposition 2 shows the premise cannot be dropped for
  delegation chains; no composition analysis (their kernel relation has no
  resource component); deferral of effective authority cited to §3.3 of [1]
  ("when delegation is enabled, P must be the effective relation
  ACS_effective(e), not the explicit ACS"), §3.4 supporting. Drafting caution
  from the fact-check: Conflux's own A2 is accurate provenance — the paper
  never attributes the A2 label to Conflux. (Fact-check (e): SUPPORTED.)
- **DelegateGuard.** Paragraph rewritten per fact-check (a) (PARTIALLY
  SUPPORTED as Ken relayed it): DelegateGuard's Proposition 1 is a *formal*
  separation result (no content- and quantity-blind monitor can stop leakage
  to an authorised, externally observable sink), with a *separate* empirical
  reproduction across four observable-sink workflows — the draft's
  "established empirically across four workflows" mis-stated it and was
  corrected. Placement on our axes is attributed to us: attenuable
  capabilities + cascading revocation checked at use time by the monitor =
  (whole-atom, dynamic) for composition/revocation. Two-way example added:
  safe-quadrant system leaking through an authorised sink (their Prop 1
  configuration) vs. use-time-checked monitor with a flattened capability
  store authorising a joined pair (containment failure).
- **OWASP.** "Industry consensus" framing replaced: ASI03's mitigations
  correspond to A2 + the §6 on-behalf check; ASI03 does not address
  composition; Ken's sentence adopted ("We read ASI03 as industry guidance
  that our model derives rather than assumes"); OWASP *Agentic AI — Threats
  and Mitigations*, T3 Privilege Compromise, cited as new reference [22].
- **AWS STS (new paragraph, §5).** Role chaining with session policies:
  intersection (target role's identity-based policy, session policies on the
  call, permissions boundary) evaluated per request = dynamic for policy
  content; issued session credentials remain valid until expiry after the
  caller loses assume-role permission = snapshot delegation link; the
  `AWSRevokeOlderSessions` deny on `aws:TokenIssueTime` ("Revoke IAM role
  temporary security credentials", IAM User Guide) = a deployed bound on the
  evaluation axis. Reference [14] extended. Fact-check (c): claims 1 and 3
  SUPPORTED; claim 2 PARTIALLY SUPPORTED (constituents documented verbatim;
  no single AWS sentence states the combined proposition; role-policy edits
  do propagate to live sessions — the paper's wording reflects this: the
  frozen element is the session's existence, not its policy content).
- **South et al. (new, §8; reference [20]).** "Authenticated Delegation and
  Authorized AI Agents", arXiv:2501.09674 (8 authors incl. Greenwood; the
  ICML 2025 PMLR version has 7 and a different title — the arXiv version is
  cited). Positioned as the identity/accountability layer: OAuth 2.0/OIDC
  extension, delegation token, accountability chains; no formal attenuation,
  chain-containment, or revocation semantics. (Fact-check (d): EXISTS AND
  VERIFIED.)
- **ZCAP-LD (§8 attenuating-tokens paragraph; reference [21]).** Signed
  capability chains, caveats only restrict, delegated capabilities must carry
  `expires` — expiry attenuation as a format requirement. Cited as a W3C
  Credentials Community Group **draft specification** (fact-check (d)
  corrected the status: it is not a Final Report or Recommendation).

### C. Smaller items

- **C1 — Abstract.** Ken's sentence appended verbatim: "Theorem 1, both
  tightness propositions and the provenance projection lemma are mechanised
  in Lean 4 with no added axioms." (Named version keeps its long abstract;
  the sentence was appended there too.)
- **C2 — §9 review status.** Replaced: machine-checked — Theorem 1,
  Propositions 1–2, Proposition 1′, Proposition 3 part (3), Theorem P
  projection lemma; prose-only — Proposition 3 parts (1)–(2), Theorem P
  part (2), the unforgeability direction under A8; not independently
  reviewed.
- **C3 — Proposition 1 minimality.** Qualifier added: the two granted scopes
  must "differ in at least two coordinates".
- **C4 — Context mismatch.** §4 now states the context-mismatch special case
  relaxes A5 as well as A3; Proposition 1 itself is one-context.
- **C5 — Consolidation claim.** §4 and §7.5 softened to Ken's "can perform"
  wording.
- **C6 — Table 2.** New row: "Deny added on intermediate after delegation" —
  deny · holds | ALLOW · holds (propagation failure) | deny · holds |
  ALLOW · holds (propagation failure). New scenario
  `deny_added_on_intermediate` in `qrvx/scenarios.py` with tests; §7.2 prose
  added ("Nine scenarios").
- **C7 — Theorem P part (2).** Sentence added after the statement: part (2)
  follows directly from Definition 5; the substantive content is part (1),
  the projection lemma.
- **C8 — §6.4(iv).** Exclusion list replaced by a cross-reference to §9,
  where the list now lives only.
- **C9 — Lean version.** Already verified before this round (toolchain
  `leanprover/lean4:v4.36.0` matches the paper). Closed, no action.

### Model and build changes

- `qrvx/model.py`: `DenyRule.valid_from`; `AuthoritySystem(iterated_freeze=…)`
  holder-derivation freeze; time-threaded deny handling (same threading in
  `qrvx/provenance.py`). Behaviour-preserving for all pre-existing tests.
- Test suite: 71 → 85 tests, all passing (46 base, 25 provenance, 14 new).
  Pre-existing results untouched: Theorem 1, Propositions 1–2, Theorem P,
  19,038 evaluations, Table 1 counts.
- `latex/build_tex.py`: Table 2 row added; `symbols()` gained Δ/π/τ/−
  mappings; bibliography width 19 → 22. Both PDFs rebuilt: named 12 pp,
  anonymised 12 pp, clean compiles, no undefined references.
- Anonymised version re-verified: 0 hits for the author's name, "Qorvex",
  or the repository account; artefacts URL remains the `%%ANON_URL%%` token.
