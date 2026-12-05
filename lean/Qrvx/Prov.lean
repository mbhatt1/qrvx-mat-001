/-
QRVX-MAT-001, Paper 1 (§6): Theorem P's projection lemma, mechanised in
core Lean 4 (stretch item).

`CanHoldP` is the provenance-carrying effective authority of §6 under
variant A + dynamic evaluation: exactly `CanHold`, except every holding
carries the delegation chain (grantor, …, holder) that produced it. Chains
are constructed only by the two rules — a direct grant carries the
singleton chain of its recipient, and a delegation step appends the
delegate to the delegator's chain — which is the evaluator discipline the
paper's Theorem P assumes (with provenance integrity, A8, as the standing
assumption about *presented* chains; verification of presented chains is
a separate mechanism and is not what this lemma is about).

The projection lemma: forgetting the chain is exact — the scope
projection of provenance-carrying authority equals base effective
authority. Both directions are proved by induction on the derivations.
-/

import Qrvx.Basic

namespace Qrvx

variable {Prin Act Res Ctx Tag : Type}

/-- Provenance-carrying effective authority (variant A, dynamic
    evaluation). `CanHoldP sys t c p s chain`: principal `p` holds scope
    `s` at (t, c), with delegation chain `chain`. -/
inductive CanHoldP (sys : System Prin Act Res Ctx Tag) (t : Nat) :
    (c : Ctx) → Prin → Scope Act Res Ctx → List Prin → Prop where
  | direct {c : Ctx} {p : Prin} {s : Scope Act Res Ctx} :
      DirectAt sys t c p s → ¬ sys.denied p s → CanHoldP sys t c p s [p]
  | step {c : Ctx} {q p : Prin} {s : Scope Act Res Ctx} {chain : List Prin}
      (e : Edge Prin Act Res Ctx Tag) :
      e ∈ sys.edges → e.delegator = q → e.delegate = p →
        ValidAt e.createdAt e.expiry e.revokedAt t →
        s ∈ e.scopes → CondOk sys e s → s.context = c →
        CanHoldP sys t c q s chain → ¬ sys.denied p s →
        CanHoldP sys t c p s (chain ++ [p])

/-- **Projection lemma, soundness direction.** Forgetting the chain of a
    provenance-carrying holding yields a base holding: the scope
    projection of provenance authority is contained in base effective
    authority. -/
theorem proj_sound {sys : System Prin Act Res Ctx Tag} {t : Nat}
    {c : Ctx} {p : Prin} {s : Scope Act Res Ctx} {chain : List Prin}
    (h : CanHoldP sys t c p s chain) : CanHold sys t c p s := by
  induction h with
  | direct hd hnd => exact CanHold.direct hd hnd
  | step e he hq hp hv hsc hcond hctx hP hnd ih =>
      exact CanHold.step e he hq hp hv hsc hcond hctx ih hnd

/-- **Projection lemma, completeness direction.** Every base holding is
    the projection of a provenance-carrying holding: the evaluator can
    always construct the chain. -/
theorem proj_complete {sys : System Prin Act Res Ctx Tag} {t : Nat}
    {c : Ctx} {p : Prin} {s : Scope Act Res Ctx}
    (h : CanHold sys t c p s) : ∃ chain, CanHoldP sys t c p s chain := by
  induction h with
  | direct hd hnd => exact ⟨[_], CanHoldP.direct hd hnd⟩
  | step e he hq hp hv hsc hcond hctx hCan hnd ih =>
      obtain ⟨chain, hP⟩ := ih
      exact ⟨chain ++ [_], CanHoldP.step e he hq hp hv hsc hcond hctx hP hnd⟩

/-- **Theorem P's projection lemma.** The scope projection of
    provenance-carrying authority is exactly base effective authority:
    adding provenance to the model neither creates nor destroys scope
    authority. -/
theorem projection {sys : System Prin Act Res Ctx Tag} {t : Nat}
    {c : Ctx} {p : Prin} {s : Scope Act Res Ctx} :
    (∃ chain, CanHoldP sys t c p s chain) ↔ CanHold sys t c p s :=
  ⟨fun ⟨_, h⟩ => proj_sound h, proj_complete⟩

/-- Every constructed chain ends at its holder: chains are
    holder-terminated by construction. -/
theorem canHoldP_ends_at_holder {sys : System Prin Act Res Ctx Tag}
    {t : Nat} {c : Ctx} {p : Prin} {s : Scope Act Res Ctx}
    {chain : List Prin} (h : CanHoldP sys t c p s chain) :
    ∃ pre, chain = pre ++ [p] := by
  induction h with
  | direct => exact ⟨[], rfl⟩
  | step => exact ⟨_, rfl⟩

end Qrvx
