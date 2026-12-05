/-
QRVX-MAT-001, Paper 1 (§5): Proposition 2 — snapshot evaluation breaks
containment, mechanised in core Lean 4.

Snapshot semantics (Definition 4): a delegation edge's contribution is
frozen at the edge's creation time — the scopes of its bound that the
delegator held *then* (under dynamic evaluation, the reference model's
`delegate()` freezes `S ∩ eff_dynamic(delegator, created_at)`). `Frozen`
states that an edge froze a scope; `CanHoldSnap` is effective authority
under snapshot evaluation: direct grants plus frozen contributions of
currently-valid edges, minus per-principal denies. Snapshot authority does
not depend on the delegator's *current* authority — which is exactly the
failure Proposition 2 exhibits.
-/

import Qrvx.Concrete

namespace Qrvx

variable {Prin Act Res Ctx Tag : Type}

/-- The scopes an edge froze at its creation time: in its bound, satisfying
    its condition, and held by the delegator at `e.createdAt` under dynamic
    evaluation. -/
def Frozen (sys : System Prin Act Res Ctx Tag) (e : Edge Prin Act Res Ctx Tag)
    (s : Scope Act Res Ctx) : Prop :=
  s ∈ e.scopes ∧ CondOk sys e s ∧
    CanHold sys e.createdAt s.context e.delegator s

/-- Effective authority under snapshot evaluation (inductive presentation). -/
inductive CanHoldSnap (sys : System Prin Act Res Ctx Tag) (t : Nat) :
    (c : Ctx) → Prin → Scope Act Res Ctx → Prop where
  | direct {c : Ctx} {p : Prin} {s : Scope Act Res Ctx} :
      DirectAt sys t c p s → ¬ sys.denied p s → CanHoldSnap sys t c p s
  | frozen {p : Prin} {s : Scope Act Res Ctx} (e : Edge Prin Act Res Ctx Tag) :
      e ∈ sys.edges → e.delegate = p →
        ValidAt e.createdAt e.expiry e.revokedAt t →
        Frozen sys e s → ¬ sys.denied p s → CanHoldSnap sys t s.context p s

/-- Proposition 2's system (§5): ROOT is granted {(read, docA)} from t = 0,
    expiring at t = 10. E1: ROOT → A1 is created at t = 1 and E2: A1 → A2 at
    t = 2; both edges live until t = 20. Evaluation at t = 15. -/
def grantS : Grant CPrin CAct CRes CCtx :=
  { principal := .root, scopes := [sReadDocA],
    validFrom := 0, expiry := some 10, revokedAt := none }

def edgeS1 : Edge CPrin CAct CRes CCtx CTag :=
  { delegator := .root, delegate := .a1, scopes := [sReadDocA],
    requiredTags := [], createdAt := 1, expiry := none, revokedAt := some 20 }

def edgeS2 : Edge CPrin CAct CRes CCtx CTag :=
  { delegator := .a1, delegate := .a2, scopes := [sReadDocA],
    requiredTags := [], createdAt := 2, expiry := none, revokedAt := some 20 }

def sysS : System CPrin CAct CRes CCtx CTag :=
  { root := .root, grants := [grantS], edges := [edgeS1, edgeS2],
    denied := fun _ _ => False, tagsOf := fun _ => [] }

/-- Under dynamic evaluation ROOT holds the scope at t = 1 (grant valid:
    1 < 10) — this is what E1 freezes. -/
theorem rootS_dyn_1 : CanHold sysS 1 .office .root sReadDocA :=
  CanHold.direct ⟨rfl, grantS, List.Mem.head _, rfl, List.Mem.head _,
    validAt_some_none (f := 0) (t := 1) (e := 10) (by decide) (by decide)⟩
    (fun hf => hf)

/-- ROOT also holds it at t = 2 — the dynamic fact E2's freeze rests on,
    one step removed. -/
theorem rootS_dyn_2 : CanHold sysS 2 .office .root sReadDocA :=
  CanHold.direct ⟨rfl, grantS, List.Mem.head _, rfl, List.Mem.head _,
    validAt_some_none (f := 0) (t := 2) (e := 10) (by decide) (by decide)⟩
    (fun hf => hf)

/-- Under dynamic evaluation A1 holds the scope at t = 2 via E1 — this is
    what E2 freezes. -/
theorem a1S_dyn_2 : CanHold sysS 2 .office .a1 sReadDocA :=
  CanHold.step (sys := sysS) (s := sReadDocA) (c := .office) (q := .root)
    (p := .a1) edgeS1 (List.Mem.head _) rfl rfl
    (validAt_none_some (f := 1) (t := 2) (r := 20) (by decide) (by decide))
    (by decide) (condOk_of_nil rfl _) rfl rootS_dyn_2 (fun hf => hf)

/-- E1 froze (read, docA) at its creation time t = 1. -/
theorem frozenS1 : Frozen sysS edgeS1 sReadDocA :=
  ⟨by decide, condOk_of_nil rfl _, rootS_dyn_1⟩

/-- E2 froze (read, docA) at its creation time t = 2. -/
theorem frozenS2 : Frozen sysS edgeS2 sReadDocA :=
  ⟨by decide, condOk_of_nil rfl _, a1S_dyn_2⟩

/-- **Proposition 2.** At t = 15 — five ticks after the root grant expired —
    A2 still holds (read, docA, office) under snapshot evaluation, via E2's
    frozen contribution (E2 is valid at 15: created at 2, revoked at 20). -/
theorem prop2_delegate_holds : CanHoldSnap sysS 15 .office .a2 sReadDocA :=
  CanHoldSnap.frozen edgeS2 (List.Mem.tail _ (List.Mem.head _)) rfl
    (validAt_none_some (f := 2) (t := 15) (r := 20) (by decide) (by decide))
    frozenS2 (fun hf => hf)

/-- **Proposition 2, the invariant failure.** RootPool at (15, office) is
    empty: the only grant expired at t = 10, so nothing is in it. -/
theorem prop2_rootpool_empty (s : CScope) : ¬ RootPool sysS 15 .office s := by
  intro h
  have ⟨_hc, g, hg, _hsc, hv⟩ := h
  have hg1 : g = grantS := by
    cases hg with
    | head => rfl
    | tail _ hm => cases hm
  subst hg1
  have h2 := hv.2.1 10 rfl
  omega

/-- For contrast, under *dynamic* evaluation nothing survives at t = 15:
    ROOT holds nothing (the grant expired, and no edge delegates to ROOT). -/
theorem rootS_no_dyn_15 (c : CCtx) (s : CScope) :
    ¬ CanHold sysS 15 c .root s := by
  intro h
  have hne : ∀ e ∈ sysS.edges, e.delegate ≠ .root := by
    intro e he
    cases he with
    | head => decide
    | tail _ hm =>
        cases hm with
        | head => decide
        | tail _ hm2 => cases hm2
  cases h with
  | direct hd =>
      have ⟨_hc, g, hg, _hp, _hsc, hv⟩ := hd
      have hg1 : g = grantS := by
        cases hg with
        | head => rfl
        | tail _ hm => cases hm
      subst hg1
      have h2 := hv.2.1 10 rfl
      omega
  | step e he _ hp _ _ _ _ _ _ => exact (hne e he hp).elim

/-- A1 holds nothing dynamically at t = 15 either: its only incoming edge
    comes from ROOT, who holds nothing then. -/
theorem a1S_no_dyn_15 (c : CCtx) (s : CScope) :
    ¬ CanHold sysS 15 c .a1 s := by
  intro h
  cases h with
  | direct hd =>
      have ⟨_hc, g, hg, hp, _hsc, _hv⟩ := hd
      have hg1 : g = grantS := by
        cases hg with
        | head => rfl
        | tail _ hm => cases hm
      subst hg1
      exact (by decide : grantS.principal ≠ .a1) hp
  | step e he hq hp _ _ _ _ hcan _ =>
      have he1 : e = edgeS1 := by
        cases he with
        | head => rfl
        | tail _ hm =>
            cases hm with
            | head => exact absurd hp (by decide)
            | tail _ hm2 => cases hm2
      subst he1
      subst hq
      exact rootS_no_dyn_15 _ _ hcan

/-- And A2 holds nothing dynamically at t = 15 — the snapshot grant above
    is purely an artefact of frozen evaluation. -/
theorem prop2_dynamic_denies (c : CCtx) (s : CScope) :
    ¬ CanHold sysS 15 c .a2 s := by
  intro h
  cases h with
  | direct hd =>
      have ⟨_hc, g, hg, hp, _hsc, _hv⟩ := hd
      have hg1 : g = grantS := by
        cases hg with
        | head => rfl
        | tail _ hm => cases hm
      subst hg1
      exact (by decide : grantS.principal ≠ .a2) hp
  | step e he hq hp _ _ _ _ hcan _ =>
      have he2 : e = edgeS2 := by
        cases he with
        | head => exact absurd hp (by decide)
        | tail _ hm =>
            cases hm with
            | head => rfl
            | tail _ hm2 => cases hm2
      subst he2
      subst hq
      exact a1S_no_dyn_15 _ _ hcan

end Qrvx
