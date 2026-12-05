/-
QRVX-MAT-001, Paper 1 (§4): Proposition 1 — recombination breaks containment
(v0.2 semantics), mechanised in core Lean 4.

Variant B (Definition 4, v0.2): the scopes a principal acquired *through
delegation edges* are closed under component-wise recombination; direct
grants are taken exactly as issued and are never recombined at the
principal they were granted to. `CanHoldB` is the inductive presentation of
the variant-B fixed point under dynamic evaluation: `direct` covers direct
grants; `recombine` is membership in the closure of the edge-derived
scopes — `s` is held if scopes d1 d2 d3 derived over (possibly distinct)
edges supply its action, resource and context respectively. Whole derived
scopes are the special case d1 = d2 = d3 = s (closure contains its set).
As in the reference model, the fixed point is computed over all contexts
and filtered at query time: the premises therefore use authority at each
derived scope's own context.
-/

import Qrvx.Concrete

namespace Qrvx

variable {Prin Act Res Ctx Tag : Type}

/-- Variant-B effective authority (dynamic evaluation), inductive
    presentation. `CanHoldB sys t c p s`: scope `s` is in `Auth(p, t, c)`
    under variant-B composition. -/
inductive CanHoldB (sys : System Prin Act Res Ctx Tag) (t : Nat) :
    (c : Ctx) → Prin → Scope Act Res Ctx → Prop where
  | direct {c : Ctx} {p : Prin} {s : Scope Act Res Ctx} :
      DirectAt sys t c p s → ¬ sys.denied p s → CanHoldB sys t c p s
  | recombine {p : Prin} {s : Scope Act Res Ctx}
      {q1 q2 q3 : Prin} {d1 d2 d3 : Scope Act Res Ctx}
      (e1 e2 e3 : Edge Prin Act Res Ctx Tag) :
      e1 ∈ sys.edges → e1.delegator = q1 → e1.delegate = p →
        ValidAt e1.createdAt e1.expiry e1.revokedAt t →
        d1 ∈ e1.scopes → CondOk sys e1 d1 → CanHoldB sys t d1.context q1 d1 →
      e2 ∈ sys.edges → e2.delegator = q2 → e2.delegate = p →
        ValidAt e2.createdAt e2.expiry e2.revokedAt t →
        d2 ∈ e2.scopes → CondOk sys e2 d2 → CanHoldB sys t d2.context q2 d2 →
      e3 ∈ sys.edges → e3.delegator = q3 → e3.delegate = p →
        ValidAt e3.createdAt e3.expiry e3.revokedAt t →
        d3 ∈ e3.scopes → CondOk sys e3 d3 → CanHoldB sys t d3.context q3 d3 →
      d1.action = s.action → d2.resource = s.resource → d3.context = s.context →
      ¬ sys.denied p s → CanHoldB sys t s.context p s

/-- A whole edge-derived scope is held (the closure contains its set). -/
theorem canHoldB_of_derived {sys : System Prin Act Res Ctx Tag} {t : Nat}
    {q p : Prin} {s : Scope Act Res Ctx} (e : Edge Prin Act Res Ctx Tag)
    (he : e ∈ sys.edges) (hq : e.delegator = q) (hp : e.delegate = p)
    (hv : ValidAt e.createdAt e.expiry e.revokedAt t)
    (hsc : s ∈ e.scopes) (hcond : CondOk sys e s)
    (hcan : CanHoldB sys t s.context q s) (hd : ¬ sys.denied p s) :
    CanHoldB sys t s.context p s :=
  CanHoldB.recombine e e e
    he hq hp hv hsc hcond hcan
    he hq hp hv hsc hcond hcan
    he hq hp hv hsc hcond hcan
    rfl rfl rfl hd

/-- Proposition 1's system (§4): ROOT is granted {(read, docA), (write, docB)}
    in context `office`; E1: ROOT → A1 and E2: A1 → A2 carry the same scope
    bound; evaluation at t = 5, dynamic. No deny rules. -/
def grantB : Grant CPrin CAct CRes CCtx :=
  { principal := .root, scopes := [sReadDocA, sWriteDocB],
    validFrom := 0, expiry := none, revokedAt := none }

def edgeB1 : Edge CPrin CAct CRes CCtx CTag :=
  { delegator := .root, delegate := .a1, scopes := [sReadDocA, sWriteDocB],
    requiredTags := [], createdAt := 0, expiry := none, revokedAt := none }

def edgeB2 : Edge CPrin CAct CRes CCtx CTag :=
  { delegator := .a1, delegate := .a2, scopes := [sReadDocA, sWriteDocB],
    requiredTags := [], createdAt := 1, expiry := none, revokedAt := none }

def sysB : System CPrin CAct CRes CCtx CTag :=
  { root := .root, grants := [grantB], edges := [edgeB1, edgeB2],
    denied := fun _ _ => False, tagsOf := fun _ => [] }

theorem rootB_read : CanHoldB sysB 5 .office .root sReadDocA :=
  CanHoldB.direct ⟨rfl, grantB, List.Mem.head _, rfl, List.Mem.head _,
    validAt_none_none (f := grantB.validFrom) (by decide)⟩ (fun hf => hf)

theorem rootB_write : CanHoldB sysB 5 .office .root sWriteDocB :=
  CanHoldB.direct ⟨rfl, grantB, List.Mem.head _, rfl,
    List.Mem.tail _ (List.Mem.head _),
    validAt_none_none (f := grantB.validFrom) (by decide)⟩ (fun hf => hf)

theorem a1B_read : CanHoldB sysB 5 .office .a1 sReadDocA :=
  canHoldB_of_derived edgeB1 (List.Mem.head _) rfl rfl
    (validAt_none_none (f := edgeB1.createdAt) (by decide)) (by decide)
    (condOk_of_nil rfl _) rootB_read (fun hf => hf)

theorem a1B_write : CanHoldB sysB 5 .office .a1 sWriteDocB :=
  canHoldB_of_derived edgeB1 (List.Mem.head _) rfl rfl
    (validAt_none_none (f := edgeB1.createdAt) (by decide)) (by decide)
    (condOk_of_nil rfl _) rootB_write (fun hf => hf)

/-- **Proposition 1, at the first delegate.** Under variant B, A1 holds
    (write, docA, office) at t = 5: the action comes from the derived scope
    (write, docB), the resource from the derived scope (read, docA). -/
theorem prop1_a1_holds : CanHoldB sysB 5 .office .a1 sWriteDocA :=
  CanHoldB.recombine (p := .a1) (s := sWriteDocA)
    (d1 := sWriteDocB) (d2 := sReadDocA) (d3 := sReadDocA)
    edgeB1 edgeB1 edgeB1
    (List.Mem.head _) rfl rfl (validAt_none_none (f := edgeB1.createdAt) (by decide)) (by decide)
      (condOk_of_nil rfl _) rootB_write
    (List.Mem.head _) rfl rfl (validAt_none_none (f := edgeB1.createdAt) (by decide)) (by decide)
      (condOk_of_nil rfl _) rootB_read
    (List.Mem.head _) rfl rfl (validAt_none_none (f := edgeB1.createdAt) (by decide)) (by decide)
      (condOk_of_nil rfl _) rootB_read
    rfl rfl rfl (fun hf => hf)

/-- **Proposition 1, at the second delegate.** A2 recombines its own
    edge-derived scopes over E2 and likewise holds (write, docA, office). -/
theorem prop1_a2_holds : CanHoldB sysB 5 .office .a2 sWriteDocA :=
  CanHoldB.recombine (p := .a2) (s := sWriteDocA)
    (d1 := sWriteDocB) (d2 := sReadDocA) (d3 := sReadDocA)
    edgeB2 edgeB2 edgeB2
    (List.Mem.tail _ (List.Mem.head _)) rfl rfl
      (validAt_none_none (f := edgeB2.createdAt) (by decide)) (by decide) (condOk_of_nil rfl _) a1B_write
    (List.Mem.tail _ (List.Mem.head _)) rfl rfl
      (validAt_none_none (f := edgeB2.createdAt) (by decide)) (by decide) (condOk_of_nil rfl _) a1B_read
    (List.Mem.tail _ (List.Mem.head _)) rfl rfl
      (validAt_none_none (f := edgeB2.createdAt) (by decide)) (by decide) (condOk_of_nil rfl _) a1B_read
    rfl rfl rfl (fun hf => hf)

/-- **Proposition 1, the invariant failure.** (write, docA, office) is not in
    RootPool at (5, office): write-on-docA was never granted to anyone. -/
theorem prop1_not_in_rootpool : ¬ RootPool sysB 5 .office sWriteDocA := by
  intro h
  have ⟨_hc, g, hg, hsc, _hv⟩ := h
  have hg1 : g = grantB := by
    cases hg with
    | head => rfl
    | tail _ hm => cases hm
  subst hg1
  have h2 := mem_two hsc
  cases h2 with
  | inl hEq => exact (by decide : sWriteDocA ≠ sReadDocA) hEq
  | inr hEq => exact (by decide : sWriteDocA ≠ sWriteDocB) hEq

/-- The v0.2 remark (§4): the failure *requires* delegation. The root's own
    variant-B authority is exactly its direct grants — direct grants are
    never recombined at their recipient, so with no edges into ROOT nothing
    is manufactured there. -/
theorem rootB_exact {p : CPrin} {c : CCtx} {s : CScope}
    (h : CanHoldB sysB 5 c p s) (hp : p = .root) :
    s = sReadDocA ∨ s = sWriteDocB := by
  have hne : ∀ e ∈ sysB.edges, e.delegate ≠ .root := by
    intro e he
    cases he with
    | head => decide
    | tail _ hm =>
        cases hm with
        | head => decide
        | tail _ hm2 => cases hm2
  cases h with
  | direct hs _ =>
      have ⟨_hc, g, hg, _hp, hsc, _hv⟩ := hs
      have hg1 : g = grantB := by
        cases hg with
        | head => rfl
        | tail _ hm => cases hm
      subst hg1
      exact mem_two hsc
  | recombine e1 e2 e3 he1 _ hp1 _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ =>
      exact (hne e1 he1 (hp1.trans hp)).elim

end Qrvx
