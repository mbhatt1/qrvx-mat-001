/-
QRVX-MAT-001, Paper 1 (§§2–3): the base authority model and Theorem 1
(containment), mechanised in core Lean 4 (no Mathlib). "Sets" of scopes are
predicates `Scope → Prop`, matching the paper's set talk pointwise.

Faithfulness notes:
* The paper's staged approximants (§3) define Auth as a least fixed point;
  `Eff` below is those approximants verbatim, `Auth` their union, and
  `canHold_iff_eff` proves the inductive presentation `CanHold` equal to it.
* Deny semantics is the single v0.2 statement (Definition 4 / FIX-LOG §2):
  deny subtraction per principal at every stage — both `CanHold` constructors
  conclude only for scopes not denied at the holder, and `step` draws on the
  delegator's post-deny authority because `CanHold q s` already entails it.
* Times are `Nat` ticks and validity intervals are half-open, as in the
  reference implementation (`qrvx/model.py`, `_valid`).
-/

namespace Qrvx

/-- A permission *scope*: the principal-free projection (action, resource,
    context) of a permission atom (Paper 1, Definition 1). Containment is
    stated on scopes, exactly as in the paper. -/
structure Scope (Act Res Ctx : Type) where
  action : Act
  resource : Res
  context : Ctx
deriving DecidableEq, Repr

/-- Half-open validity `[validFrom, expiry)`, cut short at `revokedAt`
    (Definition 2; the reference model's `_valid`). -/
def ValidAt (validFrom : Nat) (expiry revokedAt : Option Nat) (t : Nat) : Prop :=
  validFrom ≤ t ∧ (∀ e, expiry = some e → t < e) ∧ (∀ r, revokedAt = some r → t < r)

/-- A direct policy grant of a list of scopes to one principal (Definition 2). -/
structure Grant (Prin Act Res Ctx : Type) where
  principal : Prin
  scopes : List (Scope Act Res Ctx)
  validFrom : Nat
  expiry : Option Nat
  revokedAt : Option Nat

/-- A delegation edge: (delegator, delegate, scope bound S, required context
    tags, validity) (Definition 2). -/
structure Edge (Prin Act Res Ctx Tag : Type) where
  delegator : Prin
  delegate : Prin
  scopes : List (Scope Act Res Ctx)
  requiredTags : List Tag
  createdAt : Nat
  expiry : Option Nat
  revokedAt : Option Nat

/-- A whole authority system. Deny rules are abstracted to the predicate
    `denied p s` ("some deny rule matches scope `s` for principal `p`"); the
    proofs use only that denies are subtractive (A6). `tagsOf` gives a
    context's attribute tags, for edge conditions. -/
structure System (Prin Act Res Ctx Tag : Type) where
  root : Prin
  grants : List (Grant Prin Act Res Ctx)
  edges : List (Edge Prin Act Res Ctx Tag)
  denied : Prin → Scope Act Res Ctx → Prop
  tagsOf : Ctx → List Tag

variable {Prin Act Res Ctx Tag : Type}

/-- Edge condition (Def 4): every required tag is carried by the scope's
    context. Conditions can only remove contributions (A5). -/
def CondOk (sys : System Prin Act Res Ctx Tag) (e : Edge Prin Act Res Ctx Tag)
    (s : Scope Act Res Ctx) : Prop :=
  ∀ tag ∈ e.requiredTags, tag ∈ sys.tagsOf s.context

/-- `Direct(p)` at fixed (t, c) (§3): scopes of p's direct grants valid at t
    whose context is c. -/
def DirectAt (sys : System Prin Act Res Ctx Tag) (t : Nat) (c : Ctx) (p : Prin)
    (s : Scope Act Res Ctx) : Prop :=
  s.context = c ∧ ∃ g ∈ sys.grants, g.principal = p ∧ s ∈ g.scopes ∧
    ValidAt g.validFrom g.expiry g.revokedAt t

/-- RootPool(t, c) (Definition 3): scopes of all direct grants valid at (t, c).
    Under A1 (all direct grants are issued to the root) this is the root's
    directly granted authority. -/
def RootPool (sys : System Prin Act Res Ctx Tag) (t : Nat) (c : Ctx)
    (s : Scope Act Res Ctx) : Prop :=
  s.context = c ∧ ∃ g ∈ sys.grants, s ∈ g.scopes ∧
    ValidAt g.validFrom g.expiry g.revokedAt t

/-- Effective authority under whole-atom inheritance (variant A) and dynamic
    evaluation, as an inductive closure: `CanHold sys t c p s` iff `s` is in
    `Auth(p, t, c)`. The `step` constructor is the paper's Contrib: an edge
    contribution is attenuated by the delegator's current authority (A2, A3)
    — `CanHold q s` is the delegator's *post-deny* authority, since both
    constructors conclude only for scopes not denied at their holder (A6). -/
inductive CanHold (sys : System Prin Act Res Ctx Tag) (t : Nat) (c : Ctx) :
    Prin → Scope Act Res Ctx → Prop where
  | direct {p : Prin} {s : Scope Act Res Ctx} :
      DirectAt sys t c p s → ¬ sys.denied p s → CanHold sys t c p s
  | step {q p : Prin} {s : Scope Act Res Ctx} (e : Edge Prin Act Res Ctx Tag) :
      e ∈ sys.edges → e.delegator = q → e.delegate = p →
      ValidAt e.createdAt e.expiry e.revokedAt t →
      s ∈ e.scopes → CondOk sys e s → s.context = c →
      CanHold sys t c q s → ¬ sys.denied p s → CanHold sys t c p s

/-- **Theorem 1 (Containment).** Under A1–A7, with variant-A composition and
    dynamic evaluation, INV holds: for all p, t, c, every scope of
    `Auth(p, t, c)` is in `RootPool(t, c)`.

    Proof (the paper's induction on delegation-path length, via the
    derivation): a directly granted scope is in RootPool by Definition 3;
    a delegated scope was, by the induction hypothesis, already held by the
    delegator, hence already in RootPool. Deny subtraction only shrinks.
    A4 (complete mediation) and A7 (one clock) are bridge assumptions about
    deployment and are not mathematical hypotheses of this statement. -/
theorem containment {sys : System Prin Act Res Ctx Tag} {t : Nat} {c : Ctx}
    {p : Prin} {s : Scope Act Res Ctx} (h : CanHold sys t c p s) :
    RootPool sys t c s := by
  induction h with
  | direct hs _ =>
      have ⟨hc, g, hg, _hp, hsc, hv⟩ := hs
      exact ⟨hc, g, hg, hsc, hv⟩
  | step _ _ _ _ _ _ _ _ _ _ ih => exact ih

/-- One edge's contribution against a candidate authority assignment `X`
    (the paper's `Contrib(e, X)`, §3). -/
def Contrib (sys : System Prin Act Res Ctx Tag) (t : Nat) (c : Ctx)
    (X : Prin → Scope Act Res Ctx → Prop) (p : Prin) (s : Scope Act Res Ctx) :
    Prop :=
  ∃ e ∈ sys.edges, ∃ q, e.delegator = q ∧ e.delegate = p ∧
    ValidAt e.createdAt e.expiry e.revokedAt t ∧
    s ∈ e.scopes ∧ CondOk sys e s ∧ s.context = c ∧ X q s

/-- The staged approximants of §3, verbatim:
    Eff⁰(p) = Direct(p) ∖ Denied(p), and
    Effⁿ⁺¹(p) = [Direct(p) ∪ ⋃ₑ Contrib(e, Effⁿ)] ∖ Denied(p),
    with deny subtraction inside the staging (v0.2 semantics). -/
def Eff (sys : System Prin Act Res Ctx Tag) (t : Nat) (c : Ctx) :
    Nat → Prin → Scope Act Res Ctx → Prop
  | 0 => fun p s => DirectAt sys t c p s ∧ ¬ sys.denied p s
  | (n + 1) => fun p s => ¬ sys.denied p s ∧
      (DirectAt sys t c p s ∨ Contrib sys t c (Eff sys t c n) p s)

/-- Effective authority as the union of the approximants (least fixed point),
    as in Definition 4. -/
def Auth (sys : System Prin Act Res Ctx Tag) (t : Nat) (c : Ctx) (p : Prin)
    (s : Scope Act Res Ctx) : Prop :=
  ∃ n, Eff sys t c n p s

/-- The approximants are monotone in the stage (needed to align stages when
    combining derivations). -/
theorem eff_mono {sys : System Prin Act Res Ctx Tag} {t : Nat} {c : Ctx} :
    ∀ (n : Nat) {p : Prin} {s : Scope Act Res Ctx},
      Eff sys t c n p s → Eff sys t c (n + 1) p s := by
  intro n
  induction n with
  | zero =>
      intro p s h
      exact ⟨h.2, Or.inl h.1⟩
  | succ n ih =>
      intro p s h
      refine ⟨h.1, ?_⟩
      cases h.2 with
      | inl hd => exact Or.inl hd
      | inr hcon =>
          have ⟨e, he, q, hq, hp, hv, hsc, hcond, hctx, hx⟩ := hcon
          exact Or.inr ⟨e, he, q, hq, hp, hv, hsc, hcond, hctx, ih hx⟩

/-- Every derivation is realised at some stage of the approximants. -/
theorem eff_of_canHold {sys : System Prin Act Res Ctx Tag} {t : Nat} {c : Ctx}
    {p : Prin} {s : Scope Act Res Ctx} (h : CanHold sys t c p s) :
    ∃ n, Eff sys t c n p s := by
  induction h with
  | direct hs hd => exact ⟨0, And.intro hs hd⟩
  | step e he hq hp hv hsc hcond hctx _hcan hd ih =>
      have ⟨n, hn⟩ := ih
      exact ⟨n + 1, And.intro hd
        (Or.inr ⟨e, he, _, hq, hp, hv, hsc, hcond, hctx, hn⟩)⟩

/-- Every stage of the approximants is derivable. -/
theorem canHold_of_eff {sys : System Prin Act Res Ctx Tag} {t : Nat} {c : Ctx} :
    ∀ (n : Nat) {p : Prin} {s : Scope Act Res Ctx},
      Eff sys t c n p s → CanHold sys t c p s := by
  intro n
  induction n with
  | zero =>
      intro p s hn
      exact CanHold.direct hn.1 hn.2
  | succ n ih =>
      intro p s hn
      cases hn.2 with
      | inl hd => exact CanHold.direct hd hn.1
      | inr hcon =>
          have ⟨e, he, q, hq, hp, hv, hsc, hcond, hctx, hx⟩ := hcon
          exact CanHold.step e he hq hp hv hsc hcond hctx (ih hx) hn.1

/-- The inductive presentation and the staged fixed point coincide. -/
theorem canHold_iff_eff {sys : System Prin Act Res Ctx Tag} {t : Nat} {c : Ctx}
    {p : Prin} {s : Scope Act Res Ctx} :
    CanHold sys t c p s ↔ ∃ n, Eff sys t c n p s :=
  ⟨eff_of_canHold, fun ⟨n, hn⟩ => canHold_of_eff n hn⟩

/-- **Theorem 1, as stated in the paper** (Definition 4's `Auth`): INV holds
    for the least-fixed-point effective authority. -/
theorem containment_auth {sys : System Prin Act Res Ctx Tag} {t : Nat} {c : Ctx}
    {p : Prin} {s : Scope Act Res Ctx} (h : Auth sys t c p s) :
    RootPool sys t c s :=
  containment (canHold_iff_eff.mpr h)

end Qrvx
