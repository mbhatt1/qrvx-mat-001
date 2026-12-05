/-
Shared finite types for the concrete counterexample systems of Paper 1
(§4 Proposition 1 and §5 Proposition 2): three principals, two actions,
two resources, one context (`office`), as in the paper's constructions.
-/

import Qrvx.Basic

namespace Qrvx

inductive CPrin | root | a1 | a2 deriving DecidableEq, Repr
inductive CAct | read | write deriving DecidableEq, Repr
inductive CRes | docA | docB deriving DecidableEq, Repr
inductive CCtx | office deriving DecidableEq, Repr
inductive CTag | tag deriving DecidableEq, Repr

/-- Concrete scope type for the counterexample systems. -/
abbrev CScope := Scope CAct CRes CCtx

/-- (read, docA, office) — granted in both constructions. -/
def sReadDocA : CScope := ⟨.read, .docA, .office⟩

/-- (write, docB, office) — granted in Proposition 1's construction. -/
def sWriteDocB : CScope := ⟨.write, .docB, .office⟩

/-- (write, docA, office) — never granted to anyone; manufactured by
    recombination in Proposition 1. -/
def sWriteDocA : CScope := ⟨.write, .docA, .office⟩

/-- (read, docB, office) — the fourth recombined scope. -/
def sReadDocB : CScope := ⟨.read, .docB, .office⟩

/-- Validity with no expiry and no revocation. -/
theorem validAt_none_none {f t : Nat} (h : f ≤ t) : ValidAt f none none t := by
  refine ⟨h, ?_, ?_⟩
  · intro e he
    cases he
  · intro r hr
    cases hr

/-- Validity with an expiry and no revocation. -/
theorem validAt_some_none {f t e : Nat} (h0 : f ≤ t) (h1 : t < e) :
    ValidAt f (some e) none t := by
  refine ⟨h0, ?_, ?_⟩
  · intro x hx
    have hxx : e = x := Option.some.inj hx
    omega
  · intro r hr
    cases hr

/-- Membership in a two-element scope list, as a disjunction of equalities. -/
theorem mem_two {x y z : CScope} (h : z ∈ [x, y]) : z = x ∨ z = y := by
  cases h with
  | head => exact Or.inl rfl
  | tail _ hm =>
      cases hm with
      | head => exact Or.inr rfl
      | tail _ hm2 => cases hm2

/-- Validity with no expiry and a revocation time. -/
theorem validAt_none_some {f t r : Nat} (h0 : f ≤ t) (h1 : t < r) :
    ValidAt f none (some r) t := by
  refine ⟨h0, ?_, ?_⟩
  · intro e he
    cases he
  · intro x hx
    have hxx : r = x := Option.some.inj hx
    omega

/-- An edge with no required tags satisfies its condition for every scope. -/
theorem condOk_of_nil {sys : System CPrin CAct CRes CCtx CTag}
    {e : Edge CPrin CAct CRes CCtx CTag} (he : e.requiredTags = [])
    (s : CScope) : CondOk sys e s := by
  intro tg htg
  rw [he] at htg
  cases htg

end Qrvx
