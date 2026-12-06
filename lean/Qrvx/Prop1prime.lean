/-
QRVX-MAT-001, Paper 1 (§4): Proposition 1′ — safe recombination,
mechanised in core Lean 4 (no Mathlib).

Proposition 1 shows variant-B recombination can manufacture scopes outside
RootPool. Proposition 1′ characterises exactly when that cannot happen at a
fixed (sys, t, c, p): variant-B authority at `p` stays inside RootPool iff
every scope that *could* be assembled at `p` by recombining components of
`p`'s edge-derived scopes — one derived scope supplying the action, one
(possibly another) the resource, one the context `c` — and that is not
denied at `p`, is already in RootPool.

`DerivedB sys t p d` is the edge-derived set of Definition 4 (v0.2): `d`
reaches `p` over a currently-valid edge whose delegator holds `d` under
variant B. The recombine closure at `p` is the component-wise closure of
exactly this set, so the characterisation is tight in both directions.
-/

import Qrvx.Prop1

namespace Qrvx

variable {Prin Act Res Ctx Tag : Type}

/-- The edge-derived scopes of `p` at `t` under variant B: `d` is delivered
    over an edge valid at `t`, in the edge's bound, satisfying the edge
    condition, and held by the edge's delegator under variant B (at `d`'s
    own context, as in the fixed point of Definition 4). -/
def DerivedB (sys : System Prin Act Res Ctx Tag) (t : Nat) (p : Prin)
    (d : Scope Act Res Ctx) : Prop :=
  ∃ e ∈ sys.edges, ∃ q, e.delegator = q ∧ e.delegate = p ∧
    ValidAt e.createdAt e.expiry e.revokedAt t ∧
    d ∈ e.scopes ∧ CondOk sys e d ∧ CanHoldB sys t d.context q d

/-- **Proposition 1′ (safe recombination).** For fixed `sys`, `t`, `c`, `p`:
    variant-B authority of `p` at `(t, c)` is contained in `RootPool(t, c)`
    if and only if every recombination of components of `p`'s edge-derived
    scopes landing in context `c` — action from one derived scope, resource
    from another, context `c` from a third — that is not denied at `p` is
    already in `RootPool(t, c)`.

    Proof. (→) Given derived witnesses d1 d2 d3 for the action, resource
    and context and non-denial of `⟨a, r, c⟩`, the `recombine` constructor
    applied to the three witnessing edges yields
    `CanHoldB sys t c p ⟨a, r, c⟩`, and the containment hypothesis applies.
    (←) By cases on the variant-B derivation: the `direct` case is
    Definition 3 (`DirectAt ⊆ RootPool`, as in Theorem 1); in the
    `recombine` case the three derived scopes are members of `DerivedB` by
    construction, the target scope is `⟨d1.action, d2.resource, d3.context⟩`
    with `d3.context = c` the derivation's context index, and non-denial is
    among the constructor's hypotheses — so the stated condition applies. -/
theorem prop1prime_characterisation {sys : System Prin Act Res Ctx Tag}
    {t : Nat} {c : Ctx} {p : Prin} :
    (∀ s, CanHoldB sys t c p s → RootPool sys t c s) ↔
    (∀ (a : Act) (r : Res),
      (∃ d, DerivedB sys t p d ∧ d.action = a) →
      (∃ d, DerivedB sys t p d ∧ d.resource = r) →
      (∃ d, DerivedB sys t p d ∧ d.context = c) →
      ¬ sys.denied p ⟨a, r, c⟩ → RootPool sys t c ⟨a, r, c⟩) := by
  constructor
  · intro h a r h1 h2 h3 hdenied
    obtain ⟨d1, hd1, ha⟩ := h1
    obtain ⟨d2, hd2, hr⟩ := h2
    obtain ⟨d3, hd3, hc⟩ := h3
    obtain ⟨e1, he1, q1, hq1, hp1, hv1, hsc1, hcond1, hcan1⟩ := hd1
    obtain ⟨e2, he2, q2, hq2, hp2, hv2, hsc2, hcond2, hcan2⟩ := hd2
    obtain ⟨e3, he3, q3, hq3, hp3, hv3, hsc3, hcond3, hcan3⟩ := hd3
    exact h _ (CanHoldB.recombine e1 e2 e3
      he1 hq1 hp1 hv1 hsc1 hcond1 hcan1
      he2 hq2 hp2 hv2 hsc2 hcond2 hcan2
      he3 hq3 hp3 hv3 hsc3 hcond3 hcan3
      ha hr hc hdenied)
  · intro hcond s hs
    cases hs with
    | direct hdir _ =>
        have ⟨hc, g, hg, _hp, hsc, hv⟩ := hdir
        exact ⟨hc, g, hg, hsc, hv⟩
    | recombine e1 e2 e3
        he1 hq1 hp1 hv1 hsc1 hcond1 hcan1
        he2 hq2 hp2 hv2 hsc2 hcond2 hcan2
        he3 hq3 hp3 hv3 hsc3 hcond3 hcan3
        ha hr hc hdenied =>
        exact hcond s.action s.resource
          ⟨_, ⟨e1, he1, _, hq1, hp1, hv1, hsc1, hcond1, hcan1⟩, ha⟩
          ⟨_, ⟨e2, he2, _, hq2, hp2, hv2, hsc2, hcond2, hcan2⟩, hr⟩
          ⟨_, ⟨e3, he3, _, hq3, hp3, hv3, hsc3, hcond3, hcan3⟩, hc⟩
          hdenied

end Qrvx
