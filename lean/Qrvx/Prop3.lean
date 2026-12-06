/-
QRVX-MAT-001, Paper 1 (§5): Proposition 3 — bounded staleness of snapshot
evaluation, BASE SEMANTICS ONLY, mechanised in core Lean 4 (no Mathlib).

Scope of this mechanisation, stated exactly so the paper can cite it
honestly: the theorem below covers ONLY the base (fresh-freeze) semantics
bound — a single snapshot derivation (`CanHoldSnap`, one frozen edge
contribution on top of direct grants), where every edge's lifetime is
capped at `Δ` ticks after its creation. The iterated/token form of
Proposition 3 (chains of re-frozen contributions, token-carried freezes)
remains a prose proof in the paper; it is NOT mechanised here.

Idea: a frozen contribution was, at the edge's creation time `τ`, genuine
dynamic authority of the delegator, hence in `RootPool(τ, ·)` by Theorem 1
(containment). The edge is still valid at `t`, so `τ ≤ t`; and validity at
`t` forces `t` before the edge's expiry, which the lifetime cap bounds by
`τ + Δ`. So the scope was in RootPool at some `τ` within the last `Δ`
ticks — snapshot authority is stale by at most the edge-lifetime cap. The
cap hypothesis requires every edge to HAVE an expiry: an edge with
`expiry = none` is unbounded and no such bound can hold for it.
-/

import Qrvx.Prop2

namespace Qrvx

variable {Prin Act Res Ctx Tag : Type}

/-- `RootPoolWindow sys t Δ c s`: `s` was in `RootPool(·, c)` at some time
    `τ` within the last `Δ` ticks before `t` (Nat-arithmetic form:
    `τ ≤ t ≤ τ + Δ`). -/
def RootPoolWindow (sys : System Prin Act Res Ctx Tag) (t Δ : Nat)
    (c : Ctx) (s : Scope Act Res Ctx) : Prop :=
  ∃ τ, t ≤ τ + Δ ∧ τ ≤ t ∧ RootPool sys τ c s

/-- **Proposition 3, base (fresh-freeze) semantics bound.** If every edge
    of `sys` has an expiry at most `Δ` ticks after its creation
    (`hcap`), then every scope held under snapshot evaluation at `t` was
    in RootPool at some `τ` with `τ ≤ t ≤ τ + Δ`.

    Proof. By cases on the snapshot derivation. `direct`: take `τ := t`;
    a direct grant is in RootPool at `t` by Definition 3. `frozen` via
    edge `e`: `Frozen` gives dynamic authority of the delegator at
    `e.createdAt`, so Theorem 1 (`containment`) puts the scope in
    `RootPool(e.createdAt, ·)`; take `τ := e.createdAt`. Validity of `e`
    at `t` gives `τ ≤ t`, and gives `t < x` for the expiry `x` whose
    existence `hcap` supplies; with `x ≤ τ + Δ` this yields `t ≤ τ + Δ`. -/
theorem prop3_base_bound {sys : System Prin Act Res Ctx Tag} {t Δ : Nat}
    {c : Ctx} {p : Prin} {s : Scope Act Res Ctx}
    (hcap : ∀ e ∈ sys.edges, ∃ x, e.expiry = some x ∧ x ≤ e.createdAt + Δ)
    (h : CanHoldSnap sys t c p s) :
    RootPoolWindow sys t Δ c s := by
  cases h with
  | direct hdir _ =>
      have ⟨hc, g, hg, _hp, hsc, hv⟩ := hdir
      exact ⟨t, Nat.le_add_right t Δ, Nat.le_refl t, ⟨hc, g, hg, hsc, hv⟩⟩
  | frozen e he _hp hv hfr _hd =>
      have ⟨_hsc, _hcond, hcan⟩ := hfr
      obtain ⟨x, hxeq, hxle⟩ := hcap e he
      have htx : t < x := hv.2.1 x hxeq
      exact ⟨e.createdAt, by omega, hv.1, containment hcan⟩

end Qrvx
