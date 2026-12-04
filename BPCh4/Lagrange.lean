/-
Copyright (c) 2026 John M. Davis. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: John M. Davis
-/
import BPCh4.Existence

/-!
# Wronskians, the Lagrange identity and Abel's formula (Bohner & Peterson, §4.1)

## Main definitions

* `BPCh4.wronskian T x y`: `W(x, y) = x y^Δ - x^Δ y` (Definition 4.27).
* `BPCh4.lagrangeBracket T p x y`: `{x; y} = p W(x, y)` (Definition 4.29).

## Main statements

* `BPCh4.wronskian_eq_sigma` (Lemma 4.28).
* `BPCh4.lagrange_identity` (Theorem 4.30).
* `BPCh4.abel` (Corollary 4.31), `BPCh4.wronskian_eq_zero_or_ne_zero` (Corollary 4.32).
* `BPCh4.green_identity` (Theorem 4.94, Green's theorem, for general `p`; §4.5 uses `p = 1`).

## Implementation notes

The Wronskian is a real-valued function of `t`; it is evaluated on `T^κ`, where `x^Δ`, `y^Δ`
are defined. This is a separate definition from `BPCh3.wronskian`, which is complex-valued.
-/

open Set Filter Topology

namespace BPCh4

open TimeScale BPCh3

variable (T : TimeScale)

/-- **Definition 4.27.** The Wronskian `W(x, y)(t) = x(t) y^Δ(t) - x^Δ(t) y(t)`. -/
noncomputable def wronskian (x y : ℝ → ℝ) (t : ℝ) : ℝ :=
  x t * T.deltaDeriv y t - T.deltaDeriv x t * y t

/-- **Definition 4.29.** The Lagrange bracket `{x; y}(t) = p(t) W(x, y)(t)`. -/
noncomputable def lagrangeBracket (p x y : ℝ → ℝ) (t : ℝ) : ℝ :=
  p t * wronskian T x y t

variable {T}

/-- **Lemma 4.28.** `W(x, y) = x^σ y^Δ - x^Δ y^σ` on `T^κ`. -/
theorem wronskian_eq_sigma {x y : ℝ → ℝ} {t : ℝ} (ht : t ∈ T.kappa)
    (hx : T.DeltaDifferentiableAt x t) (hy : T.DeltaDifferentiableAt y t) :
    wronskian T x y t = x (T.σ t) * T.deltaDeriv y t - T.deltaDeriv x t * y (T.σ t) := by
  sorry

/-- The Lagrange bracket in terms of quasi-derivatives: `{x; y} = x (p y^Δ) - (p x^Δ) y`. -/
theorem lagrangeBracket_eq (p x y : ℝ → ℝ) (t : ℝ) :
    lagrangeBracket T p x y t = x t * quasiDeriv T p y t - quasiDeriv T p x t * y t := by
  simp only [lagrangeBracket, wronskian, quasiDeriv]
  ring

/-- **Theorem 4.30** (Lagrange identity). For `x, y ∈ 𝔻`,
`x^σ Ly - y^σ Lx = {x; y}^Δ` on `T^{κ²}`. -/
theorem lagrange_identity {p q x y : ℝ → ℝ} (hx : IsInD T p x) (hy : IsInD T p y) {t : ℝ}
    (ht : t ∈ kappa2 T) :
    T.HasDeltaDerivAt (lagrangeBracket T p x y)
      (x (T.σ t) * L T p q y t - y (T.σ t) * L T p q x t) t := by
  sorry

/-- **Corollary 4.31** (Abel's formula). If `x` and `y` solve (4.1), then `p W(x, y)` is
constant on `T^κ`, i.e. `W(x, y)(t) = C / p(t)`. -/
theorem abel {p q x y : ℝ → ℝ} (hyp : SelfAdjointHyp T p q) (hx : IsSolution T p q 0 x)
    (hy : IsSolution T p q 0 y) :
    ∃ C : ℝ, ∀ t ∈ T.kappa, wronskian T x y t = C / p t := by
  sorry

/-- **Corollary 4.31**, bracket form: `{x; y}(t) = {x; y}(s)` for `s, t ∈ T^κ`. -/
theorem lagrangeBracket_const {p q x y : ℝ → ℝ} (hyp : SelfAdjointHyp T p q)
    (hx : IsSolution T p q 0 x) (hy : IsSolution T p q 0 y) {s t : ℝ} (hs : s ∈ T.kappa)
    (ht : t ∈ T.kappa) : lagrangeBracket T p x y t = lagrangeBracket T p x y s := by
  sorry

/-- **Corollary 4.32.** If `x` and `y` solve (4.1), then either `W(x, y) = 0` on all of `T^κ`
or `W(x, y) ≠ 0` on all of `T^κ`. -/
theorem wronskian_eq_zero_or_ne_zero {p q x y : ℝ → ℝ} (hyp : SelfAdjointHyp T p q)
    (hx : IsSolution T p q 0 x) (hy : IsSolution T p q 0 y) :
    (∀ t ∈ T.kappa, wronskian T x y t = 0) ∨ (∀ t ∈ T.kappa, wronskian T x y t ≠ 0) := by
  sorry

/-- If `x` and `y` solve (4.1) and `W(x, y) ≠ 0` on `T^κ`, every solution is a linear
combination of `x` and `y`. -/
theorem IsSolution.eq_linear_comb {p q x y z : ℝ → ℝ} (hyp : SelfAdjointHyp T p q)
    (hx : IsSolution T p q 0 x) (hy : IsSolution T p q 0 y)
    (hW : ∀ t ∈ T.kappa, wronskian T x y t ≠ 0) (hz : IsSolution T p q 0 z)
    (hT : T.kappa.Nonempty) :
    ∃ c₁ c₂ : ℝ, ∀ t ∈ T, z t = c₁ * x t + c₂ * y t := by
  sorry

/-- **Theorem 4.94** (Green's theorem). For `x, y ∈ 𝔻` and `a ≤ b` in `T` with
`[a, b) ⊆ T^{κ²}`, `∫_a^b (x^σ Ly - y^σ Lx) Δt = {x; y}(b) - {x; y}(a)`. -/
theorem green_identity {p q x y : ℝ → ℝ} (hyp : SelfAdjointHyp T p q) (hx : IsInD T p x)
    (hy : IsInD T p y) {a b : ℝ} (ha : a ∈ T) (hb : b ∈ T.kappa) (hab : a ≤ b)
    (hsub : ∀ t ∈ T, a ≤ t → t < b → t ∈ kappa2 T) :
    T.deltaIntegral (fun t ↦ x (T.σ t) * L T p q y t - y (T.σ t) * L T p q x t) a b =
      lagrangeBracket T p x y b - lagrangeBracket T p x y a := by
  sorry

end BPCh4
