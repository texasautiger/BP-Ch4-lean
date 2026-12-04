/-
Copyright (c) 2026 John M. Davis. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: John M. Davis
-/
import BPCh4.Basic

/-!
# Existence and uniqueness for initial value problems (Bohner & Peterson, Theorem 4.5)

The book obtains Theorem 4.5 from Corollary 7.12 (and Theorem 8.20). We prove it directly by
writing `Lx = f` as the first order system for `(x, p x^Δ)`:
`x^Δ = y / p`, `y^Δ = -q (x + μ y / p) + f`.

* Uniqueness, forward and backward, follows from a Gronwall-type estimate for the pair, as in
  `BPCh3.Uniqueness`.
* Forward existence on `[t₀, b]` follows from Picard iteration in a weighted sup norm.
* Backward existence follows from forward existence and uniqueness: for `a < t₀` the map from
  the data at `a` to the data at `t₀` is linear and injective on `ℝ²`, hence onto.

## Main statements

* `BPCh4.IsSolution.eq_of_initial` (Theorem 4.5, uniqueness).
* `BPCh4.exists_isSolution` (Theorem 4.5, existence on all of `T`).
* `BPCh4.IsSolutionOn.eq_of_initial`: uniqueness on `[a, σ²(b)]`, used for boundary value
  problems.

## Implementation notes

The book takes `t₀ ∈ T`. The value `x^Δ(t₀)` is only determined by `x` when `t₀ ∈ T^κ` (at a
left-scattered maximum every number is a `Δ`-derivative), so we take `t₀ ∈ T^κ`, as in
Chapter 3.
-/

open Set Filter Topology

namespace BPCh4

open TimeScale BPCh3

variable {T : TimeScale}

/-- **Theorem 4.5** (uniqueness). Two solutions of `Lx = f` with the same initial values at
`t₀ ∈ T^κ` agree on `T`. -/
theorem IsSolution.eq_of_initial {p q f x y : ℝ → ℝ} (hyp : SelfAdjointHyp T p q)
    (hx : IsSolution T p q f x) (hy : IsSolution T p q f y) {t₀ : ℝ} (ht₀ : t₀ ∈ T.kappa)
    (h0 : x t₀ = y t₀) (h1 : T.deltaDeriv x t₀ = T.deltaDeriv y t₀) :
    ∀ t ∈ T, x t = y t := by
  sorry

/-- **Theorem 4.5** (existence). For `f ∈ C_rd`, `t₀ ∈ T^κ` and any `x₀, x₀'` the initial value
problem `Lx = f`, `x(t₀) = x₀`, `x^Δ(t₀) = x₀'` has a solution on all of `T`. -/
theorem exists_isSolution {p q f : ℝ → ℝ} (hyp : SelfAdjointHyp T p q) (hf : T.IsRdContinuous f)
    {t₀ : ℝ} (ht₀ : t₀ ∈ T.kappa) (x₀ x₀' : ℝ) :
    ∃ x, IsSolution T p q f x ∧ x t₀ = x₀ ∧ T.deltaDeriv x t₀ = x₀' := by
  sorry

/-- Uniqueness on an interval: two solutions of `Lx = f` on `[a, b]` (`b ∈ T^{κ²}`) with the
same initial values at `a` agree on `[a, σ²(b)]`. -/
theorem IsSolutionOn.eq_of_initial {p q f x y : ℝ → ℝ} (hyp : SelfAdjointHyp T p q) {a b : ℝ}
    (ha : a ∈ T) (hb : b ∈ kappa2 T) (hab : a ≤ b) (hx : IsSolutionOn T p q f x a b)
    (hy : IsSolutionOn T p q f y a b) (h0 : x a = y a)
    (h1 : T.deltaDeriv x a = T.deltaDeriv y a) :
    ∀ t ∈ T, a ≤ t → t ≤ T.σ (T.σ b) → x t = y t := by
  sorry

/-- **Theorem 4.5.** The initial value problem has exactly one solution on `T`. -/
theorem existsUnique_isSolution {p q f : ℝ → ℝ} (hyp : SelfAdjointHyp T p q)
    (hf : T.IsRdContinuous f) {t₀ : ℝ} (ht₀ : t₀ ∈ T.kappa) (x₀ x₀' : ℝ) :
    ∃ x, (IsSolution T p q f x ∧ x t₀ = x₀ ∧ T.deltaDeriv x t₀ = x₀') ∧
      ∀ y, IsSolution T p q f y → y t₀ = x₀ → T.deltaDeriv y t₀ = x₀' → ∀ t ∈ T, y t = x t := by
  obtain ⟨x, hx, h0, h1⟩ := exists_isSolution hyp hf ht₀ x₀ x₀'
  exact ⟨x, ⟨hx, h0, h1⟩, fun y hy hy0 hy1 ↦
    hy.eq_of_initial hyp hx ht₀ (hy0.trans h0.symm) (hy1.trans h1.symm)⟩

end BPCh4
