/-
Copyright (c) 2026 John M. Davis. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: John M. Davis
-/
import BPCh4.Existence

/-!
# The Prüfer transformation (Bohner & Peterson, §4.1)

For a nontrivial solution `x` of (4.1) we have `x² + (p x^Δ)² ≠ 0` on `T^κ`, so we can write
`x = ϱ sin φ` (4.9) and `p x^Δ = ϱ cos φ` (4.10) with `ϱ > 0` and `0 ≤ φ < 2π`.

## Main statements

* `BPCh4.sq_add_quasiDeriv_sq_pos`: `x² + (p x^Δ)² > 0` on `T^κ` for a nontrivial solution.
* `BPCh4.exists_prufer` ((4.9), (4.10)).
* `BPCh4.prufer` (Theorem 4.19): the equations (4.11) and (4.12).

## Implementation notes

The angle `φ` need not be continuous (it jumps by `2π`), but `sin φ = x / ϱ` and
`cos φ = p x^Δ / ϱ` are `Δ`-differentiable. Theorem 4.19 is therefore stated for
`ϱ = √(x² + (p x^Δ)²)`, `S = x / ϱ`, `C = p x^Δ / ϱ` in place of `ϱ`, `sin φ`, `cos φ`; it asserts
that these are `Δ`-differentiable on `T^{κ²}` (implicit in the book) and that (4.11), (4.12)
hold, where (4.11) and (4.12) were rebuilt from (4.13), (4.14) of the proof:
* (4.11) `ϱ^Δ = ϱ { (1/p) C S^σ - q S C^σ - (μq/p) C C^σ - S^Δ S^σ - C^Δ C^σ }`,
* (4.12) `S^Δ C^σ - C^Δ S^σ = (1/p) C C^σ + q S S^σ + (μq/p) C S^σ`.
-/

open Set Filter Topology

namespace BPCh4

open TimeScale BPCh3

variable {T : TimeScale}

/-- A solution of (4.1) with `x(t) = 0` and `(p x^Δ)(t) = 0` at some `t ∈ T^κ` vanishes on
`T`; hence `x² + (p x^Δ)² > 0` on `T^κ` for a nontrivial solution. -/
theorem sq_add_quasiDeriv_sq_pos {p q x : ℝ → ℝ} (hyp : SelfAdjointHyp T p q)
    (hx : IsSolution T p q 0 x) (hne : ∃ t ∈ T, x t ≠ 0) {t : ℝ} (ht : t ∈ T.kappa) :
    0 < x t ^ 2 + quasiDeriv T p x t ^ 2 := by
  sorry

/-- (4.9), (4.10): `x = ϱ sin φ`, `p x^Δ = ϱ cos φ` with `ϱ > 0`, `0 ≤ φ < 2π` on `T^κ`. -/
theorem exists_prufer {p q x : ℝ → ℝ} (hyp : SelfAdjointHyp T p q) (hx : IsSolution T p q 0 x)
    (hne : ∃ t ∈ T, x t ≠ 0) :
    ∃ ϱ φ : ℝ → ℝ, ∀ t ∈ T.kappa, 0 < ϱ t ∧ 0 ≤ φ t ∧ φ t < 2 * Real.pi ∧
      x t = ϱ t * Real.sin (φ t) ∧ quasiDeriv T p x t = ϱ t * Real.cos (φ t) := by
  sorry

/-- **Theorem 4.19** (Prüfer transformation). Let `x` be a nontrivial solution of (4.1) and put
`ϱ = √(x² + (p x^Δ)²)`, `S = x / ϱ = sin φ`, `C = p x^Δ / ϱ = cos φ`. Then at every
`t ∈ T^{κ²}`, `ϱ`, `S` and `C` are `Δ`-differentiable and (4.11), (4.12) hold. -/
theorem prufer {p q x : ℝ → ℝ} (hyp : SelfAdjointHyp T p q) (hx : IsSolution T p q 0 x)
    (hne : ∃ t ∈ T, x t ≠ 0) {t : ℝ} (ht : t ∈ kappa2 T) :
    let ϱ : ℝ → ℝ := fun s ↦ Real.sqrt (x s ^ 2 + quasiDeriv T p x s ^ 2)
    let S : ℝ → ℝ := fun s ↦ x s / ϱ s
    let C : ℝ → ℝ := fun s ↦ quasiDeriv T p x s / ϱ s
    ∃ ϱ' S' C' : ℝ, T.HasDeltaDerivAt ϱ ϱ' t ∧ T.HasDeltaDerivAt S S' t ∧
      T.HasDeltaDerivAt C C' t ∧
      ϱ' = ϱ t * (1 / p t * C t * S (T.σ t) - q t * S t * C (T.σ t)
        - T.μ t * q t / p t * C t * C (T.σ t) - S' * S (T.σ t) - C' * C (T.σ t)) ∧
      S' * C (T.σ t) - C' * S (T.σ t) = 1 / p t * C t * C (T.σ t) + q t * S t * S (T.σ t)
        + T.μ t * q t / p t * C t * S (T.σ t) := by
  sorry

end BPCh4
