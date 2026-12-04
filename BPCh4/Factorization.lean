/-
Copyright (c) 2026 John M. Davis. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: John M. Davis
-/
import BPCh4.Oscillation

/-!
# Pólya and Trench factorizations, recessive solutions (Bohner & Peterson, §4.3)

Let `ω = sup T`; if `ω < ∞` it is assumed that `ρ(ω) = ω`. The interval `[a, ω)` is
`{t ∈ T | a ≤ t, t < ω}`, and limits "as `t → ω⁻`" are taken along `T`.

## Main definitions

* `BPCh4.HasLeftDenseEnd T`: `sup T = ∞`, or `ω = sup T < ∞` with `ρ(ω) = ω`.
* `BPCh4.endFilter T`: the filter of `t → ω⁻` along `T`.
* `BPCh4.BeforeEnd T t`: `t ∈ T` and `t < ω`.

## Main statements

* `BPCh4.polya_factorization` (Theorem 4.59).
* `BPCh4.trench_factorization` (Theorem 4.60).
* `BPCh4.exists_recessive` (Theorem 4.61).
* `BPCh4.leighton_wintner` (Theorem 4.64, Leighton–Wintner theorem).

## Implementation notes

* In Theorem 4.59 the factorization `Lx = ρ₁^σ {ρ₂ (ρ₁ x)^Δ}^Δ` with `ρ₁ = 1/u`,
  `ρ₂ = p u u^σ` holds for any `p ≠ 0`; the positivity `ρ₂ > 0` asserted in the book needs
  `p > 0` at right-dense points (as for (4.19)) and is stated under `p > 0`.
* The factorizations are stated as the identity on `T^{κ²}` (resp. on `[a, ω) ∩ T^{κ²}`) for
  `x ∈ 𝔻`, with the `Δ`-differentiability of `ρ₂ (ρ₁ x)^Δ` included in the conclusion.
-/

open Set Filter Topology

namespace BPCh4

open TimeScale BPCh3

variable (T : TimeScale)

/-- `sup T = ∞`, or `ω = sup T < ∞` is left-dense (`ρ(ω) = ω`). -/
def HasLeftDenseEnd : Prop :=
  (∀ t, ∃ s ∈ T, t < s) ∨ (BddAbove (T : Set ℝ) ∧ T.IsLeftDense (sSup (T : Set ℝ)))

/-- The filter of `t → ω⁻` along `T`, `ω = sup T`. -/
noncomputable def endFilter : Filter ℝ :=
  open scoped Classical in
  if BddAbove (T : Set ℝ) then 𝓝[(T : Set ℝ) ∩ Iio (sSup (T : Set ℝ))] (sSup (T : Set ℝ))
  else atTop ⊓ 𝓟 (T : Set ℝ)

/-- `t ∈ T` and `t < ω = sup T`. -/
def BeforeEnd (t : ℝ) : Prop :=
  t ∈ T ∧ ¬IsGreatest (T : Set ℝ) t

variable {T}

/-- **Theorem 4.59** (Pólya factorization). If (4.1) has a solution `u` without generalized
zeros in `T`, then for `x ∈ 𝔻`, with `ρ₁ = 1/u` and `ρ₂ = p u u^σ`,
`Lx = ρ₁^σ {ρ₂ (ρ₁ x)^Δ}^Δ` on `T^{κ²}`. -/
theorem polya_factorization {p q u x : ℝ → ℝ} (hyp : SelfAdjointHyp T p q)
    (hu : IsSolution T p q 0 u) (hz : ∀ t ∈ T, ¬HasGenZeroAt T p u t) (hx : IsInD T p x)
    {t : ℝ} (ht : t ∈ kappa2 T) :
    T.HasDeltaDerivAt
      (fun s ↦ p s * u s * u (T.σ s) * T.deltaDeriv (fun r ↦ x r / u r) s)
      (u (T.σ t) * L T p q x t) t := by
  sorry

/-- **Theorem 4.59**: `ρ₂ = p u u^σ > 0` on `T^κ` when `p > 0`. -/
theorem polya_factorization_pos {p q u : ℝ → ℝ} (hyp : SelfAdjointHyp T p q)
    (hp : ∀ t ∈ T, 0 < p t) (hu : IsSolution T p q 0 u)
    (hz : ∀ t ∈ T, ¬HasGenZeroAt T p u t) {t : ℝ} (ht : t ∈ T.kappa) :
    0 < p t * u t * u (T.σ t) := by
  sorry

/-- **Theorem 4.60** (Trench factorization). Let `a ∈ T`, `p > 0`, `ω = sup T` with `ρ(ω) = ω` if
`ω < ∞`. If (4.1) has a solution that is positive on `[a, ω)`, there are functions `γ₁, γ₂`,
positive on `[a, ω)`, with `∫_a^ω Δt / γ₂(t) = ∞` (4.29), such that for every `x ∈ 𝔻`,
`Lx = γ₁^σ {γ₂ (γ₁ x)^Δ}^Δ` on `[a, ω) ∩ T^{κ²}`. -/
theorem trench_factorization {p q : ℝ → ℝ} (hyp : SelfAdjointHyp T p q)
    (hp : ∀ t ∈ T, 0 < p t) (hend : HasLeftDenseEnd T) {a : ℝ} (ha : a ∈ T)
    (hpos : ∃ u, IsSolution T p q 0 u ∧ ∀ t, BeforeEnd T t → a ≤ t → 0 < u t) :
    ∃ γ₁ γ₂ : ℝ → ℝ, (∀ t, BeforeEnd T t → a ≤ t → 0 < γ₁ t ∧ 0 < γ₂ t) ∧
      Tendsto (fun t ↦ T.deltaIntegral (fun s ↦ 1 / γ₂ s) a t) (endFilter T) atTop ∧
      ∀ x, IsInD T p x → ∀ t ∈ kappa2 T, BeforeEnd T t → a ≤ t →
        T.HasDeltaDerivAt (fun s ↦ γ₂ s * T.deltaDeriv (fun r ↦ γ₁ r * x r) s)
          (L T p q x t / γ₁ (T.σ t)) t := by
  sorry

/-- **Theorem 4.61** (recessive and dominant solutions). Let `a ∈ T`, `p > 0`, `ω = sup T` with
`ρ(ω) = ω` if `ω < ∞`. If (4.1) has a solution positive on `[a, ω)`, there is a solution `u`
positive on `[a, ω)` (a *recessive* solution at `ω`) such that every solution `v` with
`W(u, v) ≠ 0` (a *dominant* solution) satisfies `u(t)/v(t) → 0` as `t → ω⁻`,
`∫_a^ω Δt / (p u u^σ) = ∞`, `∫_b^ω Δt / (p v v^σ) < ∞` for `b < ω` close to `ω`, and (4.31)
`p v^Δ / v > p u^Δ / u` for `t < ω` close to `ω`. -/
theorem exists_recessive {p q : ℝ → ℝ} (hyp : SelfAdjointHyp T p q) (hp : ∀ t ∈ T, 0 < p t)
    (hend : HasLeftDenseEnd T) {a : ℝ} (ha : a ∈ T)
    (hpos : ∃ u, IsSolution T p q 0 u ∧ ∀ t, BeforeEnd T t → a ≤ t → 0 < u t) :
    ∃ u, IsSolution T p q 0 u ∧ (∀ t, BeforeEnd T t → a ≤ t → 0 < u t) ∧
      Tendsto (fun t ↦ T.deltaIntegral (fun s ↦ 1 / (p s * u s * u (T.σ s))) a t)
        (endFilter T) atTop ∧
      ∀ v, IsSolution T p q 0 v → (∀ t ∈ T.kappa, wronskian T u v t ≠ 0) →
        Tendsto (fun t ↦ u t / v t) (endFilter T) (𝓝 0) ∧
        (∃ b, BeforeEnd T b ∧ a ≤ b ∧ ∃ l : ℝ,
          Tendsto (fun t ↦ T.deltaIntegral (fun s ↦ 1 / (p s * v s * v (T.σ s))) b t)
            (endFilter T) (𝓝 l)) ∧
        ∀ᶠ t in endFilter T, quasiDeriv T p u t / u t < quasiDeriv T p v t / v t := by
  sorry

/-- **Theorem 4.64** (Leighton–Wintner theorem). Let `a ∈ T`, `p > 0`, `sup T = ∞`, and (4.32)
`∫_a^∞ Δt / p(t) = ∫_a^∞ q(t) Δt = ∞`. Then (4.1) is oscillatory on `[a, ∞)`. -/
theorem leighton_wintner {p q : ℝ → ℝ} (hyp : SelfAdjointHyp T p q) (hp : ∀ t ∈ T, 0 < p t)
    (hT : ∀ t, ∃ s ∈ T, t < s) {a : ℝ} (ha : a ∈ T)
    (hp_top : ∀ C : ℝ, ∃ t₁ ∈ T, ∀ t ∈ T, t₁ ≤ t → C ≤ T.deltaIntegral (fun s ↦ 1 / p s) a t)
    (hq_top : ∀ C : ℝ, ∃ t₁ ∈ T, ∀ t ∈ T, t₁ ≤ t → C ≤ T.deltaIntegral q a t) :
    IsOscillatory T p q a := by
  sorry

end BPCh4
