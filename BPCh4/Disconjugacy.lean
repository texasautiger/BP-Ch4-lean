/-
Copyright (c) 2026 John M. Davis. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: John M. Davis
-/
import BPCh4.Riccati

/-!
# Disconjugacy, Picone's identity and Jacobi's condition (Bohner & Peterson, §4.3)

## Main definitions

* `BPCh4.IsPiecewiseC1rd T u u' a c`: `u ∈ C¹_prd([a, c])` with (piecewise) derivative `u'`.
* `BPCh4.IsAdmissible T a b u u'`: `u ∈ 𝒜`, i.e. `u ∈ C¹_prd([a, σ²(b)])`, `u(a) = u(σ²(b)) = 0`.
* `BPCh4.quadFunctional T p q a b u u'`: `ℱ(u) = ∫_a^{σ²(b)} (p (u^Δ)² - q (u^σ)²) Δt`.
* `BPCh4.IsPosDefOn T p q a b` (Definition 4.54).

## Main statements

* `BPCh4.disconjugate_iff_exists_pos` (Theorem 4.53).
* `BPCh4.picone` (Theorem 4.55, Picone's identity).
* `BPCh4.quadFunctional_cutoff` (Theorem 4.56).
* `BPCh4.jacobi` (Theorem 4.57, Jacobi's condition).
* `BPCh4.disconjugate_q_zero` (Exercise 4.58).

## Implementation notes

* A function in `C¹_prd` is given together with its derivative `u'`: there is a partition
  `a = τ₀ < ⋯ < τₙ = c` of points of `T` such that on each `[τᵢ, τᵢ₊₁]` the function `u` agrees
  with a function in `C¹_rd(T)`, whose derivative is `u'` on `[τᵢ, τᵢ₊₁)`. At a right-scattered
  break point `u'` is therefore the forward difference quotient, as in the book; at a
  right-dense break point its value does not affect `ℱ`.
* Theorem 4.56 is stated with the cut-off function `u` written out (`u = 0` on `[a, c]`, `u = x`
  on `[σ(c), d]`, `u = 0` on `[σ(d), σ²(b)]`; the display is lost in the text extract and was
  rebuilt from the proof), and `u'` given by forward difference quotients at `c` and `d`.
-/

open Set Filter Topology

namespace BPCh4

open TimeScale BPCh3

variable (T : TimeScale)

/-- `u ∈ C¹_prd([a, c])` with derivative `u'`: on each interval of a finite partition of
`[a, c]` by points of `T`, `u` agrees with a `C¹_rd` function whose derivative is `u'`. -/
def IsPiecewiseC1rd (u u' : ℝ → ℝ) (a c : ℝ) : Prop :=
  ∃ (n : ℕ) (τ : ℕ → ℝ) (v v' : ℕ → ℝ → ℝ), τ 0 = a ∧ τ n = c ∧ (∀ i ≤ n, τ i ∈ T) ∧
    (∀ i < n, τ i < τ (i + 1)) ∧
    ∀ i < n, T.IsRdContinuous (v' i) ∧ (∀ t ∈ T.kappa, T.HasDeltaDerivAt (v i) (v' i t) t) ∧
      (∀ t ∈ T, τ i ≤ t → t ≤ τ (i + 1) → u t = v i t) ∧
      (∀ t ∈ T, τ i ≤ t → t < τ (i + 1) → u' t = v' i t)

/-- The class `𝒜`: `u ∈ C¹_prd([a, σ²(b)])` with `u(a) = u(σ²(b)) = 0`. -/
def IsAdmissible (a b : ℝ) (u u' : ℝ → ℝ) : Prop :=
  IsPiecewiseC1rd T u u' a (T.σ (T.σ b)) ∧ u a = 0 ∧ u (T.σ (T.σ b)) = 0

/-- The quadratic functional `ℱ(u) = ∫_a^{σ²(b)} (p(t) (u^Δ(t))² - q(t) u²(σ(t))) Δt`. -/
noncomputable def quadFunctional (p q : ℝ → ℝ) (a b : ℝ) (u u' : ℝ → ℝ) : ℝ :=
  T.deltaIntegral (fun t ↦ p t * u' t ^ 2 - q t * u (T.σ t) ^ 2) a (T.σ (T.σ b))

/-- **Definition 4.54.** `ℱ` is *positive definite* on `𝒜` if `ℱ(u) ≥ 0` for all `u ∈ 𝒜` and
`ℱ(u) = 0` only for `u = 0`. -/
def IsPosDefOn (p q : ℝ → ℝ) (a b : ℝ) : Prop :=
  ∀ u u', IsAdmissible T a b u u' →
    0 ≤ quadFunctional T p q a b u u' ∧
      (quadFunctional T p q a b u u' = 0 → ∀ t ∈ T, a ≤ t → t ≤ T.σ (T.σ b) → u t = 0)

variable {T}

/-- **Theorem 4.53** (first part). Let `p > 0`. If (4.1) is disconjugate on `[a, σ²(b)]`, then
(4.1) has a solution that is positive on `[a, σ²(b)]`. -/
theorem exists_pos_of_disconjugate {p q : ℝ → ℝ} (hyp : SelfAdjointHyp T p q)
    (hp : ∀ t ∈ T, 0 < p t) {a b : ℝ} (ha : a ∈ T) (hb : b ∈ kappa2 T) (hab : a ≤ b)
    (hdis : IsDisconjugateOn T p q a (T.σ (T.σ b))) :
    ∃ x, IsSolution T p q 0 x ∧ ∀ t ∈ T, a ≤ t → t ≤ T.σ (T.σ b) → 0 < x t := by
  sorry

/-- **Theorem 4.53** (second part). Let `p > 0`. If (4.1) has a solution that is positive on
`[c, d]`, then (4.1) is disconjugate on `[c, d]`. -/
theorem disconjugate_of_pos {p q x : ℝ → ℝ} (hyp : SelfAdjointHyp T p q)
    (hp : ∀ t ∈ T, 0 < p t) (hx : IsSolution T p q 0 x) {c d : ℝ}
    (hpos : ∀ t ∈ T, c ≤ t → t ≤ d → 0 < x t) : IsDisconjugateOn T p q c d := by
  sorry

/-- **Theorem 4.53.** For `p > 0`, (4.1) is disconjugate on `[a, σ²(b)]` if and only if it has
a solution that is positive on `[a, σ²(b)]`. -/
theorem disconjugate_iff_exists_pos {p q : ℝ → ℝ} (hyp : SelfAdjointHyp T p q)
    (hp : ∀ t ∈ T, 0 < p t) {a b : ℝ} (ha : a ∈ T) (hb : b ∈ kappa2 T) (hab : a ≤ b) :
    IsDisconjugateOn T p q a (T.σ (T.σ b)) ↔
      ∃ x, IsSolution T p q 0 x ∧ ∀ t ∈ T, a ≤ t → t ≤ T.σ (T.σ b) → 0 < x t := by
  refine ⟨exists_pos_of_disconjugate hyp hp ha hb hab, ?_⟩
  rintro ⟨x, hx, hpos⟩
  exact disconjugate_of_pos hyp hp hx hpos

/-- **Theorem 4.55** (Picone's identity), pointwise form. If `z^Δ(t) = -q(t) - z²(t)/(p + μz)(t)`
with `p(t) + μ(t) z(t) > 0` and `u^Δ(t) = u'`, then
`(z u²)^Δ(t) = p (u')² - q (u^σ)² - (z u^σ - (p + μz) u')² / (p + μz)`. -/
theorem picone {p q z u : ℝ → ℝ} {t u' : ℝ} (ht : t ∈ T)
    (hz : T.HasDeltaDerivAt z (-q t - z t ^ 2 / (p t + T.μ t * z t)) t)
    (hpos : 0 < p t + T.μ t * z t) (hu : T.HasDeltaDerivAt u u' t) :
    T.HasDeltaDerivAt (fun s ↦ z s * u s ^ 2)
      (p t * u' ^ 2 - q t * u (T.σ t) ^ 2 -
        (z t * u (T.σ t) - (p t + T.μ t * z t) * u') ^ 2 / (p t + T.μ t * z t)) t := by
  sorry

/-- **Theorem 4.56.** Let `x` solve (4.1), `a ≤ c ≤ σ(c) < d ≤ σ(b)`, and let `u = 0` on
`[a, c]`, `u = x` on `[σ(c), d]`, `u = 0` on `[σ(d), σ²(b)]`,
with `u^Δ` the forward difference quotient at `c` and `d`. Then
`ℱ(u) = C + D`, where `C = -p(c) x(c) x^Δ(c)` if `μ(c) = 0` and `C = p(c) x(c) x^σ(c) / μ(c)` if
`μ(c) > 0`, and `D = p(d) x(d) x^Δ(d)` if `μ(d) = 0` and `D = p(d) x(d) x^σ(d) / μ(d)` if
`μ(d) > 0`. -/
theorem quadFunctional_cutoff {p q x : ℝ → ℝ} (hyp : SelfAdjointHyp T p q)
    (hx : IsSolution T p q 0 x) {a b c d : ℝ} (ha : a ∈ T) (hb : b ∈ kappa2 T) (hc : c ∈ T)
    (hd : d ∈ T) (hac : a ≤ c) (hcd : T.σ c < d) (hdb : d ≤ T.σ b) :
    let u : ℝ → ℝ := fun t ↦ if t ≤ c then 0 else if t ≤ d then x t else 0
    let u' : ℝ → ℝ := fun t ↦
      if t < c then 0
      else if t = c ∨ t = d then (u (T.σ t) - u t) / T.μ t
      else if t < d then T.deltaDeriv x t else 0
    quadFunctional T p q a b u u' =
      (if T.μ c = 0 then -(p c * x c * T.deltaDeriv x c)
        else p c * x c * x (T.σ c) / T.μ c) +
      (if T.μ d = 0 then p d * x d * T.deltaDeriv x d
        else p d * x d * x (T.σ d) / T.μ d) := by
  sorry

/-- **Theorem 4.57** (Jacobi's condition). Let `p > 0`. Then (4.1) is disconjugate on
`[a, σ²(b)]` if and only if `ℱ` is positive definite on `𝒜`. -/
theorem jacobi {p q : ℝ → ℝ} (hyp : SelfAdjointHyp T p q) (hp : ∀ t ∈ T, 0 < p t) {a b : ℝ}
    (ha : a ∈ T) (hb : b ∈ kappa2 T) (hab : a ≤ b) :
    IsDisconjugateOn T p q a (T.σ (T.σ b)) ↔ IsPosDefOn T p q a b := by
  sorry

/-- **Exercise 4.58.** If `p > 0`, then `(p x^Δ)^Δ = 0` is disconjugate on every interval. -/
theorem disconjugate_q_zero {p : ℝ → ℝ} (hyp : SelfAdjointHyp T p 0) (hp : ∀ t ∈ T, 0 < p t)
    (a b : ℝ) : IsDisconjugateOn T p 0 a b := by
  sorry

end BPCh4
