/-
Copyright (c) 2026 John M. Davis. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: John M. Davis
-/
import BPCh4.Riccati

/-!
# Oscillation criteria (Bohner & Peterson, §4.2, second part)

Throughout, `T` is unbounded above (`sup T = ∞`).

## Main definitions

* `BPCh4.IsGenZeroFrom T p x a t`: `t` is a generalized zero of `x` in `[a, ∞)`.
* `BPCh4.IsOscillatory T p q a` (Definition 4.44, case `sup T = ∞`).

## Main statements

* `BPCh4.wintner` (Theorem 4.45, Wintner's theorem).
* `BPCh4.oscillatory_of_integral_ge` (Theorem 4.46), `BPCh4.integral_lt_of_not_oscillatory`
  (Corollary 4.47), `BPCh4.oscillatory_of_seq` (Corollary 4.50),
  `BPCh4.oscillatory_of_seq_mu` (Theorem 4.51).
* `BPCh4.exists_pos_solution_of_not_oscillatory`: a nonoscillatory equation has a solution
  that is positive on some `[t₀, ∞)`.

## Implementation notes

* Condition (4.23) is lost in the text extract. It is rebuilt from the proof of Theorem 4.46
  and from Corollaries 4.47 and 4.50 as
  `∫_{a₀}^{b₀} q(t) Δt ≥ p(a₀)/μ(a₀) + p(b₀)/μ(b₀)`.
* In Theorem 4.51 the limit (4.28), `lim_{k→∞} ∫_{t₁}^{t_k} q(t) Δt ≥ 1/μ(t₁)`, is stated as a
  lower bound for the lower limit (which allows the limit `+∞`). The book's proof of
  `z(t_k) → 0` treats only the case `z(t_k) ≥ 0`; the case `z(t_k) < 0` is also covered here.
* Definition 4.44 is stated for `sup T = ∞` only, which is the case used in the book.
-/

open Set Filter Topology

namespace BPCh4

open TimeScale BPCh3

variable (T : TimeScale)

/-- `t` is a generalized zero of `x` in `[a, ∞)`. -/
def IsGenZeroFrom (p x : ℝ → ℝ) (a t : ℝ) : Prop :=
  t ∈ T ∧ a ≤ t ∧ (x t = 0 ∨ (a < t ∧ T.IsLeftScattered t ∧ p (T.ρ t) * x (T.ρ t) * x t < 0))

/-- **Definition 4.44** (`sup T = ∞`). (4.1) is *oscillatory* on `[a, ∞)` if every nontrivial
solution has infinitely many generalized zeros in `[a, ∞)`. -/
def IsOscillatory (p q : ℝ → ℝ) (a : ℝ) : Prop :=
  ∀ x, IsSolution T p q 0 x → (∃ t ∈ T, x t ≠ 0) → {t | IsGenZeroFrom T p x a t}.Infinite

variable {T}

/-- If (4.1) is not oscillatory on `[a, ∞)` and `p > 0`, it has a solution that is positive on
`[t₀, ∞)` for some `t₀ ≥ a`. -/
theorem exists_pos_solution_of_not_oscillatory {p q : ℝ → ℝ} (hyp : SelfAdjointHyp T p q)
    (hp : ∀ t ∈ T, 0 < p t) (hT : ∀ t, ∃ s ∈ T, t < s) {a : ℝ} (ha : a ∈ T)
    (h : ¬IsOscillatory T p q a) :
    ∃ x t₀, IsSolution T p q 0 x ∧ t₀ ∈ T ∧ a ≤ t₀ ∧ ∀ t ∈ T, t₀ ≤ t → 0 < x t := by
  sorry

/-- **Theorem 4.45** (Wintner's theorem). Let `sup T = ∞`, `a ∈ T`, `μ(t) ≥ K > 0` and
`0 < p(t) ≤ M` on `[a, ∞)`, and `∫_a^∞ q(t) Δt = ∞`. Then (4.1) is oscillatory on `[a, ∞)`. -/
theorem wintner {p q : ℝ → ℝ} (hyp : SelfAdjointHyp T p q) (hT : ∀ t, ∃ s ∈ T, t < s) {a : ℝ}
    (ha : a ∈ T) {K M : ℝ} (hK : 0 < K) (hμ : ∀ t ∈ T, a ≤ t → K ≤ T.μ t)
    (hp : ∀ t ∈ T, 0 < p t) (hpM : ∀ t ∈ T, a ≤ t → p t ≤ M)
    (hq : ∀ C : ℝ, ∃ t₁ ∈ T, ∀ t ∈ T, t₁ ≤ t → C ≤ T.deltaIntegral q a t) :
    IsOscillatory T p q a := by
  sorry

/-- **Theorem 4.46.** Let `sup T = ∞`, `p > 0`, `a ∈ T`. Suppose that for each `t₀ ≥ a` there
are `a₀ ≥ t₀` and `b₀ > a₀` in `T`, both right-scattered, with (4.23)
`∫_{a₀}^{b₀} q(t) Δt ≥ p(a₀)/μ(a₀) + p(b₀)/μ(b₀)`. Then (4.1) is oscillatory on `[a, ∞)`. -/
theorem oscillatory_of_integral_ge {p q : ℝ → ℝ} (hyp : SelfAdjointHyp T p q)
    (hT : ∀ t, ∃ s ∈ T, t < s) (hp : ∀ t ∈ T, 0 < p t) {a : ℝ} (ha : a ∈ T)
    (h : ∀ t₀ ∈ T, a ≤ t₀ → ∃ a₀ ∈ T, ∃ b₀ ∈ T, t₀ ≤ a₀ ∧ a₀ < b₀ ∧ 0 < T.μ a₀ ∧ 0 < T.μ b₀ ∧
      p a₀ / T.μ a₀ + p b₀ / T.μ b₀ ≤ T.deltaIntegral q a₀ b₀) :
    IsOscillatory T p q a := by
  sorry

/-- **Corollary 4.47.** Let `a ∈ T`, `p > 0`, `sup T = ∞`. If (4.1) is nonoscillatory on
`[a, ∞)`, there is `t₀ ≥ a` such that `∫_{a₀}^{b₀} q(t) Δt < p(a₀)/μ(a₀) + p(b₀)/μ(b₀)` for all
right-scattered `t₀ ≤ a₀ < b₀`. -/
theorem integral_lt_of_not_oscillatory {p q : ℝ → ℝ} (hyp : SelfAdjointHyp T p q)
    (hT : ∀ t, ∃ s ∈ T, t < s) (hp : ∀ t ∈ T, 0 < p t) {a : ℝ} (ha : a ∈ T)
    (h : ¬IsOscillatory T p q a) :
    ∃ t₀ ∈ T, a ≤ t₀ ∧ ∀ a₀ ∈ T, ∀ b₀ ∈ T, t₀ ≤ a₀ → a₀ < b₀ → 0 < T.μ a₀ → 0 < T.μ b₀ →
      T.deltaIntegral q a₀ b₀ < p a₀ / T.μ a₀ + p b₀ / T.μ b₀ := by
  sorry

/-- **Corollary 4.50.** Let `p > 0` and let `(t_k)` be a strictly increasing sequence in `T` with
`t_k → ∞`, `μ(t_k) ≥ K > 0` and `0 < p(t_k) ≤ M`. If (4.27) `∫_{t₁}^{t_k} q(t) Δt → ∞`, then
(4.1) is oscillatory on `[t₁, ∞)`. -/
theorem oscillatory_of_seq {p q : ℝ → ℝ} (hyp : SelfAdjointHyp T p q)
    (hT : ∀ t, ∃ s ∈ T, t < s) (hp : ∀ t ∈ T, 0 < p t) {τ : ℕ → ℝ} (hτT : ∀ k, τ k ∈ T)
    (hτ : StrictMono τ) (hτ_top : Tendsto τ atTop atTop) {K M : ℝ} (hK : 0 < K)
    (hμ : ∀ k, K ≤ T.μ (τ k)) (hpM : ∀ k, p (τ k) ≤ M)
    (hq : Tendsto (fun k ↦ T.deltaIntegral q (τ 0) (τ k)) atTop atTop) :
    IsOscillatory T p q (τ 0) := by
  sorry

/-- **Theorem 4.51.** Let `a ∈ T`, `sup T = ∞`. Suppose that for every `t₀ ≥ a` there is a
strictly increasing sequence `(t_k)` in `[t₀, ∞)` with `t_k → ∞`, `0 < K₁ ≤ μ(t_k) ≤ K₂`, and
(4.28) `lim_{k→∞} ∫_{t₁}^{t_k} q(t) Δt ≥ 1/μ(t₁)`. Then (4.26) `x^ΔΔ + q x^σ = 0` is
oscillatory on `[a, ∞)`. -/
theorem oscillatory_of_seq_mu {q : ℝ → ℝ} (hq : T.IsRdContinuous q) (hT : ∀ t, ∃ s ∈ T, t < s)
    {a : ℝ} (ha : a ∈ T)
    (h : ∀ t₀ ∈ T, a ≤ t₀ → ∃ (τ : ℕ → ℝ) (K₁ K₂ : ℝ), (∀ k, τ k ∈ T) ∧ t₀ ≤ τ 0 ∧
      StrictMono τ ∧ Tendsto τ atTop atTop ∧ 0 < K₁ ∧ (∀ k, K₁ ≤ T.μ (τ k) ∧ T.μ (τ k) ≤ K₂) ∧
      ∀ ε > 0, ∀ᶠ k in atTop, 1 / T.μ (τ 0) - ε ≤ T.deltaIntegral q (τ 0) (τ k)) :
    IsOscillatory T 1 q a := by
  sorry

end BPCh4
