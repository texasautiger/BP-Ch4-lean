/-
Copyright (c) 2026 John M. Davis. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: John M. Davis
-/
import BPCh4.Lagrange
import BPCh4.Riccati

/-!
# Sturm–Liouville eigenvalue problems: basic theory (Bohner & Peterson, §4.5, first part)

We consider the eigenvalue problem (4.51)
`L(x) + λx^σ = 0`, `R_a(x) = R_b(x) = 0`, where `L(x) = x^ΔΔ + q x^σ` (that is, `p = 1`),
`R_a(x) = αx(ρ(a)) + βx^Δ(ρ(a))`, `R_b(x) = γx(b) + δx^Δ(b)`, with
`(α² + β²)(γ² + δ²) ≠ 0`, the normalization (4.53) and the assumption (4.54).

## Main definitions

* `BPCh4.SLProblem T`: the data `q, α, β, γ, δ, a, b` with the standing assumptions.
* `BPCh4.SLProblem.IsEigenvalue`, `BPCh4.SLProblem.IsEigenfunction` (Definition 4.92).
* `BPCh4.SLProblem.inner`, `BPCh4.SLProblem.norm` (Definition 4.93).
* `BPCh4.SLProblem.sol P λ`: the solution `x(·, λ)` of `L(x) + λx^σ = 0`,
  `x(ρ(a)) = β`, `x^Δ(ρ(a)) = -α`; `BPCh4.SLProblem.charFun P λ = A(λ) = R_b(x(·, λ))`.
* `BPCh4.SLProblem.zeroCount P λ = n(λ)`: the number of generalized zeros of `x(·, λ)` in the
  open interval `(ρ(a), b)`.
* `BPCh4.SLProblem.dirichlet P`: the problem (4.52) (`R_b(x) = x(b)`).

## Main statements

* `BPCh4.SLProblem.isEigenvalue_iff` (Theorem 4.95), `BPCh4.SLProblem.IsEigenfunction.eq_smul`
  (eigenvalues are simple), `BPCh4.SLProblem.inner_sigma_eq_zero` (orthogonality).
* `BPCh4.SLProblem.hasDerivAt_sol` (Theorem 4.96), `BPCh4.SLProblem.isolated` (eigenvalues are
  isolated).
* `BPCh4.SLProblem.zeroCount_limsup` (Lemma 4.97).
* `BPCh4.SLProblem.lemma_4_99_i` … `BPCh4.SLProblem.lemma_4_99_vi` (Lemma 4.99).
* `BPCh4.SLProblem.zeroCount_atBot`, `BPCh4.SLProblem.charFun_atBot` (Theorem 4.100).

## Implementation notes

* Several displays are lost in the text extract and were rebuilt: (4.51) and `R_b` from the
  characteristic function `A(λ) = x(b, λ){γ + δ x^Δ(b, λ)/x(b, λ)}` and the eigenvalue count of
  Theorem 4.105; (4.53) as `β - αμ(ρ(a)) > 0` if `β ≠ αμ(ρ(a))`, `α = -1` if
  `β = αμ(ρ(a))`, `δ > 0` if `δ ≠ 0`, `γ = 1` if `δ = 0`.
* Assumption (4.55) is lost. From its use in Theorem 4.96 it makes `x(t, λ)` and `x^Δ(t, λ)`
  differentiable in `λ`. Here this is a theorem (`hasDerivAt_sol`), not an assumption.
* The book writes `n(λ)` as the number of generalized zeros "in the open interval `(a, b)`";
  Example 4.110 (`T = ℤ`, `a = 1`, `b = N`: zeros and sign changes in `(0, N)`) shows that
  `(ρ(a), b)` is meant. A generalized zero lies in `(ρ(a), b)` if it is a zero `t` with
  `ρ(a) < t < b`, or a sign change between `ρ(t)` and `t` with `a ≤ t ≤ b`.
* Counts are in `ℕ∞` (`Set.encard`).
* The equation is required on all of `T` (solutions of the initial value problem are global by
  Theorem 4.5); only its restriction to `[ρ(a), ρ(b)]` enters the problem.
-/

open Set Filter Topology

namespace BPCh4

open TimeScale BPCh3

variable (T : TimeScale)

/-- The data of the Sturm–Liouville problem (4.51) with the standing assumptions. -/
structure SLProblem where
  q : ℝ → ℝ
  α : ℝ
  β : ℝ
  γ : ℝ
  δ : ℝ
  a : ℝ
  b : ℝ
  rdContinuous_q : T.IsRdContinuous q
  a_mem : a ∈ T
  b_mem : b ∈ T.kappa
  a_lt_b : a < b
  nondeg : (α ^ 2 + β ^ 2) * (γ ^ 2 + δ ^ 2) ≠ 0
  /-- (4.53) at `a`. -/
  norm_a : (β ≠ α * T.μ (T.ρ a) → 0 < β - α * T.μ (T.ρ a)) ∧ (β = α * T.μ (T.ρ a) → α = -1)
  /-- (4.53) at `b`. -/
  norm_b : (δ ≠ 0 → 0 < δ) ∧ (δ = 0 → γ = 1)
  /-- (4.54) at `a`. -/
  scattered_a : T.IsRightScattered a → T.IsLeftScattered a
  /-- (4.54) at `b`. -/
  scattered_b : T.IsLeftScattered b → T.IsRightScattered b

namespace SLProblem

variable {T} (P : SLProblem T)

/-- `R_a(x) = αx(ρ(a)) + βx^Δ(ρ(a))`. -/
noncomputable def Ra (x : ℝ → ℝ) : ℝ :=
  P.α * x (T.ρ P.a) + P.β * T.deltaDeriv x (T.ρ P.a)

/-- `R_b(x) = γx(b) + δx^Δ(b)`. -/
noncomputable def Rb (x : ℝ → ℝ) : ℝ :=
  P.γ * x P.b + P.δ * T.deltaDeriv x P.b

/-- `x` is an eigenfunction of (4.51) for `λ`: a nontrivial solution of `L(x) + λx^σ = 0`
with `R_a(x) = R_b(x) = 0`. -/
def IsEigenfunction (lam : ℝ) (x : ℝ → ℝ) : Prop :=
  IsSolution T 1 (fun t ↦ P.q t + lam) 0 x ∧ P.Ra x = 0 ∧ P.Rb x = 0 ∧ ∃ t ∈ T, x t ≠ 0

/-- **Definition 4.92.** `λ ∈ ℝ` is an *eigenvalue* of (4.51) if it has an eigenfunction. -/
def IsEigenvalue (lam : ℝ) : Prop :=
  ∃ x, P.IsEigenfunction lam x

/-- **Definition 4.93.** The inner product `⟨x, y⟩ = ∫_{ρ(a)}^b x(t) y(t) Δt`. -/
noncomputable def inner (x y : ℝ → ℝ) : ℝ :=
  T.deltaIntegral (fun t ↦ x t * y t) (T.ρ P.a) P.b

/-- **Definition 4.93.** The norm `‖x‖ = √⟨x, x⟩`. -/
noncomputable def norm (x : ℝ → ℝ) : ℝ :=
  Real.sqrt (P.inner x x)

theorem rho_a_mem_kappa : T.ρ P.a ∈ T.kappa :=
  T.mem_kappa_of_lt (T.rho_mem P.a_mem) (T.kappa_subset P.b_mem)
    ((T.rho_le P.a).trans_lt P.a_lt_b)

theorem selfAdjointHyp (lam : ℝ) : SelfAdjointHyp T 1 (fun t ↦ P.q t + lam) where
  rdContinuous_p := isRdContinuous_const T 1
  rdContinuous_q := P.rdContinuous_q.add (isRdContinuous_const T lam)
  ne_zero _ _ := one_ne_zero
  rdContinuous_inv_p := by simpa using isRdContinuous_const T (1 : ℝ)

/-- The solution `x(·, λ)` of `L(x) + λx^σ = 0`, `x(ρ(a)) = β`, `x^Δ(ρ(a)) = -α`. -/
noncomputable def sol (lam : ℝ) : ℝ → ℝ :=
  (exists_isSolution (P.selfAdjointHyp lam) (isRdContinuous_const T 0) P.rho_a_mem_kappa
    P.β (-P.α)).choose

theorem sol_spec (lam : ℝ) :
    IsSolution T 1 (fun t ↦ P.q t + lam) 0 (P.sol lam) ∧ P.sol lam (T.ρ P.a) = P.β ∧
      T.deltaDeriv (P.sol lam) (T.ρ P.a) = -P.α :=
  (exists_isSolution (P.selfAdjointHyp lam) (isRdContinuous_const T 0) P.rho_a_mem_kappa
    P.β (-P.α)).choose_spec

/-- The characteristic function `A(λ) = R_b(x(·, λ))`. -/
noncomputable def charFun (lam : ℝ) : ℝ :=
  P.Rb (P.sol lam)

/-- The set of generalized zeros of `x` in the open interval `(ρ(a), b)`. -/
def genZeros (x : ℝ → ℝ) : Set ℝ :=
  {t | t ∈ T ∧ ((T.ρ P.a < t ∧ t < P.b ∧ x t = 0) ∨
    (P.a ≤ t ∧ t ≤ P.b ∧ T.IsLeftScattered t ∧ x (T.ρ t) * x t < 0))}

/-- `n(λ)`: the number of generalized zeros of `x(·, λ)` in `(ρ(a), b)`. -/
noncomputable def zeroCount (lam : ℝ) : ℕ∞ :=
  (P.genZeros (P.sol lam)).encard

/-- The comparison problem (4.52): `L(x) + λx^σ = 0`, `R_a(x) = x(b) = 0`. -/
def dirichlet : SLProblem T :=
  { P with
    γ := 1
    δ := 0
    nondeg := by
      have h := P.nondeg
      have hab : P.α ^ 2 + P.β ^ 2 ≠ 0 := fun h0 ↦ h (by rw [h0, zero_mul])
      simpa using hab
    norm_b := ⟨fun h ↦ absurd rfl h, fun _ ↦ rfl⟩ }

/-- `λ* = -(1 + sup_{t ∈ [ρ(a), b]} q(t))` of Lemma 4.99. -/
noncomputable def lambdaStar : ℝ :=
  -(1 + sSup (P.q '' {t | t ∈ T ∧ T.ρ P.a ≤ t ∧ t ≤ P.b}))

/-- **Theorem 4.95.** `λ` is an eigenvalue of (4.51) if and only if `A(λ) = 0`. -/
theorem isEigenvalue_iff (lam : ℝ) : P.IsEigenvalue lam ↔ P.charFun lam = 0 := by
  sorry

/-- Eigenvalues are simple: every eigenfunction for `λ` is a multiple of `x(·, λ)`. -/
theorem IsEigenfunction.eq_smul {lam : ℝ} {x : ℝ → ℝ} (hx : P.IsEigenfunction lam x) :
    ∃ c : ℝ, c ≠ 0 ∧ ∀ t ∈ T, x t = c * P.sol lam t := by
  sorry

/-- Eigenfunctions for different eigenvalues are orthogonal: `⟨x^σ, y^σ⟩ = 0`. -/
theorem inner_sigma_eq_zero {lam ν : ℝ} (hlamν : lam ≠ ν) {x y : ℝ → ℝ}
    (hx : P.IsEigenfunction lam x)
    (hy : P.IsEigenfunction ν y) : P.inner (fun t ↦ x (T.σ t)) (fun t ↦ y (T.σ t)) = 0 := by
  sorry

/-- **Theorem 4.96.** `x(t, λ)` and `x^Δ(t, λ)` are differentiable in `λ`, and for
`t ∈ [ρ(a), b]`,
`x(t, λ) ∂_λ x^Δ(t, λ) - x^Δ(t, λ) ∂_λ x(t, λ) = -∫_{ρ(a)}^t (x^σ(τ, λ))² Δτ`. -/
theorem hasDerivAt_sol (lam : ℝ) {t : ℝ} (ht : t ∈ T) (hat : T.ρ P.a ≤ t) (htb : t ≤ P.b) :
    ∃ d₀ d₁ : ℝ, HasDerivAt (fun ν ↦ P.sol ν t) d₀ lam ∧
      HasDerivAt (fun ν ↦ T.deltaDeriv (P.sol ν) t) d₁ lam ∧
      P.sol lam t * d₁ - T.deltaDeriv (P.sol lam) t * d₀ =
        -T.deltaIntegral (fun τ ↦ P.sol lam (T.σ τ) ^ 2) (T.ρ P.a) t := by
  sorry

/-- The eigenvalues of (4.51) are isolated. -/
theorem isolated (lam : ℝ) : ∀ᶠ ν in 𝓝[≠] lam, ¬P.IsEigenvalue ν := by
  sorry

/-- **Lemma 4.97.** `limsup_{ν → λ} n(ν) ≤ n(λ) + 1`, and if equality holds, then
`x(b, λ) = 0`. -/
theorem zeroCount_limsup (lam : ℝ) :
    (∀ᶠ ν in 𝓝 lam, P.zeroCount ν ≤ P.zeroCount lam + 1) ∧
      ((∃ᶠ ν in 𝓝 lam, P.zeroCount ν = P.zeroCount lam + 1) → P.sol lam P.b = 0) := by
  sorry

/-- **Lemma 4.99 (i).** Let `λ ≤ λ*` and let `x` be a nontrivial solution of
`L(x) + λx^σ = 0`. If `x` has a generalized zero in `{t₁} ∪ (t₁, σ(t₁))`, i.e.
`x(t₁) x(σ(t₁)) ≤ 0`, then `x^Δ` has none there: `x^Δ(t₁) x^Δ(σ(t₁)) > 0`. -/
theorem lemma_4_99_i {lam : ℝ} (hlam : lam ≤ P.lambdaStar) {x : ℝ → ℝ}
    (hx : IsSolution T 1 (fun t ↦ P.q t + lam) 0 x) (hne : ∃ t ∈ T, x t ≠ 0) {t₁ : ℝ}
    (ht₁ : t₁ ∈ T) (hat : T.ρ P.a ≤ t₁) (htb : t₁ ≤ P.b) (hσ : T.σ t₁ ∈ T.kappa)
    (hz : x t₁ * x (T.σ t₁) ≤ 0) :
    0 < T.deltaDeriv x t₁ * T.deltaDeriv x (T.σ t₁) := by
  sorry

/-- **Lemma 4.99 (ii).** Under the hypotheses of (i), `x x^Δ` has a generalized zero in
`{t₁} ∪ (t₁, σ(t₁))`. -/
theorem lemma_4_99_ii {lam : ℝ} (hlam : lam ≤ P.lambdaStar) {x : ℝ → ℝ}
    (hx : IsSolution T 1 (fun t ↦ P.q t + lam) 0 x) (hne : ∃ t ∈ T, x t ≠ 0) {t₁ : ℝ}
    (ht₁ : t₁ ∈ T) (hat : T.ρ P.a ≤ t₁) (htb : t₁ ≤ P.b) (hσ : T.σ t₁ ∈ T.kappa)
    (hz : x t₁ * x (T.σ t₁) ≤ 0) :
    x t₁ * T.deltaDeriv x t₁ * (x (T.σ t₁) * T.deltaDeriv x (T.σ t₁)) ≤ 0 := by
  sorry

/-- **Lemma 4.99 (iii).** For `λ ≤ λ*` and a nontrivial solution `x`, `x x^Δ` is strictly
increasing on `[ρ(a), b]`. -/
theorem lemma_4_99_iii {lam : ℝ} (hlam : lam ≤ P.lambdaStar) {x : ℝ → ℝ}
    (hx : IsSolution T 1 (fun t ↦ P.q t + lam) 0 x) (hne : ∃ t ∈ T, x t ≠ 0) :
    StrictMonoOn (fun t ↦ x t * T.deltaDeriv x t) {t | t ∈ T ∧ T.ρ P.a ≤ t ∧ t ≤ P.b} := by
  sorry

/-- **Lemma 4.99 (iv).** If `(x x^Δ)(t₂) ≥ 0`, then `x` has no generalized zeros in `(t₂, b]`. -/
theorem lemma_4_99_iv {lam : ℝ} (hlam : lam ≤ P.lambdaStar) {x : ℝ → ℝ}
    (hx : IsSolution T 1 (fun t ↦ P.q t + lam) 0 x) (hne : ∃ t ∈ T, x t ≠ 0) {t₂ : ℝ}
    (ht₂ : t₂ ∈ T) (hat : T.ρ P.a ≤ t₂) (htb : t₂ ≤ P.b) (h : 0 ≤ x t₂ * T.deltaDeriv x t₂) :
    ∀ t ∈ T, t₂ < t → t ≤ P.b → ¬HasGenZeroAt T 1 x t := by
  sorry

/-- **Lemma 4.99 (v).** `[ρ(a), b]` contains at most one generalized zero of `x`. -/
theorem lemma_4_99_v {lam : ℝ} (hlam : lam ≤ P.lambdaStar) {x : ℝ → ℝ}
    (hx : IsSolution T 1 (fun t ↦ P.q t + lam) 0 x) (hne : ∃ t ∈ T, x t ≠ 0) {t₁ t₂ : ℝ}
    (h₁ : IsGenZeroIn T 1 x (T.ρ P.a) P.b t₁) (h₂ : IsGenZeroIn T 1 x (T.ρ P.a) P.b t₂) :
    t₁ = t₂ := by
  sorry

/-- **Lemma 4.99 (vi).** If `λ ≤ λ*` and `n(λ) = 0`, then `n(ν) = 0` for all sufficiently
negative `ν`. -/
theorem lemma_4_99_vi {lam : ℝ} (hlam : lam ≤ P.lambdaStar) (h : P.zeroCount lam = 0) :
    ∀ᶠ ν in atBot, P.zeroCount ν = 0 := by
  sorry

/-- **Theorem 4.100.** `n(λ) = 0` for all sufficiently negative `λ`. -/
theorem zeroCount_atBot : ∀ᶠ lam in atBot, P.zeroCount lam = 0 := by
  sorry

/-- **Theorem 4.100.** `A(λ) → ∞` as `λ → -∞`. -/
theorem charFun_atBot : Tendsto P.charFun atBot atTop := by
  sorry

end SLProblem

end BPCh4
