/-
Copyright (c) 2026 John M. Davis. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: John M. Davis
-/
import BPCh4.BVP
import BPCh4.Prufer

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

/-- The left end point of the open interval in which generalized zeros are counted: `ρ(a)`, or
`a` if `β = αμ(ρ(a))`. In the latter case `R_a(x) = αx(a)`, so `x(a, λ) = 0` for all `λ`, and
this zero is a boundary condition, not an oscillation. -/
noncomputable def left : ℝ :=
  open scoped Classical in if P.β = P.α * T.μ (T.ρ P.a) then P.a else T.ρ P.a

/-- The set of generalized zeros of `x` in the open interval `(ρ(a), b)` (in `(a, b)` if
`β = αμ(ρ(a))`). -/
def genZeros (x : ℝ → ℝ) : Set ℝ :=
  {t | t ∈ T ∧ ((P.left < t ∧ t < P.b ∧ x t = 0) ∨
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

theorem ab_ne_zero : P.α ^ 2 + P.β ^ 2 ≠ 0 := fun h ↦ P.nondeg (by rw [h, zero_mul])

theorem cd_ne_zero : P.γ ^ 2 + P.δ ^ 2 ≠ 0 := fun h ↦ P.nondeg (by rw [h, mul_zero])

theorem b_mem_T : P.b ∈ T := T.kappa_subset P.b_mem

theorem rho_a_mem : T.ρ P.a ∈ T := T.rho_mem P.a_mem

theorem rho_a_le_a : T.ρ P.a ≤ P.a := T.rho_le P.a

theorem rho_a_lt_b : T.ρ P.a < P.b := P.rho_a_le_a.trans_lt P.a_lt_b

theorem mem_kappa_of_le_b {t : ℝ} (ht : t ∈ T) (htb : t ≤ P.b) : t ∈ T.kappa :=
  mem_kappa_of_le ht P.b_mem htb

theorem mem_kappa2_of_lt_b {t : ℝ} (ht : t ∈ T) (htb : t < P.b) : t ∈ kappa2 T :=
  mem_kappa2_of_lt ht P.b_mem htb

theorem sol_isSolution (lam : ℝ) : IsSolution T 1 (fun t ↦ P.q t + lam) 0 (P.sol lam) :=
  (P.sol_spec lam).1

theorem sol_rho_a (lam : ℝ) : P.sol lam (T.ρ P.a) = P.β := (P.sol_spec lam).2.1

theorem deltaDeriv_sol_rho_a (lam : ℝ) : T.deltaDeriv (P.sol lam) (T.ρ P.a) = -P.α :=
  (P.sol_spec lam).2.2

/-- `x(·, λ)` is nontrivial. -/
theorem sol_ne_zero (lam : ℝ) : ∃ t ∈ T, P.sol lam t ≠ 0 := by
  by_contra h
  push Not at h
  have h0 := h _ P.rho_a_mem
  have h1 := deltaDeriv_eq_zero_of_eq_zero h P.rho_a_mem_kappa
  rw [P.sol_rho_a] at h0
  rw [P.deltaDeriv_sol_rho_a, neg_eq_zero] at h1
  exact P.ab_ne_zero (by rw [h0, h1]; ring)

/-- Two vectors orthogonal to a nonzero `(α, β)` are parallel. -/
theorem wronskian_eq_zero_of_bc {α β x x' y y' : ℝ} (hab : α ^ 2 + β ^ 2 ≠ 0)
    (hx : α * x + β * x' = 0) (hy : α * y + β * y' = 0) : x * y' - x' * y = 0 := by
  have h : (α ^ 2 + β ^ 2) * (x * y' - x' * y) = 0 := by
    linear_combination (α * y' - β * y) * hx - (α * x' - β * x) * hy
  exact (mul_eq_zero.mp h).resolve_left hab

/-- Eigenvalues are simple: every eigenfunction for `λ` is a multiple of `x(·, λ)`. -/
theorem IsEigenfunction.eq_smul {lam : ℝ} {x : ℝ → ℝ} (hx : P.IsEigenfunction lam x) :
    ∃ c : ℝ, c ≠ 0 ∧ ∀ t ∈ T, x t = c * P.sol lam t := by
  obtain ⟨hxs, hRa, -, hne⟩ := hx
  have hab := P.ab_ne_zero
  obtain ⟨c, hc⟩ : ∃ c, c = (P.β * x (T.ρ P.a) - P.α * T.deltaDeriv x (T.ρ P.a)) /
      (P.α ^ 2 + P.β ^ 2) := ⟨_, rfl⟩
  have hRa' : P.α * x (T.ρ P.a) + P.β * T.deltaDeriv x (T.ρ P.a) = 0 := hRa
  have hsc := (P.sol_isSolution lam).linear_comb (P.sol_isSolution lam) c 0
  have heq := hxs.eq_of_initial (P.selfAdjointHyp lam) hsc P.rho_a_mem_kappa
    (by
      simp only [P.sol_rho_a]
      rw [hc]
      field_simp
      linear_combination P.α * hRa')
    (by
      rw [deltaDeriv_eq_comb (P.sol_isSolution lam).1 (P.sol_isSolution lam).1
        P.rho_a_mem_kappa (fun s _ ↦ rfl), P.deltaDeriv_sol_rho_a]
      rw [hc]
      field_simp
      linear_combination P.β * hRa')
  refine ⟨c, fun hc0 ↦ ?_, fun t ht ↦ by rw [heq t ht]; ring⟩
  obtain ⟨t, ht, hxt⟩ := hne
  exact hxt (by rw [heq t ht, hc0]; ring)

/-- **Theorem 4.95.** `λ` is an eigenvalue of (4.51) if and only if `A(λ) = 0`. -/
theorem isEigenvalue_iff (lam : ℝ) : P.IsEigenvalue lam ↔ P.charFun lam = 0 := by
  constructor
  · rintro ⟨x, hx⟩
    obtain ⟨c, hc, hxc⟩ := IsEigenfunction.eq_smul P hx
    have hRb : P.Rb x = c * P.charFun lam := by
      have hd := deltaDeriv_eq_comb (z := x) (P.sol_isSolution lam).1 (P.sol_isSolution lam).1
        P.b_mem (c := c) (d := 0) (fun s hs ↦ by rw [hxc s hs]; ring)
      simp only [Rb, charFun, hd, hxc _ P.b_mem_T]
      ring
    rw [hx.2.2.1] at hRb
    exact ((mul_eq_zero.mp hRb.symm).resolve_left hc)
  · intro h
    refine ⟨P.sol lam, P.sol_isSolution lam, ?_, h, P.sol_ne_zero lam⟩
    simp only [Ra, P.sol_rho_a, P.deltaDeriv_sol_rho_a]
    ring

/-- `L(x) = -λ x^σ` for a solution of `L(x) + λx^σ = 0`. -/
theorem L_eq_of_isSolution {lam : ℝ} {x : ℝ → ℝ} (hx : IsSolution T 1 (fun t ↦ P.q t + lam) 0 x)
    {t : ℝ} (ht : t ∈ kappa2 T) : L T 1 P.q x t = -(lam * x (T.σ t)) := by
  have h := hx.2 t ht
  simp only [L, Pi.zero_apply] at h ⊢
  linear_combination h

/-- Eigenfunctions for different eigenvalues are orthogonal: `⟨x^σ, y^σ⟩ = 0`. -/
theorem inner_sigma_eq_zero {lam ν : ℝ} (hlamν : lam ≠ ν) {x y : ℝ → ℝ}
    (hx : P.IsEigenfunction lam x)
    (hy : P.IsEigenfunction ν y) : P.inner (fun t ↦ x (T.σ t)) (fun t ↦ y (T.σ t)) = 0 := by
  have hyp0 : SelfAdjointHyp T 1 P.q :=
    { rdContinuous_p := isRdContinuous_const T 1
      rdContinuous_q := P.rdContinuous_q
      ne_zero := fun _ _ ↦ one_ne_zero
      rdContinuous_inv_p := by simpa using isRdContinuous_const T (1 : ℝ) }
  have hG := green_identity hyp0 hx.1.1 hy.1.1 P.rho_a_mem P.b_mem P.rho_a_lt_b.le
    (fun t ht _ htb ↦ P.mem_kappa2_of_lt_b ht htb)
  have hWa : lagrangeBracket T 1 x y (T.ρ P.a) = 0 := by
    simp only [lagrangeBracket, wronskian, Pi.one_apply, one_mul]
    exact wronskian_eq_zero_of_bc P.ab_ne_zero hx.2.1 hy.2.1
  have hWb : lagrangeBracket T 1 x y P.b = 0 := by
    simp only [lagrangeBracket, wronskian, Pi.one_apply, one_mul]
    exact wronskian_eq_zero_of_bc P.cd_ne_zero hx.2.2.1 hy.2.2.1
  rw [hWa, hWb, sub_zero,
    deltaIntegral_congr_Ico P.rho_a_lt_b.le (g := fun t ↦ (lam - ν) * (x (T.σ t) * y (T.σ t)))
      (fun t ht _ htb ↦ by
        have ht2 := P.mem_kappa2_of_lt_b ht htb
        simp only [P.L_eq_of_isSolution hx.1 ht2, P.L_eq_of_isSolution hy.1 ht2]
        ring),
    deltaIntegral_const_mul] at hG
  exact (mul_eq_zero.mp hG).resolve_left (sub_ne_zero.mpr hlamν)

/-! ### Dependence on `λ` -/

theorem isRdContinuous_sigma {x : ℝ → ℝ} (hx : ContinuousOn x (T : Set ℝ)) :
    T.IsRdContinuous (fun t ↦ x (T.σ t)) :=
  (IsRdContinuous.of_continuousOn hx).sigmaComp

theorem sol_continuousOn (lam : ℝ) : ContinuousOn (P.sol lam) (T : Set ℝ) :=
  (P.sol_isSolution lam).1.continuousOn

/-- `x(·, ν)` solves `L(x) + λx^σ = (λ - ν)x^σ`. -/
theorem sol_isSolution_shift (lam ν : ℝ) :
    IsSolution T 1 (fun t ↦ P.q t + lam) (fun s ↦ (lam - ν) * P.sol ν (T.σ s)) (P.sol ν) := by
  refine ⟨(P.sol_isSolution ν).1, fun t ht ↦ ?_⟩
  have h := (P.sol_isSolution ν).2 t ht
  simp only [L, Pi.zero_apply] at h ⊢
  linear_combination h

/-- Variation of constants for `x(·, ν) - x(·, λ)`, in terms of solutions `u`, `v` of
`L(x) + λx^σ = 0` with `W(u, v) = 1`. -/
theorem sol_sub_eq (lam ν : ℝ) {u v : ℝ → ℝ} (hu : IsSolution T 1 (fun t ↦ P.q t + lam) 0 u)
    (hv : IsSolution T 1 (fun t ↦ P.q t + lam) 0 v)
    (hC : ∀ s ∈ T.kappa, (1 : ℝ → ℝ) s * wronskian T u v s = (1 : ℝ → ℝ) (T.ρ P.a)) :
    (∀ t ∈ T, P.sol ν t - P.sol lam t = (lam - ν) *
      (v t * T.deltaIntegral (fun s ↦ u (T.σ s) * P.sol ν (T.σ s)) (T.ρ P.a) t -
        u t * T.deltaIntegral (fun s ↦ v (T.σ s) * P.sol ν (T.σ s)) (T.ρ P.a) t)) ∧
    ∀ t ∈ T.kappa, T.deltaDeriv (P.sol ν) t - T.deltaDeriv (P.sol lam) t = (lam - ν) *
      (T.deltaDeriv v t * T.deltaIntegral (fun s ↦ u (T.σ s) * P.sol ν (T.σ s)) (T.ρ P.a) t -
        T.deltaDeriv u t * T.deltaIntegral (fun s ↦ v (T.σ s) * P.sol ν (T.σ s)) (T.ρ P.a) t) := by
  have hr := P.rho_a_mem_kappa
  obtain ⟨f, hf⟩ : ∃ f : ℝ → ℝ, f = fun s ↦ (lam - ν) * P.sol ν (T.σ s) := ⟨_, rfl⟩
  have hfr : T.IsRdContinuous f := by
    rw [hf]
    exact (isRdContinuous_const T _).mul (isRdContinuous_sigma (P.sol_continuousOn ν))
  have hz : IsSolution T 1 (fun t ↦ P.q t + lam) f (fun s ↦ P.sol ν s - P.sol lam s) := by
    have h := (P.sol_isSolution_shift lam ν).sub (P.sol_isSolution lam)
    rw [sub_zero] at h
    rwa [hf]
  obtain ⟨hX, hXd⟩ := isSolution_voc (P.selfAdjointHyp lam) hfr hr hu hv hC
  have hI : ∀ w : ℝ → ℝ, ∀ t, T.deltaIntegral (fun s ↦ w (T.σ s) * f s *
      ((1 : ℝ → ℝ) (T.ρ P.a))⁻¹) (T.ρ P.a) t =
      (lam - ν) * T.deltaIntegral (fun s ↦ w (T.σ s) * P.sol ν (T.σ s)) (T.ρ P.a) t := by
    intro w t
    rw [← deltaIntegral_const_mul]
    congr 1
    funext s
    simp only [hf, Pi.one_apply, inv_one, mul_one]
    ring
  simp only [hI] at hX hXd
  have hd0 : T.deltaDeriv (fun s ↦ P.sol ν s - P.sol lam s) (T.ρ P.a) =
      T.deltaDeriv (P.sol ν) (T.ρ P.a) - T.deltaDeriv (P.sol lam) (T.ρ P.a) := by
    rw [deltaDeriv_eq_comb (P.sol_isSolution ν).1 (P.sol_isSolution lam).1 hr
      (c := 1) (d := -1) (fun s _ ↦ by ring)]
    ring
  have heq := hz.eq_of_initial (P.selfAdjointHyp lam) hX hr
    (by simp only [P.sol_rho_a, T.deltaIntegral_self]; ring)
    (by
      rw [hd0, P.deltaDeriv_sol_rho_a, P.deltaDeriv_sol_rho_a, (hXd _ hr).deltaDeriv_eq hr]
      simp only [T.deltaIntegral_self]
      ring)
  refine ⟨fun t ht ↦ by rw [heq t ht]; ring, fun t ht ↦ ?_⟩
  have h1 := ((hXd t ht).congr (T.kappa_subset ht) (fun s hs ↦ (heq s hs).symm)).deltaDeriv_eq ht
  rw [deltaDeriv_eq_comb (P.sol_isSolution ν).1 (P.sol_isSolution lam).1 ht
    (c := 1) (d := -1) (fun s _ ↦ by ring)] at h1
  linear_combination h1

theorem isCompact_Icc_T (c d : ℝ) : IsCompact ((T : Set ℝ) ∩ Icc c d) :=
  isCompact_Icc.inter_left T.isClosed

/-- A bound for a function continuous on `T` over `T ∩ [c, d]`. -/
theorem exists_bound {x : ℝ → ℝ} {c d : ℝ} (hx : ContinuousOn x ((T : Set ℝ) ∩ Icc c d)) :
    ∃ K, 0 ≤ K ∧ ∀ t ∈ T, c ≤ t → t ≤ d → |x t| ≤ K := by
  obtain ⟨K, hK⟩ := (isCompact_Icc_T c d).exists_bound_of_continuousOn hx
  exact ⟨|K|, abs_nonneg _, fun t ht hct htd ↦ (Real.norm_eq_abs _ ▸ hK t ⟨ht, hct, htd⟩).trans
    (le_abs_self K)⟩

theorem continuousOn_deltaDeriv_Icc {x : ℝ → ℝ} (hx : IsInD T 1 x) :
    ContinuousOn (T.deltaDeriv x) ((T : Set ℝ) ∩ Icc (T.ρ P.a) P.b) := by
  refine (hx.continuousOn_quasiDeriv.mono fun t (ht : t ∈ (T : Set ℝ) ∩ Icc (T.ρ P.a) P.b) ↦
    P.mem_kappa_of_le_b ht.1 ht.2.2).congr ?_
  intro t _
  simp [quasiDeriv]

/-- `x(·, ν)` and `x^Δ(·, ν)` depend Lipschitz continuously on `ν`, uniformly on
`[ρ(a), b]`. -/
theorem sol_lipschitz (lam : ℝ) : ∃ C δ : ℝ, 0 < δ ∧ ∀ ν, |ν - lam| ≤ δ →
    ∀ t ∈ T, T.ρ P.a ≤ t → t ≤ P.b →
      |P.sol ν t - P.sol lam t| ≤ C * |ν - lam| ∧
        |T.deltaDeriv (P.sol ν) t - T.deltaDeriv (P.sol lam) t| ≤ C * |ν - lam| := by
  set r := T.ρ P.a with hr
  have hrb := P.rho_a_lt_b
  obtain ⟨u, v, hu, hv, -, -, -, -, hC⟩ :=
    exists_fundamental (P.selfAdjointHyp lam) P.rho_a_mem_kappa
  have hS : ∀ {x : ℝ → ℝ}, ContinuousOn x (T : Set ℝ) →
      ContinuousOn x ((T : Set ℝ) ∩ Icc r P.b) := fun h ↦ h.mono inter_subset_left
  obtain ⟨K₁, hK₁, hu'⟩ := exists_bound (hS hu.1.continuousOn)
  obtain ⟨K₂, hK₂, hv'⟩ := exists_bound (hS hv.1.continuousOn)
  obtain ⟨K₃, hK₃, hud⟩ := exists_bound (P.continuousOn_deltaDeriv_Icc hu.1)
  obtain ⟨K₄, hK₄, hvd⟩ := exists_bound (P.continuousOn_deltaDeriv_Icc hv.1)
  obtain ⟨A, hA, hxA⟩ := exists_bound (hS (P.sol_continuousOn lam))
  set K := K₁ + K₂ + K₃ + K₄ with hK
  set M := 2 * K ^ 2 * (P.b - r) with hM
  have hM0 : 0 ≤ M := by
    have : 0 ≤ P.b - r := by linarith
    positivity
  refine ⟨2 * M * A, 1 / (2 * (M + 1)), by positivity, fun ν hν t ht hrt htb ↦ ?_⟩
  obtain ⟨hz, hzd⟩ := P.sol_sub_eq lam ν hu hv hC
  -- the maximum `D` of `|x(·, ν) - x(·, λ)|` on `[ρ(a), b]`
  obtain ⟨s₀, hs₀, hmax⟩ := (isCompact_Icc_T r P.b).exists_isMaxOn
    ⟨r, P.rho_a_mem, le_rfl, hrb.le⟩
    (((hS (P.sol_continuousOn ν)).sub (hS (P.sol_continuousOn lam))).abs)
  set D := |P.sol ν s₀ - P.sol lam s₀| with hD
  have hDle : ∀ s ∈ T, r ≤ s → s ≤ P.b → |P.sol ν s - P.sol lam s| ≤ D :=
    fun s hs hrs hsb ↦ hmax ⟨hs, hrs, hsb⟩
  have hD0 : 0 ≤ D := abs_nonneg _
  -- bounds for the integrals
  have hIb : ∀ w : ℝ → ℝ, (∀ s ∈ T, r ≤ s → s ≤ P.b → |w s| ≤ K) → ∀ t ∈ T, r ≤ t → t ≤ P.b →
      |T.deltaIntegral (fun s ↦ w (T.σ s) * P.sol ν (T.σ s)) r t| ≤ K * (A + D) * (P.b - r) := by
    intro w hw t ht hrt htb
    have h := T.norm_deltaIntegral_le_of_norm_le (f := fun s ↦ w (T.σ s) * P.sol ν (T.σ s))
      (M := K * (A + D)) P.rho_a_mem ht hrt (fun s hs ↦ by
        have hσ := T.sigma_mem hs.1
        have hrσ : r ≤ T.σ s := hs.2.1.trans (T.le_sigma s)
        have hσb : T.σ s ≤ P.b := (T.sigma_le_of_lt ht hs.2.2).trans htb
        rw [Real.norm_eq_abs, abs_mul]
        have h1 := hw _ hσ hrσ hσb
        have h2 : |P.sol ν (T.σ s)| ≤ A + D := by
          have := hDle _ hσ hrσ hσb
          have := hxA _ hσ hrσ hσb
          calc |P.sol ν (T.σ s)| = |P.sol lam (T.σ s) + (P.sol ν (T.σ s) - P.sol lam (T.σ s))| := by
                ring_nf
            _ ≤ _ := (abs_add_le _ _).trans (by linarith)
        exact mul_le_mul h1 h2 (abs_nonneg _) (by linarith))
    rw [Real.norm_eq_abs] at h
    refine h.trans (mul_le_mul_of_nonneg_left (by linarith) (by positivity))
  have hKu : ∀ s ∈ T, r ≤ s → s ≤ P.b → |u s| ≤ K := fun s hs h1 h2 ↦ (hu' s hs h1 h2).trans
    (by linarith)
  have hKv : ∀ s ∈ T, r ≤ s → s ≤ P.b → |v s| ≤ K := fun s hs h1 h2 ↦ (hv' s hs h1 h2).trans
    (by linarith)
  have key : ∀ (p₁ p₂ : ℝ), |p₁| ≤ K → |p₂| ≤ K → ∀ t ∈ T, r ≤ t → t ≤ P.b →
      |(lam - ν) * (p₁ * T.deltaIntegral (fun s ↦ u (T.σ s) * P.sol ν (T.σ s)) r t -
        p₂ * T.deltaIntegral (fun s ↦ v (T.σ s) * P.sol ν (T.σ s)) r t)| ≤
        |ν - lam| * (M * (A + D)) := by
    intro p₁ p₂ h₁ h₂ t ht hrt htb
    have i₁ := hIb u hKu t ht hrt htb
    have i₂ := hIb v hKv t ht hrt htb
    rw [abs_mul, abs_sub_comm]
    refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
    refine (abs_sub _ _).trans ?_
    rw [abs_mul, abs_mul]
    have e1 := mul_le_mul h₁ i₁ (abs_nonneg _) (by positivity)
    have e2 := mul_le_mul h₂ i₂ (abs_nonneg _) (by positivity)
    have : K * (K * (A + D) * (P.b - r)) + K * (K * (A + D) * (P.b - r)) = M * (A + D) := by
      rw [hM]; ring
    linarith
  have hzb : ∀ s ∈ T, r ≤ s → s ≤ P.b → |P.sol ν s - P.sol lam s| ≤ |ν - lam| * (M * (A + D)) :=
    fun s hs h1 h2 ↦ by
      rw [hz s hs]
      exact key _ _ (hv' s hs h1 h2 |>.trans (by linarith)) (hu' s hs h1 h2 |>.trans (by linarith))
        s hs h1 h2
  -- `D ≤ 2 |ν - λ| M A`
  have hνM : |ν - lam| * M ≤ 1 / 2 := by
    have h1 : |ν - lam| * (M + 1) ≤ 1 / 2 := by
      rw [le_div_iff₀ (by positivity : (0 : ℝ) < 2 * (M + 1))] at hν
      linarith
    nlinarith [abs_nonneg (ν - lam)]
  have hDb : D ≤ 2 * |ν - lam| * M * A := by
    have := hzb s₀ hs₀.1 hs₀.2.1 hs₀.2.2
    rw [← hD] at this
    nlinarith [abs_nonneg (ν - lam)]
  have hAD : |ν - lam| * (M * (A + D)) ≤ 2 * M * A * |ν - lam| := by
    have : |ν - lam| * M * D ≤ |ν - lam| * M * A := by
      calc |ν - lam| * M * D ≤ |ν - lam| * M * (2 * |ν - lam| * M * A) :=
            mul_le_mul_of_nonneg_left hDb (by positivity)
        _ = 2 * (|ν - lam| * M) * (|ν - lam| * M) * A := by ring
        _ ≤ 2 * (|ν - lam| * M) * (1 / 2) * A := by gcongr
        _ = |ν - lam| * M * A := by ring
    nlinarith
  refine ⟨(hzb t ht hrt htb).trans hAD, ?_⟩
  have htk := P.mem_kappa_of_le_b ht htb
  rw [hzd t htk]
  exact (key _ _ ((hvd t ht hrt htb).trans (by linarith)) ((hud t ht hrt htb).trans (by linarith))
    t ht hrt htb).trans hAD

/-- `∫_{ρ(a)}^t w^σ x^σ(·, ν) Δs` is continuous in `ν`. -/
theorem integral_sol_continuousAt (lam : ℝ) {w : ℝ → ℝ} (hw : ContinuousOn w (T : Set ℝ))
    {t : ℝ} (ht : t ∈ T) (hrt : T.ρ P.a ≤ t) (htb : t ≤ P.b) :
    ContinuousAt (fun ν ↦ T.deltaIntegral (fun s ↦ w (T.σ s) * P.sol ν (T.σ s)) (T.ρ P.a) t)
      lam := by
  obtain ⟨C, δ, hδ, hC⟩ := P.sol_lipschitz lam
  obtain ⟨K, hK0, hK⟩ := exists_bound (hw.mono inter_subset_left :
    ContinuousOn w ((T : Set ℝ) ∩ Icc (T.ρ P.a) P.b))
  rw [Metric.continuousAt_iff]
  intro ε hε
  have hrb := P.rho_a_lt_b
  obtain ⟨B, hB⟩ : ∃ B, B = K * |C| * (P.b - T.ρ P.a) + 1 := ⟨_, rfl⟩
  have hB0 : 0 < B := by
    rw [hB]
    have : 0 ≤ P.b - T.ρ P.a := by linarith
    positivity
  refine ⟨min δ (ε / B), lt_min hδ (div_pos hε hB0), fun {ν} hν ↦ ?_⟩
  rw [Real.dist_eq] at hν ⊢
  have hν1 : |ν - lam| ≤ δ := (hν.trans_le (min_le_left _ _)).le
  have hν2 : |ν - lam| < ε / B := hν.trans_le (min_le_right _ _)
  rw [← T.deltaIntegral_sub ((isRdContinuous_sigma hw).mul
    (isRdContinuous_sigma (P.sol_continuousOn ν))) ((isRdContinuous_sigma hw).mul
    (isRdContinuous_sigma (P.sol_continuousOn lam))) P.rho_a_mem ht]
  have h := T.norm_deltaIntegral_le_of_norm_le
    (f := fun s ↦ w (T.σ s) * P.sol ν (T.σ s) - w (T.σ s) * P.sol lam (T.σ s))
    (M := K * (|C| * |ν - lam|)) P.rho_a_mem ht hrt (fun s hs ↦ by
      have hσ := T.sigma_mem hs.1
      have hrσ : T.ρ P.a ≤ T.σ s := hs.2.1.trans (T.le_sigma s)
      have hσb : T.σ s ≤ P.b := (T.sigma_le_of_lt ht hs.2.2).trans htb
      rw [Real.norm_eq_abs, ← mul_sub, abs_mul]
      refine mul_le_mul (hK _ hσ hrσ hσb) (((hC ν hν1 _ hσ hrσ hσb).1).trans ?_)
        (abs_nonneg _) hK0
      exact mul_le_mul_of_nonneg_right (le_abs_self C) (abs_nonneg _))
  rw [Real.norm_eq_abs] at h
  refine h.trans_lt ?_
  have h1 : K * (|C| * |ν - lam|) * (t - T.ρ P.a) ≤ (B - 1) * |ν - lam| := by
    rw [hB]
    have : t - T.ρ P.a ≤ P.b - T.ρ P.a := by linarith
    have : 0 ≤ t - T.ρ P.a := by linarith
    have : 0 ≤ K * |C| * |ν - lam| := by positivity
    nlinarith
  have h2 : B * |ν - lam| < ε := by
    rw [lt_div_iff₀ hB0] at hν2
    linarith
  nlinarith [abs_nonneg (ν - lam)]

/-- **Theorem 4.96.** `x(t, λ)` and `x^Δ(t, λ)` are differentiable in `λ`, and for
`t ∈ [ρ(a), b]`,
`x(t, λ) ∂_λ x^Δ(t, λ) - x^Δ(t, λ) ∂_λ x(t, λ) = -∫_{ρ(a)}^t (x^σ(τ, λ))² Δτ`. -/
theorem hasDerivAt_sol (lam : ℝ) {t : ℝ} (ht : t ∈ T) (hat : T.ρ P.a ≤ t) (htb : t ≤ P.b) :
    ∃ d₀ d₁ : ℝ, HasDerivAt (fun ν ↦ P.sol ν t) d₀ lam ∧
      HasDerivAt (fun ν ↦ T.deltaDeriv (P.sol ν) t) d₁ lam ∧
      P.sol lam t * d₁ - T.deltaDeriv (P.sol lam) t * d₀ =
        -T.deltaIntegral (fun τ ↦ P.sol lam (T.σ τ) ^ 2) (T.ρ P.a) t := by
  obtain ⟨u, v, hu, hv, hu0, hu1, hv0, hv1, hC⟩ :=
    exists_fundamental (P.selfAdjointHyp lam) P.rho_a_mem_kappa
  have htk := P.mem_kappa_of_le_b ht htb
  obtain ⟨Iu, hIu⟩ : ∃ Iu : ℝ → ℝ,
      Iu = fun ν ↦ T.deltaIntegral (fun s ↦ u (T.σ s) * P.sol ν (T.σ s)) (T.ρ P.a) t :=
    ⟨_, rfl⟩
  obtain ⟨Iv, hIv⟩ : ∃ Iv : ℝ → ℝ,
      Iv = fun ν ↦ T.deltaIntegral (fun s ↦ v (T.σ s) * P.sol ν (T.σ s)) (T.ρ P.a) t :=
    ⟨_, rfl⟩
  have cu : ContinuousAt Iu lam := hIu ▸ P.integral_sol_continuousAt lam hu.1.continuousOn ht hat htb
  have cv : ContinuousAt Iv lam := hIv ▸ P.integral_sol_continuousAt lam hv.1.continuousOn ht hat htb
  have hslope : ∀ (F : ℝ → ℝ) (p₁ p₂ : ℝ),
      (∀ ν, F ν - F lam = (lam - ν) * (p₁ * Iu ν - p₂ * Iv ν)) →
      HasDerivAt F (-(p₁ * Iu lam - p₂ * Iv lam)) lam := by
    intro F p₁ p₂ hF
    rw [hasDerivAt_iff_tendsto_slope]
    have hg : Tendsto (fun ν ↦ -(p₁ * Iu ν - p₂ * Iv ν)) (𝓝[≠] lam)
        (𝓝 (-(p₁ * Iu lam - p₂ * Iv lam))) :=
      (((continuousAt_const.mul cu).sub (continuousAt_const.mul cv)).neg).tendsto.mono_left
        nhdsWithin_le_nhds
    refine hg.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with ν hν
    rw [slope_def_field, hF ν, eq_div_iff (sub_ne_zero.mpr hν)]
    ring
  refine ⟨_, _, hslope (fun ν ↦ P.sol ν t) (v t) (u t) (fun ν ↦ by
      rw [(P.sol_sub_eq lam ν hu hv hC).1 t ht, hIu, hIv]),
    hslope (fun ν ↦ T.deltaDeriv (P.sol ν) t) (T.deltaDeriv v t) (T.deltaDeriv u t) (fun ν ↦ by
      rw [(P.sol_sub_eq lam ν hu hv hC).2 t htk, hIu, hIv]), ?_⟩
  have hx := IsSolution.eq_fundamental (P.selfAdjointHyp lam) P.rho_a_mem_kappa
    (P.sol_isSolution lam) hu hv hu0 hu1 hv0 hv1
  simp only [P.sol_rho_a, P.deltaDeriv_sol_rho_a] at hx
  have hxd := deltaDeriv_eq_comb hu.1 hv.1 htk hx
  have hW := hC t htk
  simp only [wronskian, Pi.one_apply, one_mul] at hW
  have hJ : P.β * Iu lam - P.α * Iv lam =
      T.deltaIntegral (fun τ ↦ P.sol lam (T.σ τ) ^ 2) (T.ρ P.a) t := by
    rw [hIu, hIv, deltaIntegral_congr_Ico hat (f := fun τ ↦ P.sol lam (T.σ τ) ^ 2)
      (g := fun s ↦ P.β * (u (T.σ s) * P.sol lam (T.σ s)) - P.α * (v (T.σ s) * P.sol lam (T.σ s)))
      (fun s hs _ _ ↦ by
        rw [hx _ (T.sigma_mem hs)]
        ring),
      T.deltaIntegral_sub ((isRdContinuous_const T _).mul ((isRdContinuous_sigma hu.1.continuousOn).mul
        (isRdContinuous_sigma (P.sol_continuousOn lam))))
        ((isRdContinuous_const T _).mul ((isRdContinuous_sigma hv.1.continuousOn).mul
        (isRdContinuous_sigma (P.sol_continuousOn lam)))) P.rho_a_mem ht,
      deltaIntegral_const_mul, deltaIntegral_const_mul]
  rw [hx t ht, hxd]
  linear_combination (-(P.β * Iu lam - P.α * Iv lam)) * hW - hJ

/-- A function continuous on `T` with `x^σ = 0` on `T ∩ [c, d)` vanishes on `T ∩ (c, d]`. -/
theorem eq_zero_of_sigma_eq_zero {x : ℝ → ℝ} (hx : ContinuousOn x (T : Set ℝ)) {c d : ℝ}
    (hc : c ∈ T) (h0 : ∀ s ∈ T, c ≤ s → s < d → x (T.σ s) = 0) :
    ∀ s ∈ T, c < s → s ≤ d → x s = 0 := by
  intro s hs hcs hsd
  rcases T.isLeftScattered_or_isLeftDense_or_isLeast hs with hls | hld | hleast
  · rw [← T.sigma_rho_of_isLeftScattered hls]
    exact h0 _ (T.rho_mem hs) (T.le_rho_of_lt hc hcs) (hls.rho_lt.trans_le hsd)
  · by_contra hne
    have hev : ∀ᶠ y in 𝓝[(T : Set ℝ)] s, x y ≠ 0 := (hx s hs).eventually_ne hne
    obtain ⟨ε, hε, hball⟩ := Metric.mem_nhdsWithin_iff.mp hev
    obtain ⟨s', hs'T, hs'1, hs'2⟩ := (T.isLeftDense_iff hs).mp hld (min ε (s - c))
      (lt_min hε (by linarith))
    have hcs' : c ≤ s' := by linarith [min_le_right ε (s - c)]
    have hσ1 : s' < T.σ s' ∨ s' = T.σ s' := (T.le_sigma s').lt_or_eq
    have hσ2 : T.σ s' ≤ s := T.sigma_le_of_lt hs hs'2
    refine hball ⟨?_, T.sigma_mem hs'T⟩ (h0 s' hs'T hcs' (hs'2.trans_le hsd))
    rw [Metric.mem_ball, Real.dist_eq, abs_lt]
    constructor <;> rcases hσ1 with h | h <;> linarith [min_le_left ε (s - c), T.le_sigma s']
  · exact absurd (hleast.2 hc) (not_le.mpr hcs)

/-- `∫_{ρ(a)}^b (x^σ)² Δt > 0` for a nontrivial solution of `L(x) + λx^σ = 0`. -/
theorem integral_sq_pos {lam : ℝ} {x : ℝ → ℝ} (hx : IsSolution T 1 (fun t ↦ P.q t + lam) 0 x)
    (hne : ∃ t ∈ T, x t ≠ 0) : 0 < T.deltaIntegral (fun τ ↦ x (T.σ τ) ^ 2) (T.ρ P.a) P.b := by
  have hrb := P.rho_a_lt_b
  have hg : T.IsRdContinuous (fun τ ↦ x (T.σ τ) ^ 2) := by
    have := (isRdContinuous_sigma hx.1.continuousOn).mul (isRdContinuous_sigma hx.1.continuousOn)
    simpa only [sq] using this
  rcases (deltaIntegral_nonneg_of_nonneg hrb.le (f := fun τ ↦ x (T.σ τ) ^ 2)
    (fun t _ _ _ ↦ sq_nonneg _)).lt_or_eq with h | h
  · exact h
  exfalso
  rw [T.deltaIntegral_of_le _ hrb.le] at h
  have hae := (MeasureTheory.setIntegral_eq_zero_iff_of_nonneg_ae
    (Filter.Eventually.of_forall fun τ ↦ sq_nonneg _) (hg.integrableOn_Ico P.rho_a_mem
      P.b_mem_T)).mp h.symm
  have h0 : ∀ s ∈ T, T.ρ P.a ≤ s → s < P.b → x (T.σ s) = 0 := fun s hs h1 h2 ↦
    pow_eq_zero_iff (n := 2) two_ne_zero |>.mp (eq_zero_of_ae_eq_zero hg P.b_mem_T hae hs h1 h2)
  have hz := eq_zero_of_sigma_eq_zero hx.1.continuousOn P.rho_a_mem h0
  -- a point `c ∈ [ρ(a), b)` with `x = 0` on `[c, b]`
  obtain ⟨c, hcT, hrc, hcb, hzc⟩ : ∃ c ∈ T, T.ρ P.a ≤ c ∧ c < P.b ∧
      ∀ s ∈ T, c ≤ s → s ≤ P.b → x s = 0 := by
    rcases T.sigma_eq_self_or_isRightScattered P.rho_a_mem with hσ | hrs
    · refine ⟨_, P.rho_a_mem, le_rfl, hrb, fun s hs hrs hsb ↦ ?_⟩
      rcases hrs.lt_or_eq with h' | h'
      · exact hz s hs h' hsb
      · rw [← h', ← hσ]
        exact h0 _ P.rho_a_mem le_rfl hrb
    · have hσb : T.σ (T.ρ P.a) < P.b := by
        refine (T.sigma_le_of_lt P.b_mem_T hrb).lt_of_ne fun heq ↦ ?_
        have ha : P.a = T.ρ P.a := by
          by_contra hne'
          have hlt : T.ρ P.a < P.a := P.rho_a_le_a.lt_of_ne (Ne.symm hne')
          exact T.not_mem_of_lt_of_lt_sigma hlt (heq ▸ P.a_lt_b) P.a_mem
        have hars : T.IsRightScattered P.a := ha ▸ hrs
        exact (P.scattered_a hars).rho_lt.ne' ha
      exact ⟨_, T.sigma_mem P.rho_a_mem, T.le_sigma _, hσb,
        fun s hs h1 h2 ↦ hz s hs (hrs.lt_sigma.trans_le h1) h2⟩
  have hck : c ∈ T.kappa := P.mem_kappa_of_le_b hcT hcb.le
  have hd : T.deltaDeriv x c = 0 := by
    have hD := (hx.1.1 c hck).hasDeltaDerivAt
    rcases T.sigma_eq_self_or_isRightScattered hcT with hσ | hrs
    · exact eq_zero_of_hasDeltaDerivAt_of_eq_zero hcT P.b_mem_T hcb hσ hD hzc
    · have h1 := hD.apply_sigma hcT
      rw [hzc _ (T.sigma_mem hcT) (T.le_sigma c) (T.sigma_le_of_lt P.b_mem_T hcb),
        hzc c hcT le_rfl hcb.le, smul_eq_mul, zero_add] at h1
      exact (mul_eq_zero.mp h1.symm).resolve_left hrs.mu_pos.ne'
  have hpos := sq_add_quasiDeriv_sq_pos (P.selfAdjointHyp lam) hx hne hck
  simp only [quasiDeriv, Pi.one_apply, one_mul, hd, hzc c hcT le_rfl hcb.le] at hpos
  norm_num at hpos

/-- `A(λ) = R_b(x(·, λ))` is differentiable. -/
theorem hasDerivAt_charFun (lam : ℝ) : ∃ d₀ d₁ : ℝ,
    HasDerivAt P.charFun (P.γ * d₀ + P.δ * d₁) lam ∧
      P.sol lam P.b * d₁ - T.deltaDeriv (P.sol lam) P.b * d₀ =
        -T.deltaIntegral (fun τ ↦ P.sol lam (T.σ τ) ^ 2) (T.ρ P.a) P.b := by
  obtain ⟨d₀, d₁, h₀, h₁, h⟩ := P.hasDerivAt_sol lam P.b_mem_T P.rho_a_lt_b.le le_rfl
  exact ⟨d₀, d₁, (h₀.const_mul P.γ).add (h₁.const_mul P.δ), h⟩

/-- The eigenvalues of (4.51) are isolated. -/
theorem isolated (lam : ℝ) : ∀ᶠ ν in 𝓝[≠] lam, ¬P.IsEigenvalue ν := by
  simp only [isEigenvalue_iff]
  obtain ⟨d₀, d₁, hA, hid⟩ := P.hasDerivAt_charFun lam
  by_cases h0 : P.charFun lam = 0
  · have hd : P.γ * d₀ + P.δ * d₁ ≠ 0 := by
      intro hd
      have hw := wronskian_eq_zero_of_bc P.cd_ne_zero h0 hd
      have hpos := P.integral_sq_pos (P.sol_isSolution lam) (P.sol_ne_zero lam)
      rw [hid] at hw
      linarith
    have he : ∀ᶠ ν in 𝓝[≠] lam, P.charFun ν ≠ P.charFun lam := hA.eventually_ne hd
    filter_upwards [he] with ν hν
    rwa [h0] at hν
  · exact (hA.continuousAt.eventually_ne h0).filter_mono nhdsWithin_le_nhds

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
