/-
Copyright (c) 2026 John M. Davis. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: John M. Davis
-/
import BPCh4.Eigenvalue.Picone

/-!
# Oscillation and comparison theorems, Rayleigh's principle (Bohner & Peterson, §4.5)

## Main definitions

* `BPCh4.SLProblem.IsKthEigenvalue P k λ`: `λ` is an eigenvalue with exactly `k` eigenvalues
  below it, i.e. `λ = λ_{k+1}` in the book's numbering `λ₁ < λ₂ < ⋯`.
* `BPCh4.SLProblem.rayleigh P y`: the Rayleigh quotient `R(y) = -⟨L(y), y^σ⟩ / ‖y^σ‖²`.

## Main statements

* `BPCh4.SLProblem.zeroCount_eq` (Theorem 4.103).
* `BPCh4.SLProblem.dirichlet_le_rayleigh` (Theorem 4.104).
* `BPCh4.SLProblem.encard_eigenvalues` (Theorem 4.105).
* `BPCh4.SLProblem.finite_eigenvalues_le`, `BPCh4.SLProblem.oscillation` (Theorem 4.106).
* `BPCh4.SLProblem.comparison` (Theorem 4.107).
* `BPCh4.SLProblem.rayleigh_principle` (Theorem 4.108).

## Implementation notes

* Eigenvalues are referred to by the number of eigenvalues below them instead of an enumeration
  `λ₁ < λ₂ < ⋯` (with `λ_p = ∞` when fewer than `p` exist): `λ_{k+1}` is "the" `λ` with
  `IsKthEigenvalue P k λ`. Theorem 4.103 (`λ ∈ (λ*_k, λ*_{k+1}]` ⇒ `n(λ) = k`) is stated as
  `n(λ) = #{λ* eigenvalue of (4.52) : λ* < λ}`.
* The invertibility of the matrix `Z*` in Theorem 4.103 is an auxiliary statement used in the
  proofs of Theorems 4.103 and 4.104; it is not stated separately.
* Theorem 4.104 is stated for the comparison problem (4.52), whose eigenvalues it bounds (the
  printed constraint under the infimum is partly lost); this is how it is used in the proof of
  Theorem 4.105.
* `def α = 0` if `α ≠ 0` and `def α = 1` if `α = 0` (Theorem 4.105).
-/

open Set Filter Topology

namespace BPCh4

open TimeScale BPCh3

namespace SLProblem

variable {T : TimeScale} (P : SLProblem T)

/-- `λ` is an eigenvalue of (4.51) with exactly `k` eigenvalues below it (`λ = λ_{k+1}`). -/
def IsKthEigenvalue (k : ℕ) (lam : ℝ) : Prop :=
  P.IsEigenvalue lam ∧ {ν | P.IsEigenvalue ν ∧ ν < lam}.encard = k

/-- The Rayleigh quotient `R(y) = -⟨L(y), y^σ⟩ / ‖y^σ‖²`. -/
noncomputable def rayleigh (y : ℝ → ℝ) : ℝ :=
  -P.inner (L T 1 P.q y) (fun t ↦ y (T.σ t)) / P.norm (fun t ↦ y (T.σ t)) ^ 2

/-- `def α = 0` if `α ≠ 0`, `def α = 1` if `α = 0`. -/
noncomputable def defect (r : ℝ) : ℕ∞ :=
  open scoped Classical in if r = 0 then 1 else 0

/-- **Theorem 4.103.** `n(λ) = k` for `λ ∈ (λ*_k, λ*_{k+1}]`, where `λ*_1 < λ*_2 < ⋯` are the
eigenvalues of (4.52): `n(λ)` is the number of eigenvalues of (4.52) below `λ`. -/
theorem zeroCount_eq (lam : ℝ) :
    P.zeroCount lam = {ν | P.dirichlet.IsEigenvalue ν ∧ ν < lam}.encard := by
  sorry

/-- **Theorem 4.104.** Let `λ*_1 < ⋯ < λ*_k` be the first `k` eigenvalues of (4.52), with
eigenfunctions `x*_ν`, `‖x*_ν^σ‖ = 1`. If `y ∈ 𝔻`, `R_a(y) = 0`, `y(b) = 0`, `y^σ ≠ 0` and
`y^σ ⊥ x*_ν^σ` for `ν ≤ k`, then (4.52) has a `(k+1)`-st eigenvalue `λ*_{k+1} ≤ R(y)`. -/
theorem dirichlet_le_rayleigh {k : ℕ} {ls : Fin k → ℝ} {xs : Fin k → ℝ → ℝ}
    (hls : ∀ i : Fin k, P.dirichlet.IsKthEigenvalue i (ls i))
    (hxs : ∀ i, P.dirichlet.IsEigenfunction (ls i) (xs i))
    (hnorm : ∀ i, P.norm (fun t ↦ xs i (T.σ t)) = 1) {y : ℝ → ℝ} (hy : IsInD T 1 y)
    (hya : P.Ra y = 0) (hyb : y P.b = 0) (hy0 : P.norm (fun t ↦ y (T.σ t)) ≠ 0)
    (horth : ∀ i, P.inner (fun t ↦ y (T.σ t)) (fun t ↦ xs i (T.σ t)) = 0) :
    ∃ l, P.dirichlet.IsKthEigenvalue k l ∧ l ≤ P.rayleigh y := by
  sorry

/-- **Theorem 4.105.** The number of eigenvalues of (4.51) is
`|[a, b]| - def(β - αμ(ρ(a))) - def δ`. -/
theorem encard_eigenvalues :
    {lam | P.IsEigenvalue lam}.encard =
      {t | t ∈ T ∧ P.a ≤ t ∧ t ≤ P.b}.encard - defect (P.β - P.α * T.μ (T.ρ P.a)) -
        defect P.δ := by
  sorry

/-- **Theorem 4.106** (first part). The eigenvalues of (4.51) can be arranged as
`-∞ < λ₁ < λ₂ < ⋯`: there are finitely many below any bound. -/
theorem finite_eigenvalues_le (l : ℝ) : {lam | P.IsEigenvalue lam ∧ lam ≤ l}.Finite := by
  sorry

/-- **Theorem 4.106** (oscillation theorem). An eigenfunction for `λ_{k+1}` has exactly `k`
generalized zeros in the open interval `(ρ(a), b)`. -/
theorem oscillation {k : ℕ} {lam : ℝ} (hk : P.IsKthEigenvalue k lam) {x : ℝ → ℝ}
    (hx : P.IsEigenfunction lam x) : (P.genZeros x).encard = k := by
  sorry

/-- **Theorem 4.107** (comparison theorem). `λ_k ≤ λ*_k < λ_{k+1}`. -/
theorem comparison {k : ℕ} {l l' : ℝ} (hl : P.IsKthEigenvalue k l)
    (hl' : P.dirichlet.IsKthEigenvalue k l') :
    l ≤ l' ∧ ∀ l'', P.IsKthEigenvalue (k + 1) l'' → l' < l'' := by
  sorry

/-- **Theorem 4.108** (Rayleigh's principle). Let `λ₁ < ⋯ < λ_{k+1}` be the first `k + 1`
eigenvalues of (4.51) with eigenfunctions `x_ν`, `‖x_ν^σ‖ = 1`. Then
`λ_{k+1} = min {R(y) : R_a(y) = R_b(y) = 0, ⟨y^σ, x_ν^σ⟩ = 0 for ν ≤ k}`. -/
theorem rayleigh_principle {k : ℕ} {ls : Fin (k + 1) → ℝ} {xs : Fin (k + 1) → ℝ → ℝ}
    (hls : ∀ i : Fin (k + 1), P.IsKthEigenvalue i (ls i))
    (hxs : ∀ i, P.IsEigenfunction (ls i) (xs i))
    (hnorm : ∀ i, P.norm (fun t ↦ xs i (T.σ t)) = 1) :
    P.rayleigh (xs (Fin.last k)) = ls (Fin.last k) ∧
      ∀ y, IsInD T 1 y → P.Ra y = 0 → P.Rb y = 0 → P.norm (fun t ↦ y (T.σ t)) ≠ 0 →
        (∀ i : Fin k, P.inner (fun t ↦ y (T.σ t)) (fun t ↦ xs i.castSucc (T.σ t)) = 0) →
        ls (Fin.last k) ≤ P.rayleigh y := by
  sorry

end SLProblem

end BPCh4
