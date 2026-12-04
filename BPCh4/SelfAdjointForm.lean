/-
Copyright (c) 2026 John M. Davis. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: John M. Davis
-/
import BPCh4.Basic

/-!
# Writing second order equations in self-adjoint form (Bohner & Peterson, §4.1)

## Main definitions

* `BPCh4.selfAdjointCoeff T a b`: the coefficient `α = (a - μb) / (1 - aμ + bμ²)` of (4.6).

## Main statements

* `BPCh4.selfAdjoint_form` (Theorem 4.12): with `p = e_α(·, t₀)` and `q = e_α^σ(·, t₀) b`,
  `Lx = e_α^σ(·, t₀) (x^ΔΔ + a x^Δ + b x)` on `T^{κ²}`.
* `BPCh4.selfAdjoint_form_sigma` (Theorem 4.17): with `p = e_α(·, t₀)` and `q = b p`,
  `Lx = e_α(·, t₀) (x^ΔΔ + α x^{Δσ} + b x^σ)` on `T^{κ²}`.

Both are stated as identities for `x` twice `Δ`-differentiable, which is what "can be written
in self-adjoint form" means; in particular the two equations have the same solutions.
-/

open Set Filter Topology

namespace BPCh4

open TimeScale BPCh3

variable (T : TimeScale)

/-- The coefficient `α(t) = (a(t) - μ(t) b(t)) / (1 - a(t) μ(t) + b(t) μ²(t))` of (4.6). -/
noncomputable def selfAdjointCoeff (a b : ℝ → ℝ) (t : ℝ) : ℝ :=
  (a t - T.μ t * b t) / (1 - a t * T.μ t + b t * T.μ t ^ 2)

variable {T}

/-- Under (4.3), `1 + μα = 1 / (1 - aμ + bμ²)`; in particular `α ∈ ℛ`. -/
theorem one_add_mu_mul_selfAdjointCoeff {a b : ℝ → ℝ} {t : ℝ}
    (h : 1 - a t * T.μ t + b t * T.μ t ^ 2 ≠ 0) :
    1 + T.μ t * selfAdjointCoeff T a b t = 1 / (1 - a t * T.μ t + b t * T.μ t ^ 2) := by
  sorry

theorem isRegressive_selfAdjointCoeff {a b : ℝ → ℝ} (ha : T.IsRdContinuous a)
    (hb : T.IsRdContinuous b) (h : ∀ t ∈ T, 1 - a t * T.μ t + b t * T.μ t ^ 2 ≠ 0) :
    T.IsRegressive (selfAdjointCoeff T a b) := by
  sorry

/-- **Theorem 4.12.** Let `a, b ∈ C_rd` satisfy (4.3), `1 - aμ + bμ² ≠ 0`, let `α` be given by
(4.6) and `t₀ ∈ T`. With `p = e_α(·, t₀)` (4.5) and `q = e_α^σ(·, t₀) b = (1 + μα) p b` (4.7),
`Lx = e_α^σ(·, t₀) (x^ΔΔ + a x^Δ + b x)` on `T^{κ²}`, so (4.4) `x^ΔΔ + a x^Δ + b x = 0` is
equivalent to the self-adjoint equation `Lx = 0`. -/
theorem selfAdjoint_form {a b x : ℝ → ℝ} (ha : T.IsRdContinuous a) (hb : T.IsRdContinuous b)
    (h : ∀ t ∈ T, 1 - a t * T.μ t + b t * T.μ t ^ 2 ≠ 0) {t₀ : ℝ} (ht₀ : t₀ ∈ T)
    (hx : ∀ s ∈ T.kappa, T.DeltaDifferentiableAt x s)
    {t : ℝ} (ht : t ∈ kappa2 T) (hxt : T.DeltaDifferentiableAt (T.deltaDeriv x) t) :
    L T (fun s ↦ T.deltaExpReal (selfAdjointCoeff T a b) s t₀)
        (fun s ↦ T.deltaExpReal (selfAdjointCoeff T a b) (T.σ s) t₀ * b s) x t =
      T.deltaExpReal (selfAdjointCoeff T a b) (T.σ t) t₀ *
        (T.deltaDeriv (T.deltaDeriv x) t + a t * T.deltaDeriv x t + b t * x t) := by
  sorry

/-- **Theorem 4.12**, (4.7): `e_α^σ(·, t₀) = (1 + μα) e_α(·, t₀)`. -/
theorem deltaExpReal_sigma_selfAdjointCoeff {a b : ℝ → ℝ} (ha : T.IsRdContinuous a)
    (hb : T.IsRdContinuous b) (h : ∀ t ∈ T, 1 - a t * T.μ t + b t * T.μ t ^ 2 ≠ 0) {t₀ t : ℝ}
    (ht₀ : t₀ ∈ T) (ht : t ∈ T.kappa) :
    T.deltaExpReal (selfAdjointCoeff T a b) (T.σ t) t₀ =
      (1 + T.μ t * selfAdjointCoeff T a b t) * T.deltaExpReal (selfAdjointCoeff T a b) t t₀ := by
  sorry

/-- **Theorem 4.17.** If `α ∈ ℛ` and `t₀ ∈ T`, then with `p = e_α(·, t₀)` and `q = b p` (4.8),
`Lx = e_α(·, t₀) (x^ΔΔ + α x^{Δσ} + b x^σ)` on `T^{κ²}`, so the equation
`x^ΔΔ + α x^{Δσ} + b x^σ = 0` is equivalent to the self-adjoint equation `Lx = 0`. -/
theorem selfAdjoint_form_sigma {α b x : ℝ → ℝ} (hα : T.IsRegressive α) {t₀ : ℝ} (ht₀ : t₀ ∈ T)
    (hx : ∀ s ∈ T.kappa, T.DeltaDifferentiableAt x s)
    {t : ℝ} (ht : t ∈ kappa2 T) (hxt : T.DeltaDifferentiableAt (T.deltaDeriv x) t) :
    L T (fun s ↦ T.deltaExpReal α s t₀) (fun s ↦ b s * T.deltaExpReal α s t₀) x t =
      T.deltaExpReal α t t₀ * (T.deltaDeriv (T.deltaDeriv x) t +
        α t * T.deltaDeriv x (T.σ t) + b t * x (T.σ t)) := by
  sorry

end BPCh4
