/-
Copyright (c) 2026 John M. Davis. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: John M. Davis
-/
import BPCh4.Lagrange

/-!
# Generalized zeros and the Riccati equation (Bohner & Peterson, §4.2, first part)

## Main definitions

* `BPCh4.HasGenZeroAt T p x t`: `x` has a generalized zero at `t` (Definition 4.35).
* `BPCh4.IsGenZeroIn T p x a b t`: `t` is a generalized zero of `x` lying in `[a, b]`.
* `BPCh4.IsDisconjugateOn T p q a b` (Definition 4.35).
* `BPCh4.riccati T p q z`: the Riccati operator `Rz = z^Δ + q + z² / (p + μz)` of (4.18).
* `BPCh4.IsRiccatiSolution T p q z`: `z` solves `Rz = 0` (4.18).

## Main statements

* `BPCh4.principal_solution_pos` (the remark after Definition 4.35).
* `BPCh4.riccati_of_no_genZero` (Theorem 4.36), `BPCh4.p_add_mu_mul_pos_of_no_genZero` ((4.19)).
* `BPCh4.exists_pos_solution_iff_riccati` (Theorem 4.42).
* `BPCh4.L_eq_sigma_mul_riccati` (Theorem 4.43).

## Implementation notes

* A generalized zero at a left-scattered `t` lies in `(ρ(t), t)`. We say it lies in `[a, b]` if
  `t ∈ [a, b]` and either `x(t) = 0`, or `t > a` and the sign change is between `ρ(t) ≥ a` and
  `t`.
* (4.17) reads `p + μz = p x^σ / x`. At a right-dense `t` this is `p(t)`, so the inequality
  (4.19) `p + μz > 0` of Theorems 4.36 and 4.43 needs `p > 0` there (on `T = ℝ` with
  `p = -1`, `q = 0`, `x = 1` it fails). We state (4.19) under `p > 0`, the standing assumption
  of the rest of the chapter; the Riccati equation itself holds for any `p ≠ 0`.
* The Riccati substitution `z = p x^Δ / x` is defined on `T^κ`, and `z^Δ` exists on `T^{κ²}`;
  the Riccati equation is required on `T^{κ²}` and (4.19) on `T^κ`.
-/

open Set Filter Topology

namespace BPCh4

open TimeScale BPCh3

variable (T : TimeScale)

/-- **Definition 4.35.** `x` has a *generalized zero* at `t` if `x(t) = 0`, or `t` is
left-scattered and `p(ρ(t)) x(ρ(t)) x(t) < 0`. -/
def HasGenZeroAt (p x : ℝ → ℝ) (t : ℝ) : Prop :=
  x t = 0 ∨ (T.IsLeftScattered t ∧ p (T.ρ t) * x (T.ρ t) * x t < 0)

/-- `t` is a generalized zero of `x` contained in `[a, b]`: `t ∈ T ∩ [a, b]` and either
`x(t) = 0`, or `a < t`, `t` is left-scattered and `p(ρ(t)) x(ρ(t)) x(t) < 0`. -/
def IsGenZeroIn (p x : ℝ → ℝ) (a b t : ℝ) : Prop :=
  t ∈ T ∧ a ≤ t ∧ t ≤ b ∧
    (x t = 0 ∨ (a < t ∧ T.IsLeftScattered t ∧ p (T.ρ t) * x (T.ρ t) * x t < 0))

/-- **Definition 4.35.** (4.1) is *disconjugate* on `[a, b]` if no nontrivial solution has two
(or more) generalized zeros in `[a, b]`. -/
def IsDisconjugateOn (p q : ℝ → ℝ) (a b : ℝ) : Prop :=
  ∀ x, IsSolution T p q 0 x →
    (∃ t₁ t₂, t₁ < t₂ ∧ IsGenZeroIn T p x a b t₁ ∧ IsGenZeroIn T p x a b t₂) →
      ∀ t ∈ T, x t = 0

/-- The Riccati operator `Rz(t) = z^Δ(t) + q(t) + z²(t) / (p(t) + μ(t) z(t))` of (4.18). -/
noncomputable def riccati (p q z : ℝ → ℝ) (t : ℝ) : ℝ :=
  T.deltaDeriv z t + q t + z t ^ 2 / (p t + T.μ t * z t)

/-- `z` is a solution of the Riccati equation (4.18) on `T^κ`: `z` is continuous on `T^κ` and
`z^Δ = -q - z² / (p + μz)` on `T^{κ²}`. -/
def IsRiccatiSolution (p q z : ℝ → ℝ) : Prop :=
  ContinuousOn z T.kappa ∧
    ∀ t ∈ kappa2 T, T.HasDeltaDerivAt z (-q t - z t ^ 2 / (p t + T.μ t * z t)) t

/-- The Riccati substitution (4.16), `z = p x^Δ / x`. -/
noncomputable def riccatiSubst (p x : ℝ → ℝ) (t : ℝ) : ℝ :=
  quasiDeriv T p x t / x t

variable {T}

/-- The remark after Definition 4.35: if (4.1) is disconjugate on `[a, b]`, the principal
solution at `a` (`x(a) = 0`, `x^Δ(a) = 1 / p(a)`) satisfies `p(t) x(t) x(σ(t)) > 0` for
`t ∈ (a, b]^κ`, i.e. for `t ∈ T` with `a < t` and `σ(t) ≤ b`. -/
theorem principal_solution_pos {p q x : ℝ → ℝ} (hyp : SelfAdjointHyp T p q) {a b : ℝ}
    (ha : a ∈ T.kappa) (hdis : IsDisconjugateOn T p q a b) (hx : IsSolution T p q 0 x)
    (hx0 : x a = 0) (hx1 : T.deltaDeriv x a = 1 / p a) {t : ℝ} (ht : t ∈ T) (hat : a < t)
    (htb : T.σ t ≤ b) : 0 < p t * x t * x (T.σ t) := by
  sorry

/-- (4.17): `p + μz = p x^σ / x` where `x ≠ 0`. -/
theorem p_add_mu_mul_riccatiSubst {p x : ℝ → ℝ} {t : ℝ} (ht : t ∈ T)
    (hx : T.DeltaDifferentiableAt x t) (hx0 : x t ≠ 0) :
    p t + T.μ t * riccatiSubst T p x t = p t * x (T.σ t) / x t := by
  sorry

/-- **Theorem 4.36.** If a solution `x` of (4.1) has no generalized zeros on `T`, then
`z = p x^Δ / x` solves the Riccati equation (4.18). -/
theorem riccati_of_no_genZero {p q x : ℝ → ℝ} (hyp : SelfAdjointHyp T p q)
    (hx : IsSolution T p q 0 x) (hz : ∀ t ∈ T, ¬HasGenZeroAt T p x t) :
    IsRiccatiSolution T p q (riccatiSubst T p x) := by
  sorry

/-- **Theorem 4.36**, (4.19): if moreover `p > 0`, then `p + μz > 0` on `T^κ`. -/
theorem p_add_mu_mul_pos_of_no_genZero {p q x : ℝ → ℝ} (hyp : SelfAdjointHyp T p q)
    (hp : ∀ t ∈ T, 0 < p t) (hx : IsInD T p x) (hz : ∀ t ∈ T, ¬HasGenZeroAt T p x t) {t : ℝ}
    (ht : t ∈ T.kappa) : 0 < p t + T.μ t * riccatiSubst T p x t := by
  sorry

/-- **Theorem 4.42.** Let `p > 0`. Then (4.1) has a positive solution on `T` if and only if the
Riccati equation (4.18) has a solution `z` with `p + μz > 0` on `T^κ` (4.19). -/
theorem exists_pos_solution_iff_riccati {p q : ℝ → ℝ} (hyp : SelfAdjointHyp T p q)
    (hp : ∀ t ∈ T, 0 < p t) :
    (∃ x, IsSolution T p q 0 x ∧ ∀ t ∈ T, 0 < x t) ↔
      ∃ z, IsRiccatiSolution T p q z ∧ ∀ t ∈ T.kappa, 0 < p t + T.μ t * z t := by
  sorry

/-- **Theorem 4.43.** If `x ∈ 𝔻` has no generalized zeros in `T` and `z = p x^Δ / x`, then
`Lx = x^σ Rz` on `T^{κ²}`. -/
theorem L_eq_sigma_mul_riccati {p q x : ℝ → ℝ} (hyp : SelfAdjointHyp T p q) (hx : IsInD T p x)
    (hz : ∀ t ∈ T, ¬HasGenZeroAt T p x t) {t : ℝ} (ht : t ∈ kappa2 T) :
    L T p q x t = x (T.σ t) * riccati T p q (riccatiSubst T p x) t := by
  sorry

end BPCh4
