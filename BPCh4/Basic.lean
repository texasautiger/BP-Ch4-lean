/-
Copyright (c) 2026 John M. Davis. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: John M. Davis
-/
import BPCh3

/-!
# Self-adjoint equations (Bohner & Peterson, §4.1, first part)

We consider the self-adjoint second order dynamic equation (4.1)
`Lx = 0`, `Lx(t) = (p x^Δ)^Δ(t) + q(t) x^σ(t)`, with real-valued `p, q ∈ C_rd` and
`p(t) ≠ 0` on `T`.

## Main definitions

* `BPCh4.SelfAdjointHyp T p q`: the standing hypotheses `p, q ∈ C_rd`, `p ≠ 0` on `T`.
* `BPCh4.quasiDeriv T p x`: the quasi-derivative `p x^Δ`.
* `BPCh4.IsInD T p x`: `x ∈ 𝔻`, the domain of `L`.
* `BPCh4.L T p q x`: the operator `Lx = (p x^Δ)^Δ + q x^σ`.
* `BPCh4.IsSolution T p q f x`: `x ∈ 𝔻` and `Lx = f` on `T^{κ²}`.
* `BPCh4.IsSolutionOn T p q f x a b`: `x` solves `Lx = f` on `[a, b]`.

## Main statements

* `BPCh4.L_linear_comb`, `BPCh4.IsSolution.linear_comb` (Exercise 4.1).

## Implementation notes

`T^{κ²}` is `BPCh3.kappa2 T = {t ∈ T^κ | σ(t) ∈ T^κ}`, as in Chapter 3.

The book defines `𝔻` by asking that `x^Δ` be continuous on `T^κ`. With `p` only rd-continuous
this is incompatible with Theorem 4.5: at a point where `p` jumps, continuity of both `x^Δ` and
`p x^Δ` forces `x^Δ = 0` there for every solution. We ask instead that the quasi-derivative
`p x^Δ` be continuous on `T^κ`; for continuous `p` the two definitions agree (`p ≠ 0`). Without
some continuity at the points of `T^κ ∖ T^{κ²}` the initial value problem would not have a
unique solution (see `FORMALIZATION_NOTES.md`).
-/

open Set Filter Topology

namespace BPCh4

open TimeScale BPCh3

variable (T : TimeScale)

/-- The standing hypotheses of Chapter 4: `p, q ∈ C_rd` and `p(t) ≠ 0` for all `t ∈ T`. -/
structure SelfAdjointHyp (p q : ℝ → ℝ) : Prop where
  rdContinuous_p : T.IsRdContinuous p
  rdContinuous_q : T.IsRdContinuous q
  ne_zero : ∀ t ∈ T, p t ≠ 0

/-- The quasi-derivative `p x^Δ`. -/
noncomputable def quasiDeriv (p x : ℝ → ℝ) (t : ℝ) : ℝ :=
  p t * T.deltaDeriv x t

/-- The domain `𝔻` of `L`: `x^Δ` exists on `T^κ`, the quasi-derivative `p x^Δ` is continuous
on `T^κ`, and `(p x^Δ)^Δ` exists on `T^{κ²}` and agrees there with an rd-continuous function. -/
structure IsInD (p x : ℝ → ℝ) : Prop where
  deltaDifferentiableAt : ∀ t ∈ T.kappa, T.DeltaDifferentiableAt x t
  continuousOn_quasiDeriv : ContinuousOn (quasiDeriv T p x) T.kappa
  deltaDifferentiableAt_quasiDeriv : ∀ t ∈ kappa2 T, T.DeltaDifferentiableAt (quasiDeriv T p x) t
  rdContinuous_deltaDeriv_quasiDeriv :
    ∃ g : ℝ → ℝ, T.IsRdContinuous g ∧ ∀ t ∈ kappa2 T, T.deltaDeriv (quasiDeriv T p x) t = g t

/-- The self-adjoint operator `Lx(t) = (p x^Δ)^Δ(t) + q(t) x(σ(t))` of (4.1). -/
noncomputable def L (p q x : ℝ → ℝ) (t : ℝ) : ℝ :=
  T.deltaDeriv (quasiDeriv T p x) t + q t * x (T.σ t)

/-- `x` is a solution of `Lx = f` on `T`: `x ∈ 𝔻` and `Lx(t) = f(t)` for `t ∈ T^{κ²}`. -/
def IsSolution (p q f x : ℝ → ℝ) : Prop :=
  IsInD T p x ∧ ∀ t ∈ kappa2 T, L T p q x t = f t

/-- `x` solves `Lx = f` on `[a, b]` (for boundary value problems on `[a, σ²(b)]`): `x^Δ` exists
on `[a, σ(b)]`, and `(p x^Δ)^Δ` exists and `Lx = f` on `[a, b]`. -/
def IsSolutionOn (p q f x : ℝ → ℝ) (a b : ℝ) : Prop :=
  (∀ t ∈ T, a ≤ t → t ≤ T.σ b → T.DeltaDifferentiableAt x t) ∧
    ∀ t ∈ T, a ≤ t → t ≤ b →
      T.DeltaDifferentiableAt (quasiDeriv T p x) t ∧ L T p q x t = f t

variable {T}

/-- **Exercise 4.1** (domain). `𝔻` is closed under linear combinations. -/
theorem IsInD.linear_comb {p x₁ x₂ : ℝ → ℝ} (h₁ : IsInD T p x₁) (h₂ : IsInD T p x₂) (a b : ℝ) :
    IsInD T p (fun s ↦ a * x₁ s + b * x₂ s) := by
  sorry

/-- **Exercise 4.1.** `L` is linear: `L(a x₁ + b x₂) = a L x₁ + b L x₂` on `T^{κ²}`. -/
theorem L_linear_comb {p q x₁ x₂ : ℝ → ℝ} (h₁ : IsInD T p x₁) (h₂ : IsInD T p x₂) (a b : ℝ)
    {t : ℝ} (ht : t ∈ kappa2 T) :
    L T p q (fun s ↦ a * x₁ s + b * x₂ s) t = a * L T p q x₁ t + b * L T p q x₂ t := by
  sorry

/-- **Exercise 4.1** (superposition). Linear combinations of solutions of `Lx = 0` are
solutions. -/
theorem IsSolution.linear_comb {p q x₁ x₂ : ℝ → ℝ} (h₁ : IsSolution T p q 0 x₁)
    (h₂ : IsSolution T p q 0 x₂) (a b : ℝ) :
    IsSolution T p q 0 (fun s ↦ a * x₁ s + b * x₂ s) := by
  sorry

/-- A solution of `Lx = f` minus a solution of `Lx = g` solves `Lx = f - g`. -/
theorem IsSolution.sub {p q f g x y : ℝ → ℝ} (hx : IsSolution T p q f x)
    (hy : IsSolution T p q g y) : IsSolution T p q (f - g) (fun s ↦ x s - y s) := by
  sorry

/-- A solution of `Lx = f` plus a solution of `Lx = 0` solves `Lx = f`. -/
theorem IsSolution.add_homogeneous {p q f x y : ℝ → ℝ} (hx : IsSolution T p q f x)
    (hy : IsSolution T p q 0 y) : IsSolution T p q f (fun s ↦ x s + y s) := by
  sorry

/-- A solution on `T` is a solution on `[a, b]` when `b ∈ T^{κ²}`. -/
theorem IsSolution.isSolutionOn {p q f x : ℝ → ℝ} (hx : IsSolution T p q f x) {a b : ℝ}
    (hb : b ∈ kappa2 T) : IsSolutionOn T p q f x a b := by
  sorry

end BPCh4
