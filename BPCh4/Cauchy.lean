/-
Copyright (c) 2026 John M. Davis. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: John M. Davis
-/
import BPCh4.Lagrange

/-!
# The Cauchy function and the variation of constants formula (Bohner & Peterson, §4.1)

## Main definitions

* `BPCh4.IsCauchyFunction T p q K` (Definition 4.21).
* `BPCh4.cauchyFormula T p u v` : the right-hand side of (4.15).

## Main statements

* `BPCh4.isCauchyFunction_integral_inv` (Example 4.22, Exercise 4.23),
  `BPCh4.isCauchyFunction_sub_sigma` (Example 4.22, `p = 1`).
* `BPCh4.variationOfConstants` (Theorem 4.24).
* `BPCh4.comparison_ivp` (Theorem 4.26).
* `BPCh4.isCauchyFunction_cauchyFormula`, `BPCh4.IsCauchyFunction.eq_cauchyFormula`
  (Theorem 4.33).
* `BPCh4.exists_isCauchyFunction`, `BPCh4.IsCauchyFunction.unique`.
* `BPCh4.fundamental_integral_inv` (Exercise 4.34).

## Implementation notes

The book defines `x(t, s)` for `s ∈ T^{κ²}`. In the variation of constants formula
`x(t) = ∫_a^t x(t, s) f(s) Δs` the parameter `s` runs over `[a, t)`, which for `t = max T`
(left-scattered) contains `s = ρ(t) ∉ T^{κ²}`, and `x(t, ρ(t)) f(ρ(t))` contributes to `x(t)`.
We therefore define `x(·, s)` for every `s ∈ T^κ`: it solves (4.1) and `x(σ(s), s) = 0`, and
`x^Δ(σ(s), s) = 1 / p(σ(s))` is required when `σ(s) ∈ T^κ` (that is, `s ∈ T^{κ²}`).

The book proves Theorem 4.24 with the Leibniz rule (Theorem 1.117). We prove it from
Theorem 4.33, `x(t, s) = (u(σ(s)) v(t) - v(σ(s)) u(t)) / C` with `C = p W(u, v)` constant,
which reduces it to the product rule; this avoids regularity questions for `x(t, s)` in `s`.
-/

open Set Filter Topology

namespace BPCh4

open TimeScale BPCh3

variable (T : TimeScale)

/-- **Definition 4.21.** `K` is the Cauchy function of (4.1): for each `s ∈ T^κ`, `K(·, s)`
solves `Lx = 0` with `K(σ(s), s) = 0` and, if `σ(s) ∈ T^κ`, `K^Δ(σ(s), s) = 1 / p(σ(s))`. -/
def IsCauchyFunction (p q : ℝ → ℝ) (K : ℝ → ℝ → ℝ) : Prop :=
  ∀ s ∈ T.kappa, IsSolution T p q 0 (fun t ↦ K t s) ∧ K (T.σ s) s = 0 ∧
    (T.σ s ∈ T.kappa → T.deltaDeriv (fun t ↦ K t s) (T.σ s) = 1 / p (T.σ s))

/-- The right-hand side of (4.15),
`x(t, s) = (u(σ(s)) v(t) - v(σ(s)) u(t)) / (p(s) [u(s) v^Δ(s) - u^Δ(s) v(s)])`. -/
noncomputable def cauchyFormula (p u v : ℝ → ℝ) (t s : ℝ) : ℝ :=
  (u (T.σ s) * v t - v (T.σ s) * u t) / (p s * wronskian T u v s)

variable {T}

/-- **Theorem 4.33.** If `u` and `v` are linearly independent solutions of (4.1), then (4.15)
is the Cauchy function of (4.1). -/
theorem isCauchyFunction_cauchyFormula {p q u v : ℝ → ℝ} (hyp : SelfAdjointHyp T p q)
    (hu : IsSolution T p q 0 u) (hv : IsSolution T p q 0 v)
    (hW : ∀ t ∈ T.kappa, wronskian T u v t ≠ 0) :
    IsCauchyFunction T p q (cauchyFormula T p u v) := by
  sorry

/-- Uniqueness of the Cauchy function (by Theorem 4.5), where it is determined: for
`s ∈ T^{κ²}` on all of `T`, and for any `s ∈ T^κ` at `t ≥ σ(s)`. -/
theorem IsCauchyFunction.unique {p q : ℝ → ℝ} {K K' : ℝ → ℝ → ℝ} (hyp : SelfAdjointHyp T p q)
    (hK : IsCauchyFunction T p q K) (hK' : IsCauchyFunction T p q K') {s : ℝ} (hs : s ∈ T.kappa)
    {t : ℝ} (ht : t ∈ T) (hst : s ∈ kappa2 T ∨ T.σ s ≤ t) : K t s = K' t s := by
  sorry

/-- **Theorem 4.33** (uniqueness form). Every Cauchy function is given by (4.15). -/
theorem IsCauchyFunction.eq_cauchyFormula {p q u v : ℝ → ℝ} {K : ℝ → ℝ → ℝ}
    (hyp : SelfAdjointHyp T p q) (hK : IsCauchyFunction T p q K)
    (hu : IsSolution T p q 0 u) (hv : IsSolution T p q 0 v)
    (hW : ∀ t ∈ T.kappa, wronskian T u v t ≠ 0) {s : ℝ} (hs : s ∈ T.kappa) {t : ℝ} (ht : t ∈ T)
    (hst : s ∈ kappa2 T ∨ T.σ s ≤ t) :
    K t s = cauchyFormula T p u v t s :=
  hK.unique hyp (isCauchyFunction_cauchyFormula hyp hu hv hW) hs ht hst

/-- The Cauchy function exists (by Theorem 4.5 and Theorem 4.33). -/
theorem exists_isCauchyFunction {p q : ℝ → ℝ} (hyp : SelfAdjointHyp T p q) :
    ∃ K, IsCauchyFunction T p q K := by
  sorry

/-- **Example 4.22** (Exercise 4.23). If `q = 0`, the Cauchy function of `(p x^Δ)^Δ = 0` is
`x(t, s) = ∫_{σ(s)}^t Δτ / p(τ)`. -/
theorem isCauchyFunction_integral_inv {p : ℝ → ℝ} (hyp : SelfAdjointHyp T p 0) :
    IsCauchyFunction T p 0 (fun t s ↦ T.deltaIntegral (fun τ ↦ 1 / p τ) (T.σ s) t) := by
  sorry

/-- **Example 4.22.** `x(t, s) = t - σ(s)` is the Cauchy function of `x^ΔΔ = 0`. -/
theorem isCauchyFunction_sub_sigma : IsCauchyFunction T 1 0 (fun t s ↦ t - T.σ s) := by
  sorry

/-- **Exercise 4.34.** For `a ∈ T`, `u = 1` and `v(t) = ∫_a^t Δτ / p(τ)` are linearly
independent solutions of `(p x^Δ)^Δ = 0`. -/
theorem fundamental_integral_inv {p : ℝ → ℝ} (hyp : SelfAdjointHyp T p 0) {a : ℝ} (ha : a ∈ T) :
    IsSolution T p 0 0 (fun _ ↦ 1) ∧
      IsSolution T p 0 0 (fun t ↦ T.deltaIntegral (fun τ ↦ 1 / p τ) a t) ∧
      ∀ t ∈ T.kappa,
        wronskian T (fun _ ↦ 1) (fun t ↦ T.deltaIntegral (fun τ ↦ 1 / p τ) a t) t ≠ 0 := by
  sorry

/-- **Theorem 4.24** (variation of constants formula). Let `f ∈ C_rd`, `a ∈ T^κ` and let `K` be
the Cauchy function of (4.1). Then `x(t) = ∫_a^t K(t, s) f(s) Δs` solves the initial value
problem `Lx = f`, `x(a) = 0`, `x^Δ(a) = 0`. -/
theorem variationOfConstants {p q f : ℝ → ℝ} {K : ℝ → ℝ → ℝ} (hyp : SelfAdjointHyp T p q)
    (hK : IsCauchyFunction T p q K) (hf : T.IsRdContinuous f) {a : ℝ} (ha : a ∈ T.kappa) :
    IsSolution T p q f (fun t ↦ T.deltaIntegral (fun s ↦ K t s * f s) a t) ∧
      T.deltaIntegral (fun s ↦ K a s * f s) a a = 0 ∧
      T.deltaDeriv (fun t ↦ T.deltaIntegral (fun s ↦ K t s * f s) a t) a = 0 := by
  sorry

/-- **Theorem 4.26** (comparison theorem for initial value problems). Assume the Cauchy function
satisfies `K(t, s) ≥ 0` for `t ≥ σ(s)`. Let `a ∈ T^κ`, `b ∈ T^{κ²}` with `a ≤ b`. If
`u, v ∈ 𝔻` satisfy `Lu ≥ Lv` on `[a, b]`, `u(a) = v(a)` and `u^Δ(a) = v^Δ(a)`, then
`u ≥ v` on `[a, σ²(b)]`. -/
theorem comparison_ivp {p q u v : ℝ → ℝ} {K : ℝ → ℝ → ℝ} (hyp : SelfAdjointHyp T p q)
    (hK : IsCauchyFunction T p q K)
    (hKnn : ∀ s ∈ T.kappa, ∀ t ∈ T, T.σ s ≤ t → 0 ≤ K t s)
    (hu : IsInD T p u) (hv : IsInD T p v) {a b : ℝ} (ha : a ∈ T.kappa) (hb : b ∈ kappa2 T)
    (hab : a ≤ b) (hL : ∀ t ∈ T, a ≤ t → t ≤ b → L T p q v t ≤ L T p q u t)
    (h0 : u a = v a) (h1 : T.deltaDeriv u a = T.deltaDeriv v a) :
    ∀ t ∈ T, a ≤ t → t ≤ T.σ (T.σ b) → v t ≤ u t := by
  sorry

end BPCh4
