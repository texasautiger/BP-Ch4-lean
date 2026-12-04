/-
Copyright (c) 2026 John M. Davis. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: John M. Davis
-/
import BPCh4.Eigenvalue.Basic

/-!
# Picone's identity for eigenvalue problems (Bohner & Peterson, Theorems 4.101 and 4.102)

For `α ∈ ℝ` the book writes `α† = 1/α` if `α ≠ 0` and `α† = 0` if `α = 0`; this is Lean's
`α⁻¹`.

## Main statements

* `BPCh4.SLProblem.picone` (Theorem 4.101).
* `BPCh4.SLProblem.extended_picone` (Theorem 4.102, extended Picone identity).

## Implementation notes

* Theorem 4.101 (rebuilt from the last lines of its proof): if `x` solves `L(x) + λx^σ = 0`,
  `y ∈ 𝔻`, and `x(t) = 0 ⇒ y(t) = 0`, `x(σ(t)) = 0 ⇒ y(σ(t)) = 0`, then at `t ∈ [ρ(a), ρ(b)]`
  `[y x† W(y, x)]^Δ = -y^σ {L(y) + λy^σ} - (x x^σ)† W²(y, x)`.
* Theorem 4.102: the boundary term `𝒯` is lost in the text extract. From the proof,
  `𝒯(t) = X(t) x†(t) W(X, x)(t) + W(x̂, y)(t)`.
-/

open Set Filter Topology

namespace BPCh4

open TimeScale BPCh3

namespace SLProblem

variable {T : TimeScale} (P : SLProblem T)

/-- **Theorem 4.101** (Picone's identity). -/
theorem picone {lam : ℝ} {x y : ℝ → ℝ} (hx : IsSolution T 1 (fun t ↦ P.q t + lam) 0 x)
    (hy : IsInD T 1 y) {t : ℝ} (ht : t ∈ T) (hat : T.ρ P.a ≤ t) (htb : t ≤ T.ρ P.b)
    (hker : x t = 0 → y t = 0) (hkerσ : x (T.σ t) = 0 → y (T.σ t) = 0) :
    T.HasDeltaDerivAt (fun s ↦ y s * (x s)⁻¹ * wronskian T y x s)
      (-(y (T.σ t) * (L T 1 P.q y t + lam * y (T.σ t))) -
        (x t * x (T.σ t))⁻¹ * wronskian T y x t ^ 2) t := by
  sorry

/-- **Theorem 4.102** (extended Picone identity). Let `x` solve `L(x) + λx^σ = 0` and
`x_ν` solve `L(x_ν) + ρ_ν x_ν^σ = 0` (`ν < k`), with `x_ν^σ` orthonormal. Let `y ∈ 𝔻` with
`y^σ ⊥ x_ν^σ`, `x̂ = ∑ β_ν x_ν`, `X = y + x̂`, and `x(t) = 0 ⇒ X(t) = 0` on `[ρ(a), b]`. Then
`-⟨L(y) + λy^σ, y^σ⟩ = ∫_{ρ(a)}^b (x x^σ)† W²(X, x) Δt + ∑ β_ν² (λ - ρ_ν) + 𝒯(b) - 𝒯(ρ(a))`
with `𝒯 = bdry = X x† W(X, x) + W(x̂, y)`. -/
theorem extended_picone {k : ℕ} {lam : ℝ} {x y : ℝ → ℝ} {xs : Fin k → ℝ → ℝ}
    {ρs βs : Fin k → ℝ} (hx : IsSolution T 1 (fun t ↦ P.q t + lam) 0 x)
    (hxs : ∀ i, IsSolution T 1 (fun t ↦ P.q t + ρs i) 0 (xs i)) (hy : IsInD T 1 y)
    (horth : ∀ i, P.inner (fun t ↦ y (T.σ t)) (fun t ↦ xs i (T.σ t)) = 0)
    (hon : ∀ i j, P.inner (fun t ↦ xs i (T.σ t)) (fun t ↦ xs j (T.σ t)) = if i = j then 1 else 0)
    (hker : ∀ t ∈ T, T.ρ P.a ≤ t → t ≤ P.b → x t = 0 →
      y t + ∑ i, βs i * xs i t = 0) :
    let xh : ℝ → ℝ := fun t ↦ ∑ i, βs i * xs i t
    let X : ℝ → ℝ := fun t ↦ y t + xh t
    let bdry : ℝ → ℝ := fun t ↦ X t * (x t)⁻¹ * wronskian T X x t + wronskian T xh y t;
    -P.inner (fun t ↦ L T 1 P.q y t + lam * y (T.σ t)) (fun t ↦ y (T.σ t)) =
      T.deltaIntegral (fun t ↦ (x t * x (T.σ t))⁻¹ * wronskian T X x t ^ 2) (T.ρ P.a) P.b +
        ∑ i, βs i ^ 2 * (lam - ρs i) + bdry P.b - bdry (T.ρ P.a) := by
  sorry

end SLProblem

end BPCh4
