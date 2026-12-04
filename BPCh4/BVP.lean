/-
Copyright (c) 2026 John M. Davis. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: John M. Davis
-/
import BPCh4.Cauchy
import BPCh4.Disconjugacy

/-!
# Boundary value problems and Green's functions (Bohner & Peterson, §4.4)

We consider (4.34) `Lx = 0`, `αx(a) - βx^Δ(a) = 0`, `γx(σ²(b)) + δx^Δ(σ(b)) = 0` on
`[a, σ²(b)]`, where `a ≤ b`, `a ∈ T`, `b ∈ T^{κ²}`.

## Main definitions

* `BPCh4.HasOnlyTrivialSolution T p q B₁ B₂`: the homogeneous problem `Lx = 0`, `B₁ x = 0`,
  `B₂ x = 0` has only the trivial solution.
* `BPCh4.IsGreenFunction T p q a b B₁ B₂ G`: `x(t) = ∫_a^{σ(b)} G(t, s) h(s) Δs` solves
  `Lx = h` on `[a, b]`, `B₁ x = B₂ x = 0` for every `h ∈ C_rd`.
* `BPCh4.greenFun K U`: `G(t, s) = U(t, s)` for `t ≤ s`, `U(t, s) + K(t, s)` for `t ≥ σ(s)`.
* `BPCh4.IsDisfocalOn T p q a b` (Definition 4.85).

## Main statements

* `BPCh4.bvp_existsUnique` (Theorem 4.67), `BPCh4.hasOnlyTrivial_q_zero_iff` (Exercise 4.69).
* `BPCh4.isGreenFunction_greenFun` (Theorem 4.70), `BPCh4.greenFun_jump` (Exercise 4.71),
  `BPCh4.L_greenFun_isolated` (Exercise 4.72).
* `BPCh4.isGreenFunction_phi_psi`, `BPCh4.green_symm` (Theorem 4.73).
* `BPCh4.isGreenFunction_conjugate` (Corollary 4.74), `BPCh4.isGreenFunction_conjugate_q_zero`
  (Corollary 4.75), `BPCh4.isGreenFunction_conjugate_one` (Corollary 4.76).
* `BPCh4.greenFun_conjugate_neg` (Theorem 4.80), `BPCh4.comparison_conjugate` (Theorem 4.81).
* `BPCh4.isGreenFunction_focal` (Corollary 4.82), `BPCh4.isGreenFunction_focal_q_zero`
  (Corollary 4.83), `BPCh4.isGreenFunction_focal_one` (Corollary 4.84),
  `BPCh4.comparison_focal` (Corollary 4.86).

## Implementation notes

* Boundary conditions are given as maps `B : (ℝ → ℝ) → ℝ`.
* Theorem 4.73: the symmetry is `G(σ(t), s) = G(σ(s), t)` for `s, t ∈ [a, b]`. The text extract
  reads `G(t, σ(s)) = G(σ(s), t)`, which fails already on `T = ℤ`; the proof's own formula
  (4.39) gives the version stated here.
* Theorem 4.80: strict negativity `G(t, s) < 0` for `t ∈ (a, σ²(b))`, `s ∈ (a, b)` fails when
  `σ(s) = σ²(b)` (e.g. `T = {0, 1} ∪ [2, 3]`, `a = 0`, `b = 2`, `s = 1`, `x^ΔΔ = 0`: then
  `G(1, 1) = 0` by Corollary 4.76). We add the hypothesis `σ(s) < σ²(b)`; `G ≤ 0` holds on the
  whole square.
* Theorem 4.81 and Corollary 4.86 are stated with the inequalities of the text extract of
  Corollary 4.86: `Lu ≤ Lv`, `u ≥ v` at the boundary ⇒ `u ≥ v`.
* Definition 4.85: a generalized zero of `x^Δ` at `t` means `x^Δ(t) = 0` or `t` is
  left-scattered and `x^Δ(ρ(t)) x^Δ(t) < 0`. The disfocality condition is stated for a
  generalized zero `t₁ ∈ [a, σ²(b)]` of `x` followed by (`t₁ ≤ t₂`) a generalized zero
  `t₂ ∈ [a, σ(b)]` of `x^Δ`. The book omits the proof of Corollary 4.86.
-/

open Set Filter Topology

namespace BPCh4

open TimeScale BPCh3

variable (T : TimeScale)

/-- The homogeneous problem `Lx = 0`, `B₁ x = 0`, `B₂ x = 0` has only the trivial solution. -/
def HasOnlyTrivialSolution (p q : ℝ → ℝ) (B₁ B₂ : (ℝ → ℝ) → ℝ) : Prop :=
  ∀ x, IsSolution T p q 0 x → B₁ x = 0 → B₂ x = 0 → ∀ t ∈ T, x t = 0

/-- `G` is a Green's function for `Lx = h`, `B₁ x = B₂ x = 0` on `[a, σ²(b)]`. -/
def IsGreenFunction (p q : ℝ → ℝ) (a b : ℝ) (B₁ B₂ : (ℝ → ℝ) → ℝ) (G : ℝ → ℝ → ℝ) : Prop :=
  ∀ h, T.IsRdContinuous h →
    IsSolutionOn T p q h (fun t ↦ T.deltaIntegral (fun s ↦ G t s * h s) a (T.σ b)) a b ∧
      B₁ (fun t ↦ T.deltaIntegral (fun s ↦ G t s * h s) a (T.σ b)) = 0 ∧
      B₂ (fun t ↦ T.deltaIntegral (fun s ↦ G t s * h s) a (T.σ b)) = 0

/-- The general two point boundary operators of (4.34). -/
noncomputable def bcLeft (α β a : ℝ) (x : ℝ → ℝ) : ℝ :=
  α * x a - β * T.deltaDeriv x a

noncomputable def bcRight (γ δ b : ℝ) (x : ℝ → ℝ) : ℝ :=
  γ * x (T.σ (T.σ b)) + δ * T.deltaDeriv x (T.σ b)

/-- `G(t, s) = U(t, s)` if `t ≤ s` and `G(t, s) = U(t, s) + K(t, s)` if `t > s` (`t ≥ σ(s)`). -/
noncomputable def greenFun (K U : ℝ → ℝ → ℝ) (t s : ℝ) : ℝ :=
  if t ≤ s then U t s else U t s + K t s

/-- A generalized zero of `x^Δ` at `t`. -/
def HasGenZeroDerivAt (x : ℝ → ℝ) (t : ℝ) : Prop :=
  T.deltaDeriv x t = 0 ∨
    (T.IsLeftScattered t ∧ T.deltaDeriv x (T.ρ t) * T.deltaDeriv x t < 0)

/-- **Definition 4.85.** (4.1) is *disfocal* on `[a, σ²(b)]` if no nontrivial solution has a
generalized zero in `[a, σ²(b)]` followed by a generalized zero of `x^Δ` in `[a, σ(b)]`. -/
def IsDisfocalOn (p q : ℝ → ℝ) (a b : ℝ) : Prop :=
  ∀ x, IsSolution T p q 0 x →
    (∃ t₁ t₂, t₁ ≤ t₂ ∧ IsGenZeroIn T p x a (T.σ (T.σ b)) t₁ ∧ t₂ ∈ T ∧ a ≤ t₂ ∧
      t₂ ≤ T.σ b ∧ HasGenZeroDerivAt T x t₂) →
      ∀ t ∈ T, x t = 0

variable {T}

/-- **Theorem 4.67.** If the homogeneous problem (4.34) has only the trivial solution, then for
`h ∈ C_rd` and constants `A, B` the problem (4.35) `Lx = h`, `αx(a) - βx^Δ(a) = A`,
`γx(σ²(b)) + δx^Δ(σ(b)) = B` has a solution, unique on `[a, σ²(b)]`. -/
theorem bvp_existsUnique {p q h : ℝ → ℝ} (hyp : SelfAdjointHyp T p q) (hh : T.IsRdContinuous h)
    {a b α β γ δ : ℝ} (ha : a ∈ T.kappa) (hb : b ∈ kappa2 T) (hab : a ≤ b)
    (htriv : HasOnlyTrivialSolution T p q (bcLeft T α β a) (bcRight T γ δ b)) (A B : ℝ) :
    ∃ x, IsSolution T p q h x ∧ bcLeft T α β a x = A ∧ bcRight T γ δ b x = B ∧
      ∀ y, IsSolutionOn T p q h y a b → bcLeft T α β a y = A → bcRight T γ δ b y = B →
        ∀ t ∈ T, a ≤ t → t ≤ T.σ (T.σ b) → y t = x t := by
  sorry

/-- **Exercise 4.69.** For `q = 0`, (4.34) has only the trivial solution if and only if
`D = αγ ∫_a^{σ²(b)} Δs / p(s) + βγ / p(a) + αδ / p(σ(b)) ≠ 0`. -/
theorem hasOnlyTrivial_q_zero_iff {p : ℝ → ℝ} (hyp : SelfAdjointHyp T p 0) {a b α β γ δ : ℝ}
    (ha : a ∈ T.kappa) (hb : b ∈ kappa2 T) (hab : a ≤ b) :
    HasOnlyTrivialSolution T p 0 (bcLeft T α β a) (bcRight T γ δ b) ↔
      α * γ * T.deltaIntegral (fun s ↦ 1 / p s) a (T.σ (T.σ b)) + β * γ / p a +
        α * δ / p (T.σ b) ≠ 0 := by
  sorry

/-- **Theorem 4.70** (Green's function for general two point BVPs). Assume (4.34) has only the
trivial solution, let `K` be the Cauchy function, and for `s ∈ [a, b]` let `U(·, s)` solve
(4.38): `L U(·, s) = 0`, `αU(a, s) - βU^Δ(a, s) = 0`,
`γU(σ²(b), s) + δU^Δ(σ(b), s) = -γK(σ²(b), s) - δK^Δ(σ(b), s)`. Then `V = U + K` solves (4.1)
and satisfies the second boundary condition, and `G = greenFun K U` is a Green's function. -/
theorem isGreenFunction_greenFun {p q : ℝ → ℝ} {K U : ℝ → ℝ → ℝ} (hyp : SelfAdjointHyp T p q)
    {a b α β γ δ : ℝ} (ha : a ∈ T.kappa) (hb : b ∈ kappa2 T) (hab : a ≤ b)
    (htriv : HasOnlyTrivialSolution T p q (bcLeft T α β a) (bcRight T γ δ b))
    (hK : IsCauchyFunction T p q K)
    (hU : ∀ s ∈ T, a ≤ s → s ≤ b → IsSolution T p q 0 (fun t ↦ U t s) ∧
      bcLeft T α β a (fun t ↦ U t s) = 0 ∧
      bcRight T γ δ b (fun t ↦ U t s) = -bcRight T γ δ b (fun t ↦ K t s)) :
    (∀ s ∈ T, a ≤ s → s ≤ b → IsSolution T p q 0 (fun t ↦ U t s + K t s) ∧
      bcRight T γ δ b (fun t ↦ U t s + K t s) = 0) ∧
    IsGreenFunction T p q a b (bcLeft T α β a) (bcRight T γ δ b) (greenFun K U) := by
  sorry

/-- **Exercise 4.71** (jump condition). At a right-dense `s ∈ (a, σ²(b))`,
`G^Δ(s⁺, s) - G^Δ(s⁻, s) = 1 / p(s)`, i.e. `V^Δ(s, s) - U^Δ(s, s) = 1 / p(s)`. -/
theorem greenFun_jump {p q : ℝ → ℝ} {K U : ℝ → ℝ → ℝ} (hyp : SelfAdjointHyp T p q)
    (hK : IsCauchyFunction T p q K) {s : ℝ} (hs : s ∈ T.kappa) (hσ : T.σ s = s)
    (hU : IsSolution T p q 0 (fun t ↦ U t s)) :
    T.deltaDeriv (fun t ↦ U t s + K t s) s - T.deltaDeriv (fun t ↦ U t s) s = 1 / p s := by
  sorry

/-- **Exercise 4.72.** If every point of `T` is isolated, then Green's function of
Theorem 4.70 satisfies `L G(·, s)(t) = δ_{ts} / μ(t)` for `s, t ∈ [a, b]`. -/
theorem L_greenFun_isolated {p q : ℝ → ℝ} {K U : ℝ → ℝ → ℝ} (hyp : SelfAdjointHyp T p q)
    (hiso : ∀ t ∈ T, T.IsIsolated t) {a b α β γ δ : ℝ} (ha : a ∈ T.kappa) (hb : b ∈ kappa2 T)
    (hab : a ≤ b) (hK : IsCauchyFunction T p q K)
    (hU : ∀ s ∈ T, a ≤ s → s ≤ b → IsSolution T p q 0 (fun t ↦ U t s)) {s t : ℝ} (hs : s ∈ T)
    (has : a ≤ s) (hsb : s ≤ b) (ht : t ∈ T) (hat : a ≤ t) (htb : t ≤ b) :
    L T p q (fun r ↦ greenFun K U r s) t = if t = s then 1 / T.μ t else 0 := by
  sorry

/-- **Theorem 4.73.** Assume (4.34) has only the trivial solution. Let `φ` solve (4.1) with
`φ(a) = β`, `φ^Δ(a) = α`, and `ψ` solve (4.1) with `ψ(σ²(b)) = δ`, `ψ^Δ(σ(b)) = -γ`, and let
`c = p W(φ, ψ)` (a nonzero constant). Then (4.39)
`G(t, s) = φ(t) ψ(σ(s)) / c` for `t ≤ s`, `G(t, s) = ψ(t) φ(σ(s)) / c` for `t ≥ σ(s)` is a
Green's function for (4.34). -/
theorem isGreenFunction_phi_psi {p q φ ψ : ℝ → ℝ} (hyp : SelfAdjointHyp T p q)
    {a b α β γ δ : ℝ} (ha : a ∈ T.kappa) (hb : b ∈ kappa2 T) (hab : a ≤ b)
    (htriv : HasOnlyTrivialSolution T p q (bcLeft T α β a) (bcRight T γ δ b))
    (hφ : IsSolution T p q 0 φ) (hφa : φ a = β) (hφa' : T.deltaDeriv φ a = α)
    (hψ : IsSolution T p q 0 ψ) (hψb : ψ (T.σ (T.σ b)) = δ) (hψb' : T.deltaDeriv ψ (T.σ b) = -γ) :
    lagrangeBracket T p φ ψ a ≠ 0 ∧
    IsGreenFunction T p q a b (bcLeft T α β a) (bcRight T γ δ b)
      (fun t s ↦ if t ≤ s then φ t * ψ (T.σ s) / lagrangeBracket T p φ ψ a
        else ψ t * φ (T.σ s) / lagrangeBracket T p φ ψ a) := by
  sorry

/-- **Theorem 4.73** (symmetry). The Green's function (4.39) satisfies
`G(σ(t), s) = G(σ(s), t)` for `s, t ∈ [a, b]`. -/
theorem green_symm {φ ψ : ℝ → ℝ} (c : ℝ) {s t : ℝ} (hs : s ∈ T) (ht : t ∈ T) :
    let G : ℝ → ℝ → ℝ := fun t s ↦ if t ≤ s then φ t * ψ (T.σ s) / c else ψ t * φ (T.σ s) / c
    G (T.σ t) s = G (T.σ s) t := by
  sorry

/-- **Corollary 4.74** (Green's function for the conjugate problem). Assume
(4.40) `Lx = 0`, `x(a) = x(σ²(b)) = 0` has only the trivial solution, and for `s ∈ [a, b]` let
`U(·, s)` solve `L U(·, s) = 0`, `U(a, s) = 0`, `U(σ²(b), s) = -K(σ²(b), s)`. Then
`G = greenFun K U` is a Green's function for (4.40), and `V(σ²(b), s) = 0`. -/
theorem isGreenFunction_conjugate {p q : ℝ → ℝ} {K U : ℝ → ℝ → ℝ} (hyp : SelfAdjointHyp T p q)
    {a b : ℝ} (ha : a ∈ T.kappa) (hb : b ∈ kappa2 T) (hab : a ≤ b)
    (htriv : HasOnlyTrivialSolution T p q (fun x ↦ x a) (fun x ↦ x (T.σ (T.σ b))))
    (hK : IsCauchyFunction T p q K)
    (hU : ∀ s ∈ T, a ≤ s → s ≤ b → IsSolution T p q 0 (fun t ↦ U t s) ∧ U a s = 0 ∧
      U (T.σ (T.σ b)) s = -K (T.σ (T.σ b)) s) :
    (∀ s ∈ T, a ≤ s → s ≤ b → IsSolution T p q 0 (fun t ↦ U t s + K t s) ∧
      U (T.σ (T.σ b)) s + K (T.σ (T.σ b)) s = 0) ∧
    IsGreenFunction T p q a b (fun x ↦ x a) (fun x ↦ x (T.σ (T.σ b))) (greenFun K U) := by
  sorry

/-- **Corollary 4.75.** For `q = 0` (and `∫_a^{σ²(b)} Δτ / p(τ) ≠ 0`, Exercise 4.69), Green's
function of the conjugate problem (4.40) is
`G(t, s) = -(∫_a^t Δτ/p)(∫_{σ(s)}^{σ²(b)} Δτ/p) / ∫_a^{σ²(b)} Δτ/p` for `t ≤ s` and
`G(t, s) = -(∫_a^{σ(s)} Δτ/p)(∫_t^{σ²(b)} Δτ/p) / ∫_a^{σ²(b)} Δτ/p` for `t ≥ σ(s)`. -/
theorem isGreenFunction_conjugate_q_zero {p : ℝ → ℝ} (hyp : SelfAdjointHyp T p 0) {a b : ℝ}
    (ha : a ∈ T.kappa) (hb : b ∈ kappa2 T) (hab : a ≤ b)
    (hD : T.deltaIntegral (fun τ ↦ 1 / p τ) a (T.σ (T.σ b)) ≠ 0) :
    IsGreenFunction T p 0 a b (fun x ↦ x a) (fun x ↦ x (T.σ (T.σ b))) (fun t s ↦
      if t ≤ s then
        -(T.deltaIntegral (fun τ ↦ 1 / p τ) a t *
          T.deltaIntegral (fun τ ↦ 1 / p τ) (T.σ s) (T.σ (T.σ b))) /
          T.deltaIntegral (fun τ ↦ 1 / p τ) a (T.σ (T.σ b))
      else
        -(T.deltaIntegral (fun τ ↦ 1 / p τ) a (T.σ s) *
          T.deltaIntegral (fun τ ↦ 1 / p τ) t (T.σ (T.σ b))) /
          T.deltaIntegral (fun τ ↦ 1 / p τ) a (T.σ (T.σ b))) := by
  sorry

/-- **Corollary 4.76.** Green's function of `x^ΔΔ = 0`, `x(a) = x(σ²(b)) = 0` is
`G(t, s) = -(t - a)(σ²(b) - σ(s)) / (σ²(b) - a)` for `t ≤ s` and
`G(t, s) = -(σ(s) - a)(σ²(b) - t) / (σ²(b) - a)` for `t ≥ σ(s)`. -/
theorem isGreenFunction_conjugate_one {a b : ℝ} (ha : a ∈ T.kappa) (hb : b ∈ kappa2 T)
    (hab : a ≤ b) :
    IsGreenFunction T 1 0 a b (fun x ↦ x a) (fun x ↦ x (T.σ (T.σ b))) (fun t s ↦
      if t ≤ s then -((t - a) * (T.σ (T.σ b) - T.σ s)) / (T.σ (T.σ b) - a)
      else -((T.σ s - a) * (T.σ (T.σ b) - t)) / (T.σ (T.σ b) - a)) := by
  sorry

/-- **Theorem 4.80.** Let `p > 0` and let (4.1) be disconjugate on `[a, σ²(b)]`. Then the
conjugate problem (4.40) has only the trivial solution, and its Green's function (Corollary 4.74)
satisfies `G ≤ 0` on `[a, σ²(b)] × [a, b]`, and `G(t, s) < 0` for `t ∈ (a, σ²(b))`,
`s ∈ (a, b)` with `σ(s) < σ²(b)`. -/
theorem greenFun_conjugate_neg {p q : ℝ → ℝ} {K U : ℝ → ℝ → ℝ} (hyp : SelfAdjointHyp T p q)
    (hp : ∀ t ∈ T, 0 < p t) {a b : ℝ} (ha : a ∈ T.kappa) (hb : b ∈ kappa2 T) (hab : a ≤ b)
    (hdis : IsDisconjugateOn T p q a (T.σ (T.σ b))) (hK : IsCauchyFunction T p q K)
    (hU : ∀ s ∈ T, a ≤ s → s ≤ b → IsSolution T p q 0 (fun t ↦ U t s) ∧ U a s = 0 ∧
      U (T.σ (T.σ b)) s = -K (T.σ (T.σ b)) s) :
    HasOnlyTrivialSolution T p q (fun x ↦ x a) (fun x ↦ x (T.σ (T.σ b))) ∧
    (∀ t ∈ T, ∀ s ∈ T, a ≤ t → t ≤ T.σ (T.σ b) → a ≤ s → s ≤ b → greenFun K U t s ≤ 0) ∧
    ∀ t ∈ T, ∀ s ∈ T, a < t → t < T.σ (T.σ b) → a < s → s < b → T.σ s < T.σ (T.σ b) →
      greenFun K U t s < 0 := by
  sorry

/-- **Theorem 4.81** (comparison theorem for conjugate BVPs). Let `p > 0` and let (4.1) be
disconjugate on `[a, σ²(b)]`. If `u, v ∈ 𝔻` satisfy `Lu ≤ Lv` on `[a, b]`, `u(a) ≥ v(a)` and
`u(σ²(b)) ≥ v(σ²(b))`, then `u ≥ v` on `[a, σ²(b)]`. -/
theorem comparison_conjugate {p q u v : ℝ → ℝ} (hyp : SelfAdjointHyp T p q)
    (hp : ∀ t ∈ T, 0 < p t) {a b : ℝ} (ha : a ∈ T.kappa) (hb : b ∈ kappa2 T) (hab : a ≤ b)
    (hdis : IsDisconjugateOn T p q a (T.σ (T.σ b))) (hu : IsInD T p u) (hv : IsInD T p v)
    (hL : ∀ t ∈ T, a ≤ t → t ≤ b → L T p q u t ≤ L T p q v t) (ha' : v a ≤ u a)
    (hb' : v (T.σ (T.σ b)) ≤ u (T.σ (T.σ b))) :
    ∀ t ∈ T, a ≤ t → t ≤ T.σ (T.σ b) → v t ≤ u t := by
  sorry

/-- **Corollary 4.82** (Green's function for focal BVPs). Assume (4.43) `Lx = 0`,
`x(a) = x^Δ(σ(b)) = 0` has only the trivial solution, and for `s ∈ [a, b]` let `U(·, s)` solve
`L U(·, s) = 0`, `U(a, s) = 0`, `U^Δ(σ(b), s) = -K^Δ(σ(b), s)`. Then `G = greenFun K U` is a
Green's function for (4.43). -/
theorem isGreenFunction_focal {p q : ℝ → ℝ} {K U : ℝ → ℝ → ℝ} (hyp : SelfAdjointHyp T p q)
    {a b : ℝ} (ha : a ∈ T.kappa) (hb : b ∈ kappa2 T) (hab : a ≤ b)
    (htriv : HasOnlyTrivialSolution T p q (fun x ↦ x a) (fun x ↦ T.deltaDeriv x (T.σ b)))
    (hK : IsCauchyFunction T p q K)
    (hU : ∀ s ∈ T, a ≤ s → s ≤ b → IsSolution T p q 0 (fun t ↦ U t s) ∧ U a s = 0 ∧
      T.deltaDeriv (fun t ↦ U t s) (T.σ b) = -T.deltaDeriv (fun t ↦ K t s) (T.σ b)) :
    IsGreenFunction T p q a b (fun x ↦ x a) (fun x ↦ T.deltaDeriv x (T.σ b)) (greenFun K U) := by
  sorry

/-- **Corollary 4.83.** Green's function of the focal problem (4.43) with `q = 0` is
`G(t, s) = -∫_a^t Δτ / p(τ)` for `t ≤ s` and `G(t, s) = -∫_a^{σ(s)} Δτ / p(τ)` for `t ≥ σ(s)`. -/
theorem isGreenFunction_focal_q_zero {p : ℝ → ℝ} (hyp : SelfAdjointHyp T p 0) {a b : ℝ}
    (ha : a ∈ T.kappa) (hb : b ∈ kappa2 T) (hab : a ≤ b) :
    IsGreenFunction T p 0 a b (fun x ↦ x a) (fun x ↦ T.deltaDeriv x (T.σ b)) (fun t s ↦
      if t ≤ s then -T.deltaIntegral (fun τ ↦ 1 / p τ) a t
      else -T.deltaIntegral (fun τ ↦ 1 / p τ) a (T.σ s)) := by
  sorry

/-- **Corollary 4.84.** Green's function of `x^ΔΔ = 0`, `x(a) = x^Δ(σ(b)) = 0` is
`G(t, s) = a - t` for `t ≤ s` and `G(t, s) = a - σ(s)` for `t ≥ σ(s)`. -/
theorem isGreenFunction_focal_one {a b : ℝ} (ha : a ∈ T.kappa) (hb : b ∈ kappa2 T)
    (hab : a ≤ b) :
    IsGreenFunction T 1 0 a b (fun x ↦ x a) (fun x ↦ T.deltaDeriv x (T.σ b))
      (fun t s ↦ if t ≤ s then a - t else a - T.σ s) := by
  sorry

/-- **Corollary 4.86** (comparison theorem for focal BVPs). Let `p > 0` and let (4.1) be
disfocal on `[a, σ²(b)]`. If `u, v ∈ 𝔻` satisfy `Lu ≤ Lv` on `[a, b]`, `u(a) ≥ v(a)` and
`u^Δ(σ(b)) ≥ v^Δ(σ(b))`, then `u ≥ v` on `[a, σ²(b)]`. -/
theorem comparison_focal {p q u v : ℝ → ℝ} (hyp : SelfAdjointHyp T p q)
    (hp : ∀ t ∈ T, 0 < p t) {a b : ℝ} (ha : a ∈ T.kappa) (hb : b ∈ kappa2 T) (hab : a ≤ b)
    (hdis : IsDisfocalOn T p q a b) (hu : IsInD T p u) (hv : IsInD T p v)
    (hL : ∀ t ∈ T, a ≤ t → t ≤ b → L T p q u t ≤ L T p q v t) (ha' : v a ≤ u a)
    (hb' : T.deltaDeriv v (T.σ b) ≤ T.deltaDeriv u (T.σ b)) :
    ∀ t ∈ T, a ≤ t → t ≤ T.σ (T.σ b) → v t ≤ u t := by
  sorry

end BPCh4
