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

/-- The Wronskian of `y ∈ 𝔻` and a solution `x` of `L(x) + λx^σ = 0`:
`W(y, x)^Δ = -x^σ {L(y) + λy^σ}` on `T^{κ²}`. -/
theorem hasDeltaDerivAt_wronskian {lam : ℝ} {x y : ℝ → ℝ}
    (hx : IsSolution T 1 (fun t ↦ P.q t + lam) 0 x) (hy : IsInD T 1 y) {t : ℝ}
    (ht : t ∈ kappa2 T) :
    T.HasDeltaDerivAt (wronskian T y x)
      (-(x (T.σ t) * (L T 1 P.q y t + lam * y (T.σ t)))) t := by
  have h := lagrange_identity (q := P.q) hy hx.1 ht
  have e : lagrangeBracket T 1 y x = wronskian T y x := funext fun s ↦ by simp [lagrangeBracket]
  rw [e] at h
  have hL := hx.2 t ht
  simp only [L, Pi.zero_apply] at hL h ⊢
  convert h using 1
  linear_combination (-(y (T.σ t))) * hL

/-- Mean value estimate: `|f(s) - f(t) - c (s - t)| ≤ M |s - t|` if `|f^Δ - c| ≤ M` between
`s` and `t`. -/
theorem abs_sub_sub_le {f : ℝ → ℝ} (hf : IsInD T 1 f) {c M t s : ℝ} (ht : t ∈ T) (hs : s ∈ T)
    (hb : ∀ r ∈ T, min s t ≤ r → r < max s t → |T.deltaDeriv f r - c| ≤ M) :
    |f s - f t - c * (s - t)| ≤ M * |s - t| := by
  have hg : ∀ {u v : ℝ}, u ∈ T → v ∈ T → u ≤ v →
      (∀ r ∈ T, u ≤ r → r < v → |T.deltaDeriv f r - c| ≤ M) →
      |(f v - c * v) - (f u - c * u)| ≤ M * (v - u) := fun {u v} hu hv huv hb' ↦ by
    have := T.norm_sub_le_of_hasDeltaDerivAt (f := fun r ↦ f r - c * r) hu hv huv
      (fun r hr h1 h2 ↦ ⟨_, ((hf.1 r (T.mem_kappa_of_lt hr hv h2)).hasDeltaDerivAt).sub
        ((hasDeltaDerivAt_id T r).const_mul c), by
          rw [Real.norm_eq_abs, mul_one]; exact hb' r hr h1 h2⟩)
      (fun _ ↦ (hf.continuousOn v hv).sub (continuousWithinAt_const.mul continuousWithinAt_id))
    simpa only [Real.norm_eq_abs] using this
  rcases le_total s t with h | h
  · have := hg hs ht h (by simpa [min_eq_left h, max_eq_right h] using hb)
    rw [abs_of_nonpos (sub_nonpos.2 h)]
    rw [show f s - f t - c * (s - t) = -((f t - c * t) - (f s - c * s)) by ring, abs_neg]
    linarith
  · have := hg ht hs h (by simpa [min_eq_right h, max_eq_left h] using hb)
    rw [abs_of_nonneg (sub_nonneg.2 h)]
    rw [show f s - f t - c * (s - t) = (f s - c * s) - (f t - c * t) by ring]
    exact this

/-- Near a simple zero `t` of `x` with `y(t) = 0`, the quotient `y x†` is bounded. -/
theorem eventually_abs_mul_inv_le {x y : ℝ → ℝ} (hx : IsInD T 1 x) (hy : IsInD T 1 y) {t : ℝ}
    (ht : t ∈ T.kappa) (hx0 : x t = 0) (hy0 : y t = 0) (hd : T.deltaDeriv x t ≠ 0) :
    ∃ C, 0 ≤ C ∧ ∀ᶠ s in 𝓝[(T : Set ℝ)] t, |y s * (x s)⁻¹| ≤ C := by
  have htT := T.kappa_subset ht
  have hdpos : 0 < |T.deltaDeriv x t| := abs_pos.2 hd
  set K := |T.deltaDeriv y t| + 1 with hK
  have hK0 : 0 < K := by positivity
  obtain ⟨δ₁, hδ₁, h1⟩ := Metric.continuousWithinAt_iff.mp
    (continuousWithinAt_deltaDeriv hx ht) (|T.deltaDeriv x t| / 2) (by positivity)
  obtain ⟨δ₂, hδ₂, h2⟩ := Metric.continuousWithinAt_iff.mp
    (continuousWithinAt_deltaDeriv hy ht) 1 one_pos
  refine ⟨2 * K / |T.deltaDeriv x t|, by positivity, ?_⟩
  filter_upwards [self_mem_nhdsWithin,
    mem_nhdsWithin_of_mem_nhds (Metric.ball_mem_nhds t (lt_min hδ₁ hδ₂))] with s hs hst
  rw [Metric.mem_ball, Real.dist_eq, lt_min_iff] at hst
  have hr : ∀ r, min s t ≤ r → r < max s t → |r - t| < δ₁ ∧ |r - t| < δ₂ := by
    intro r hr1 hr2
    simp only [abs_lt] at hst
    have e1 := lt_min (show t - δ₁ < s by linarith [hst.1.1]) (show t - δ₁ < t by linarith)
    have e2 := lt_min (show t - δ₂ < s by linarith [hst.2.1]) (show t - δ₂ < t by linarith)
    have e3 := max_lt (show s < t + δ₁ by linarith [hst.1.2]) (show t < t + δ₁ by linarith)
    have e4 := max_lt (show s < t + δ₂ by linarith [hst.2.2]) (show t < t + δ₂ by linarith)
    exact ⟨by rw [abs_lt]; constructor <;> linarith, by rw [abs_lt]; constructor <;> linarith⟩
  have ex := abs_sub_sub_le hx htT hs (c := T.deltaDeriv x t) (M := |T.deltaDeriv x t| / 2)
    fun r hrT hr1 hr2 ↦ by
      have := h1 hrT (by rw [Real.dist_eq]; exact (hr r hr1 hr2).1)
      rw [Real.dist_eq] at this; exact this.le
  have ey := abs_sub_sub_le hy htT hs (c := 0) (M := K)
    fun r hrT hr1 hr2 ↦ by
      have := h2 hrT (by rw [Real.dist_eq]; exact (hr r hr1 hr2).2)
      rw [Real.dist_eq] at this
      rw [sub_zero]
      calc |T.deltaDeriv y r| = |(T.deltaDeriv y r - T.deltaDeriv y t) + T.deltaDeriv y t| := by
            ring_nf
        _ ≤ |T.deltaDeriv y r - T.deltaDeriv y t| + |T.deltaDeriv y t| := abs_add_le _ _
        _ ≤ K := by rw [hK]; linarith
  rw [hx0, sub_zero] at ex
  rw [hy0, sub_zero, zero_mul, sub_zero] at ey
  by_cases hxs : x s = 0
  · rw [hxs, inv_zero, mul_zero, abs_zero]; positivity
  · have hxs' : 0 < |x s| := abs_pos.2 hxs
    have hlow : |T.deltaDeriv x t| * |s - t| / 2 ≤ |x s| := by
      have := abs_sub_abs_le_abs_sub (T.deltaDeriv x t * (s - t)) (x s)
      rw [abs_sub_comm, abs_mul] at this
      linarith
    rw [abs_mul, abs_inv, ← div_eq_mul_inv, div_le_iff₀ hxs']
    calc |y s| ≤ K * |s - t| := ey
      _ = 2 * K / |T.deltaDeriv x t| * (|T.deltaDeriv x t| * |s - t| / 2) := by
          field_simp
      _ ≤ 2 * K / |T.deltaDeriv x t| * |x s| :=
          mul_le_mul_of_nonneg_left hlow (by positivity)

/-- **Theorem 4.101** (Picone's identity). -/
theorem picone {lam : ℝ} {x y : ℝ → ℝ} (hx : IsSolution T 1 (fun t ↦ P.q t + lam) 0 x)
    (hy : IsInD T 1 y) {t : ℝ} (ht : t ∈ kappa2 T)
    (hker : x t = 0 → y t = 0) (hkerσ : x (T.σ t) = 0 → y (T.σ t) = 0) :
    T.HasDeltaDerivAt (fun s ↦ y s * (x s)⁻¹ * wronskian T y x s)
      (-(y (T.σ t) * (L T 1 P.q y t + lam * y (T.σ t))) -
        (x t * x (T.σ t))⁻¹ * wronskian T y x t ^ 2) t := by
  have htk := ht.1
  have htT : t ∈ T := T.kappa_subset htk
  have hσT : T.σ t ∈ T := T.sigma_mem htT
  set M := L T 1 P.q y t + lam * y (T.σ t) with hM
  have hW := P.hasDeltaDerivAt_wronskian hx hy ht
  have hWt : wronskian T y x t = y t * T.deltaDeriv x t - T.deltaDeriv y t * x t := rfl
  have hWσ := wronskian_eq_sigma htk (hy.1 t htk) (hx.1.1 t htk)
  by_cases hx0 : ∀ s ∈ T, x s = 0
  · have hσ0 := hx0 _ hσT
    have := (hasDeltaDerivAt_const T (0 : ℝ) t).congr htT
      (g := fun s ↦ y s * (x s)⁻¹ * wronskian T y x s) fun s hs ↦ by simp [hx0 s hs]
    convert this using 1
    simp [hσ0, hkerσ hσ0]
  push Not at hx0
  have hpos := sq_add_quasiDeriv_sq_pos (P.selfAdjointHyp lam) hx hx0 htk
  simp only [quasiDeriv] at hpos
  by_cases hA : x t ≠ 0 ∧ x (T.σ t) ≠ 0
  · -- the generic case
    have h := (((hy.1 t htk).hasDeltaDerivAt.mul hW htT).div (hx.1.1 t htk).hasDeltaDerivAt
      htT hA.1 hA.2)
    convert h using 1
    · funext s; ring
    · rw [hWt]
      field_simp [hA.1, hA.2]
      ring
  rw [not_and_or, not_not, not_not] at hA
  rcases T.sigma_eq_self_or_isRightScattered htT with hσ | hrs
  · -- `t` right-dense: `x(t) = 0`
    have hx0' : x t = 0 := by rcases hA with h | h; exact h; rwa [hσ] at h
    have hy0 := hker hx0'
    have hd : T.deltaDeriv x t ≠ 0 := fun h ↦ by rw [hx0', h] at hpos; norm_num at hpos
    have hval : -(y (T.σ t) * M) - (x t * x (T.σ t))⁻¹ * wronskian T y x t ^ 2 = 0 := by
      simp [hσ, hx0', hy0]
    rw [hval, T.hasDeltaDerivAt_iff_hasDerivWithinAt hσ, hasDerivWithinAt_iff_isLittleO]
    obtain ⟨C, -, hC⟩ := eventually_abs_mul_inv_le hx.1 hy htk hx0' hy0 hd
    have hO : (fun s ↦ y s * (x s)⁻¹) =O[𝓝[(T : Set ℝ)] t] (fun _ ↦ (1 : ℝ)) :=
      Asymptotics.IsBigO.of_bound C (hC.mono fun s h ↦ by simpa using h)
    have hW0 : wronskian T y x t = 0 := by rw [hWt, hx0', hy0]; ring
    have hW' : HasDerivWithinAt (wronskian T y x) 0 (T : Set ℝ) t := by
      rw [← T.hasDeltaDerivAt_iff_hasDerivWithinAt hσ]
      convert hW using 1
      rw [hσ, hx0']; ring
    rw [hasDerivWithinAt_iff_isLittleO] at hW'
    have ho := hO.mul_isLittleO hW'
    simp only [hW0, sub_zero, smul_zero, one_mul] at ho
    simp only [hx0', hy0, inv_zero, mul_zero, zero_mul, sub_zero, smul_zero]
    simpa only [mul_assoc] using ho
  · -- `t` right-scattered
    rw [T.hasDeltaDerivAt_iff_of_isRightScattered hrs]
    have hμ : T.μ t ≠ 0 := hrs.mu_pos.ne'
    have hft : y t * (x t)⁻¹ * wronskian T y x t = 0 := by
      rcases hA with h | h
      · rw [h, inv_zero, mul_zero, zero_mul]
      · rw [hWσ, h, hkerσ h]; ring
    refine ⟨?_, ?_⟩
    · -- continuity
      rcases hA with h | h
      · have hy0 := hker h
        have hd : T.deltaDeriv x t ≠ 0 := fun h' ↦ by rw [h, h'] at hpos; norm_num at hpos
        obtain ⟨C, hC0, hC⟩ := eventually_abs_mul_inv_le hx.1 hy htk h hy0 hd
        have hWc : ContinuousWithinAt (wronskian T y x) (T : Set ℝ) t :=
          ((hy.continuousOn t htT).mul (continuousWithinAt_deltaDeriv hx.1 htk)).sub
            ((continuousWithinAt_deltaDeriv hy htk).mul (hx.1.continuousOn t htT))
        have hW0 : wronskian T y x t = 0 := by rw [hWt, h, hy0]; ring
        rw [ContinuousWithinAt, hft]
        rw [ContinuousWithinAt, hW0] at hWc
        have hn := hWc.norm.const_mul C
        rw [norm_zero, mul_zero] at hn
        refine squeeze_zero_norm' ?_ hn
        filter_upwards [hC] with s hs
        rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_mul]
        exact mul_le_mul_of_nonneg_right hs (abs_nonneg _)
      · have hxt : x t ≠ 0 := fun h'' ↦ by
          have hd := sol_sigma hx.1 htk
          rw [h, h''] at hd
          have h3 : T.deltaDeriv x t = 0 :=
            (mul_eq_zero.1 (show T.μ t * T.deltaDeriv x t = 0 by linarith)).resolve_left hμ
          rw [h'', h3] at hpos; norm_num at hpos
        exact ((hy.continuousOn t htT).mul ((hx.1.continuousOn t htT).inv₀ hxt)).mul
          (((hy.continuousOn t htT).mul (continuousWithinAt_deltaDeriv hx.1 htk)).sub
            ((continuousWithinAt_deltaDeriv hy htk).mul (hx.1.continuousOn t htT)))
    · -- the value
      rw [hft, sub_zero, smul_eq_mul]
      by_cases hσ0 : x (T.σ t) = 0
      · simp [hσ0, hkerσ hσ0]
      · have hx0' : x t = 0 := hA.resolve_right hσ0
        have hy0 := hker hx0'
        have hWs := hW.apply_sigma htT
        rw [smul_eq_mul, hWt, hx0', hy0] at hWs
        rw [hWs, hx0']
        field_simp
        ring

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
