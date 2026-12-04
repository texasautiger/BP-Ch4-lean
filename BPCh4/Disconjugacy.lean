/-
Copyright (c) 2026 John M. Davis. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: John M. Davis
-/
import BPCh4.Oscillation
import BPCh4.Cauchy

/-!
# Disconjugacy, Picone's identity and Jacobi's condition (Bohner & Peterson, §4.3)

## Main definitions

* `BPCh4.IsPiecewiseC1rd T u u' a c`: `u ∈ C¹_prd([a, c])` with (piecewise) derivative `u'`.
* `BPCh4.IsAdmissible T a b u u'`: `u ∈ 𝒜`, i.e. `u ∈ C¹_prd([a, σ²(b)])`, `u(a) = u(σ²(b)) = 0`.
* `BPCh4.quadFunctional T p q a b u u'`: `ℱ(u) = ∫_a^{σ²(b)} (p (u^Δ)² - q (u^σ)²) Δt`.
* `BPCh4.IsPosDefOn T p q a b` (Definition 4.54).

## Main statements

* `BPCh4.disconjugate_iff_exists_pos` (Theorem 4.53).
* `BPCh4.picone` (Theorem 4.55, Picone's identity).
* `BPCh4.quadFunctional_cutoff` (Theorem 4.56).
* `BPCh4.jacobi` (Theorem 4.57, Jacobi's condition).
* `BPCh4.disconjugate_q_zero` (Exercise 4.58).

## Implementation notes

* A function in `C¹_prd` is given together with its derivative `u'`: there is a partition
  `a = τ₀ < ⋯ < τₙ = c` of points of `T` such that on each `[τᵢ, τᵢ₊₁]` the function `u` agrees
  with a function in `C¹_rd(T)`, whose derivative is `u'` on `[τᵢ, τᵢ₊₁)`. At a right-scattered
  break point `u'` is therefore the forward difference quotient, as in the book; at a
  right-dense break point its value does not affect `ℱ`.
* Theorem 4.56 is stated with the cut-off function `u` written out (`u = 0` on `[a, c]`, `u = x`
  on `[σ(c), d]`, `u = 0` on `[σ(d), σ²(b)]`; the display is lost in the text extract and was
  rebuilt from the proof), and `u'` given by forward difference quotients at `c` and `d`.
-/

open Set Filter Topology

namespace BPCh4

open TimeScale BPCh3

variable (T : TimeScale)

/-- `u ∈ C¹_prd([a, c])` with derivative `u'`: on each interval of a finite partition of
`[a, c]` by points of `T`, `u` agrees with a `C¹_rd` function whose derivative is `u'`. -/
def IsPiecewiseC1rd (u u' : ℝ → ℝ) (a c : ℝ) : Prop :=
  ∃ (n : ℕ) (τ : ℕ → ℝ) (v v' : ℕ → ℝ → ℝ), τ 0 = a ∧ τ n = c ∧ (∀ i ≤ n, τ i ∈ T) ∧
    (∀ i < n, τ i < τ (i + 1)) ∧
    ∀ i < n, T.IsRdContinuous (v' i) ∧ (∀ t ∈ T.kappa, T.HasDeltaDerivAt (v i) (v' i t) t) ∧
      (∀ t ∈ T, τ i ≤ t → t ≤ τ (i + 1) → u t = v i t) ∧
      (∀ t ∈ T, τ i ≤ t → t < τ (i + 1) → u' t = v' i t)

/-- The class `𝒜`: `u ∈ C¹_prd([a, σ²(b)])` with `u(a) = u(σ²(b)) = 0`. -/
def IsAdmissible (a b : ℝ) (u u' : ℝ → ℝ) : Prop :=
  IsPiecewiseC1rd T u u' a (T.σ (T.σ b)) ∧ u a = 0 ∧ u (T.σ (T.σ b)) = 0

/-- The quadratic functional `ℱ(u) = ∫_a^{σ²(b)} (p(t) (u^Δ(t))² - q(t) u²(σ(t))) Δt`. -/
noncomputable def quadFunctional (p q : ℝ → ℝ) (a b : ℝ) (u u' : ℝ → ℝ) : ℝ :=
  T.deltaIntegral (fun t ↦ p t * u' t ^ 2 - q t * u (T.σ t) ^ 2) a (T.σ (T.σ b))

/-- **Definition 4.54.** `ℱ` is *positive definite* on `𝒜` if `ℱ(u) ≥ 0` for all `u ∈ 𝒜` and
`ℱ(u) = 0` only for `u = 0`. -/
def IsPosDefOn (p q : ℝ → ℝ) (a b : ℝ) : Prop :=
  ∀ u u', IsAdmissible T a b u u' →
    0 ≤ quadFunctional T p q a b u u' ∧
      (quadFunctional T p q a b u u' = 0 → ∀ t ∈ T, a ≤ t → t ≤ T.σ (T.σ b) → u t = 0)

variable {T}

/-- A function with `f^Δ > 0` on `[a, b)` that is continuous at `b` satisfies `f(a) < f(b)`. -/
theorem lt_of_hasDeltaDerivAt_pos {f f' : ℝ → ℝ} {a b : ℝ} (ha : a ∈ T) (hb : b ∈ T)
    (hab : a < b) (hd : ∀ t ∈ T, a ≤ t → t < b → T.HasDeltaDerivAt f (f' t) t ∧ 0 < f' t)
    (hc : ContinuousWithinAt f (T : Set ℝ) b) : f a < f b := by
  have hmono : ∀ s ∈ T, a ≤ s → s ≤ b → f s ≤ f b := by
    intro s hs has hsb
    have := le_of_hasDeltaDerivAt_nonpos (f := fun r ↦ -f r) (f' := fun r ↦ -f' r) hs hb hsb
      (fun t ht h1 h2 ↦ ⟨(hd t ht (has.trans h1) h2).1.neg,
        by linarith [(hd t ht (has.trans h1) h2).2]⟩) hc.neg
    linarith
  obtain ⟨hda, hpa⟩ := hd a ha le_rfl hab
  rcases T.sigma_eq_self_or_isRightScattered ha with hσ | hrs
  · have hrd : T.IsRightDense a := ⟨ha, hσ, b, hb, hab⟩
    have := (T.isRightDense_iff_nhdsWithin_Ioi_neBot ha).mp hrd
    have hev := hda (f' a / 2) (by linarith)
    rw [hσ] at hev
    have hev' : ∀ᶠ s in 𝓝[(T : Set ℝ) ∩ Ioi a] a,
        ‖f a - f s - (a - s) • f' a‖ ≤ f' a / 2 * |a - s| :=
      nhdsWithin_mono a inter_subset_left hev
    have hb' : ∀ᶠ s in 𝓝[(T : Set ℝ) ∩ Ioi a] a, s < b :=
      nhdsWithin_le_nhds (Iio_mem_nhds hab)
    have hm : ∀ᶠ s in 𝓝[(T : Set ℝ) ∩ Ioi a] a, s ∈ (T : Set ℝ) ∩ Ioi a :=
      self_mem_nhdsWithin
    obtain ⟨s, h1, h2, hsT, has⟩ := (hev'.and (hb'.and hm)).exists
    rw [Set.mem_Ioi] at has
    rw [smul_eq_mul, Real.norm_eq_abs, abs_of_neg (by linarith : a - s < 0)] at h1
    have h3 := (abs_le.mp h1).2
    have := hmono s hsT has.le h2.le
    nlinarith
  · have e := hda.apply_sigma ha
    rw [smul_eq_mul] at e
    have hμ : 0 < T.μ a := lt_of_le_of_ne (T.mu_nonneg a)
      (fun h ↦ hrs.2.ne ((T.mu_eq_zero_iff a).mp h.symm).symm)
    have := hmono _ (T.sigma_mem ha) (T.le_sigma a) (T.sigma_le_of_lt hb hab)
    nlinarith

/-- Generalized zeros of `-v` are those of `v`. -/
theorem isGenZeroIn_neg {p v : ℝ → ℝ} {c d t : ℝ} (h : IsGenZeroIn T p v c d t) :
    IsGenZeroIn T p (fun s ↦ -1 * v s + 0 * v s) c d t := by
  obtain ⟨h1, h2, h3, h4 | h4⟩ := h
  · exact ⟨h1, h2, h3, Or.inl (by simp [h4])⟩
  · exact ⟨h1, h2, h3, Or.inr ⟨h4.1, h4.2.1, by nlinarith [h4.2.2]⟩⟩

/-- The core of Theorem 4.53: if `x > 0` on `[c₀, d]` and `W(x, v) = C/p` with `C > 0`, then
`v` has no two generalized zeros in `[c, d]`. -/
theorem not_two_genZero_aux {p q x v : ℝ → ℝ} (hp : ∀ t ∈ T, 0 < p t)
    (hx : IsSolution T p q 0 x) (hv : IsSolution T p q 0 v) {c₀ c d C : ℝ}
    (hpos : ∀ t ∈ T, c₀ ≤ t → t ≤ d → 0 < x t)
    (hC : ∀ t ∈ T.kappa, wronskian T x v t = C / p t) (hC0 : 0 < C) {t₁ t₂ : ℝ}
    (h12 : t₁ < t₂) (g1 : IsGenZeroIn T p v c d t₁) (g2 : IsGenZeroIn T p v c d t₂)
    (hc₀ : c₀ ≤ c) (hρ₁ : c < t₁ → c₀ ≤ T.ρ t₁) (hρ₂ : c < t₂ → c₀ ≤ T.ρ t₂) : False := by
  obtain ⟨ht₁, hct₁, ht₁d, g1⟩ := g1
  obtain ⟨ht₂, hct₂, ht₂d, g2⟩ := g2
  have hxc := hx.1.continuousOn
  have hvc := hv.1.continuousOn
  have hderiv : ∀ s ∈ T, c₀ ≤ s → s < t₂ →
      T.HasDeltaDerivAt (fun r ↦ v r / x r) (C / p s / (x s * x (T.σ s))) s ∧
        0 < C / p s / (x s * x (T.σ s)) := by
    intro s hs h1 h2
    have hsk := T.mem_kappa_of_lt hs ht₂ h2
    have hσ : T.σ s ≤ d := (T.sigma_le_of_lt ht₂ h2).trans ht₂d
    have hxs := hpos s hs h1 (h2.le.trans ht₂d)
    have hxσ := hpos _ (T.sigma_mem hs) (h1.trans (T.le_sigma s)) hσ
    refine ⟨?_, div_pos (div_pos hC0 (hp s hs)) (mul_pos hxs hxσ)⟩
    convert (hv.1.1 s hsk).hasDeltaDerivAt.div (hx.1.1 s hsk).hasDeltaDerivAt hs hxs.ne'
      hxσ.ne' using 1
    rw [← hC s hsk, wronskian]
    ring
  have hmono : ∀ s ∈ T, ∀ t ∈ T, c₀ ≤ s → s < t → t ≤ t₂ → v s / x s < v t / x t := by
    intro s hs t ht h1 h2 h3
    refine lt_of_hasDeltaDerivAt_pos hs ht h2
      (fun r hr hr1 hr2 ↦ hderiv r hr (h1.trans hr1) (hr2.trans_le h3))
      ((hvc t ht).div (hxc t ht) (hpos t ht (h1.trans h2.le) (h3.trans ht₂d)).ne')
  have hsc : ∀ t ∈ T, c₀ ≤ T.ρ t → T.ρ t < t → t ≤ t₂ → t ≤ d →
      p (T.ρ t) * v (T.ρ t) * v t < 0 → v (T.ρ t) / x (T.ρ t) < 0 ∧ 0 < v t / x t := by
    intro t ht hρ hρt htt₂ htd hneg
    have hρT := T.rho_mem ht
    have hxρ := hpos _ hρT hρ (hρt.le.trans htd)
    have hxt := hpos t ht (hρ.trans hρt.le) htd
    have hm := hmono _ hρT t ht hρ hρt htt₂
    have hpρ := hp _ hρT
    have e : p (T.ρ t) * v (T.ρ t) * v t =
        (p (T.ρ t) * x (T.ρ t) * x t) * (v (T.ρ t) / x (T.ρ t) * (v t / x t)) := by
      field_simp
    rw [e] at hneg
    have hpos3 : 0 < p (T.ρ t) * x (T.ρ t) * x t := by positivity
    have hprod : v (T.ρ t) / x (T.ρ t) * (v t / x t) < 0 := by
      by_contra h
      rw [not_lt] at h
      nlinarith
    constructor <;> nlinarith
  -- `t₁` gives `w(t₁) ≥ 0`
  have hw1 : 0 ≤ v t₁ / x t₁ := by
    rcases g1 with h0 | ⟨hct, hls, hneg⟩
    · rw [h0, zero_div]
    · exact (hsc t₁ ht₁ (hρ₁ hct) hls.2 h12.le ht₁d hneg).2.le
  -- `t₂` gives `w(t₁) < 0`
  have hw2 : v t₁ / x t₁ < 0 := by
    rcases g2 with h0 | ⟨hct, hls, hneg⟩
    · have := hmono t₁ ht₁ t₂ ht₂ (hc₀.trans hct₁) h12 le_rfl
      rwa [h0, zero_div] at this
    · have h := (hsc t₂ ht₂ (hρ₂ hct) hls.2 le_rfl ht₂d hneg).1
      have hle : t₁ ≤ T.ρ t₂ := T.le_rho_of_lt ht₁ h12
      rcases hle.lt_or_eq with hlt | heq
      · exact (hmono t₁ ht₁ _ (T.rho_mem ht₂) (hc₀.trans hct₁) hlt (T.rho_le t₂)).trans h
      · rwa [heq]
  linarith

/-- Theorem 4.53, second part, with an explicit lower end `c₀` for the positivity of `x`. -/
theorem disconjugate_of_pos_aux {p q x : ℝ → ℝ} (hyp : SelfAdjointHyp T p q)
    (hp : ∀ t ∈ T, 0 < p t) (hx : IsSolution T p q 0 x) {c d : ℝ} (v : ℝ → ℝ)
    (hv : IsSolution T p q 0 v) {t₁ t₂ : ℝ} (h12 : t₁ < t₂) (g1 : IsGenZeroIn T p v c d t₁)
    (g2 : IsGenZeroIn T p v c d t₂) {c₀ : ℝ} (hc₀ : c₀ ≤ c)
    (hρ₁ : c < t₁ → c₀ ≤ T.ρ t₁) (hρ₂ : c < t₂ → c₀ ≤ T.ρ t₂)
    (hpos : ∀ t ∈ T, c₀ ≤ t → t ≤ d → 0 < x t) : ∀ t ∈ T, v t = 0 := by
  obtain ⟨C, hC⟩ := abel hyp hx hv
  have ht₁k : t₁ ∈ T.kappa := T.mem_kappa_of_lt g1.1 g2.1 h12
  rcases lt_trichotomy C 0 with hneg | h0 | hpos'
  · have hv' := hv.linear_comb hv (-1) 0
    have hC' : ∀ t ∈ T.kappa, wronskian T x (fun s ↦ -1 * v s + 0 * v s) t = -C / p t := by
      intro t ht
      rw [wronskian, (hasDeltaDerivAt_linear_comb (hv.1.1 t ht) (hv.1.1 t ht) _ _).deltaDeriv_eq ht,
        neg_div, ← hC t ht, wronskian]
      ring
    exact (not_two_genZero_aux hp hx hv' hpos hC' (by linarith) h12 (isGenZeroIn_neg g1)
      (isGenZeroIn_neg g2) hc₀ hρ₁ hρ₂).elim
  · -- `v` is a multiple of `x`
    have hxt₁ := hpos t₁ g1.1 (hc₀.trans g1.2.1) g1.2.2.1
    have hW := hC t₁ ht₁k
    rw [h0, zero_div, wronskian] at hW
    have hk := hv.eq_of_initial hyp (hx.linear_comb hx (v t₁ / x t₁) 0) ht₁k
      (by field_simp; ring) (by
        rw [(hasDeltaDerivAt_linear_comb (hx.1.1 t₁ ht₁k) (hx.1.1 t₁ ht₁k) _ _).deltaDeriv_eq
          ht₁k]
        field_simp
        linarith)
    have hv0 : v t₁ = 0 := by
      rcases g1.2.2.2 with h | ⟨hct, hls, hneg⟩
      · exact h
      · have hρT := T.rho_mem g1.1
        have hxρ := hpos _ hρT (hρ₁ hct) ((T.rho_le t₁).trans g1.2.2.1)
        rw [hk _ hρT] at hneg
        have hpρ := hp _ hρT
        by_contra hne
        have : 0 < p (T.ρ t₁) * (v t₁ / x t₁ * x (T.ρ t₁) + 0 * x (T.ρ t₁)) * v t₁ := by
          have e : p (T.ρ t₁) * (v t₁ / x t₁ * x (T.ρ t₁) + 0 * x (T.ρ t₁)) * v t₁ =
              p (T.ρ t₁) * x (T.ρ t₁) / x t₁ * (v t₁ * v t₁) := by ring
          rw [e]
          exact mul_pos (div_pos (mul_pos hpρ hxρ) hxt₁) (mul_self_pos.mpr hne)
        linarith
    intro t ht
    rw [hk t ht, hv0]
    ring
  · exact (not_two_genZero_aux hp hx hv hpos hC hpos' h12 g1 g2 hc₀ hρ₁ hρ₂).elim

/-- **Theorem 4.53** (first part). Let `p > 0`. If (4.1) is disconjugate on `[a, σ²(b)]`, then
(4.1) has a solution that is positive on `[a, σ²(b)]`. -/
theorem exists_pos_of_disconjugate {p q : ℝ → ℝ} (hyp : SelfAdjointHyp T p q)
    (hp : ∀ t ∈ T, 0 < p t) {a b : ℝ} (ha : a ∈ T) (hb : b ∈ kappa2 T) (hab : a ≤ b)
    (hdis : IsDisconjugateOn T p q a (T.σ (T.σ b))) :
    ∃ x, IsSolution T p q 0 x ∧ ∀ t ∈ T, a ≤ t → t ≤ T.σ (T.σ b) → 0 < x t := by
  sorry

/-- **Theorem 4.53** (second part). Let `p > 0`. If (4.1) has a solution that is positive on
`[c, d]`, then (4.1) is disconjugate on `[c, d]`. -/
theorem disconjugate_of_pos {p q x : ℝ → ℝ} (hyp : SelfAdjointHyp T p q)
    (hp : ∀ t ∈ T, 0 < p t) (hx : IsSolution T p q 0 x) {c d : ℝ} (hc : c ∈ T)
    (hpos : ∀ t ∈ T, c ≤ t → t ≤ d → 0 < x t) : IsDisconjugateOn T p q c d := by
  rintro v hv ⟨t₁, t₂, h12, g1, g2⟩
  exact disconjugate_of_pos_aux hyp hp hx v hv h12 g1 g2 le_rfl
    (fun h ↦ T.le_rho_of_lt hc h) (fun h ↦ T.le_rho_of_lt hc h) hpos

/-- **Theorem 4.53.** For `p > 0`, (4.1) is disconjugate on `[a, σ²(b)]` if and only if it has
a solution that is positive on `[a, σ²(b)]`. -/
theorem disconjugate_iff_exists_pos {p q : ℝ → ℝ} (hyp : SelfAdjointHyp T p q)
    (hp : ∀ t ∈ T, 0 < p t) {a b : ℝ} (ha : a ∈ T) (hb : b ∈ kappa2 T) (hab : a ≤ b) :
    IsDisconjugateOn T p q a (T.σ (T.σ b)) ↔
      ∃ x, IsSolution T p q 0 x ∧ ∀ t ∈ T, a ≤ t → t ≤ T.σ (T.σ b) → 0 < x t := by
  refine ⟨exists_pos_of_disconjugate hyp hp ha hb hab, ?_⟩
  rintro ⟨x, hx, hpos⟩
  exact disconjugate_of_pos hyp hp hx ha hpos

/-- **Theorem 4.55** (Picone's identity), pointwise form. If `z^Δ(t) = -q(t) - z²(t)/(p + μz)(t)`
with `p(t) + μ(t) z(t) > 0` and `u^Δ(t) = u'`, then
`(z u²)^Δ(t) = p (u')² - q (u^σ)² - (z u^σ - (p + μz) u')² / (p + μz)`. -/
theorem picone {p q z u : ℝ → ℝ} {t u' : ℝ} (ht : t ∈ T)
    (hz : T.HasDeltaDerivAt z (-q t - z t ^ 2 / (p t + T.μ t * z t)) t)
    (hpos : 0 < p t + T.μ t * z t) (hu : T.HasDeltaDerivAt u u' t) :
    T.HasDeltaDerivAt (fun s ↦ z s * u s ^ 2)
      (p t * u' ^ 2 - q t * u (T.σ t) ^ 2 -
        (z t * u (T.σ t) - (p t + T.μ t * z t) * u') ^ 2 / (p t + T.μ t * z t)) t := by
  have hP := hpos.ne'
  have e := hu.apply_sigma ht
  rw [smul_eq_mul] at e
  have h := hz.mul' (hu.mul hu ht) ht
  have hf : (fun s ↦ z s * (u s * u s)) = fun s ↦ z s * u s ^ 2 := by
    funext s
    ring
  rw [hf] at h
  convert h using 1
  rw [e]
  field_simp
  ring

/-- **Theorem 4.56.** Let `x` solve (4.1), `a ≤ c ≤ σ(c) < d ≤ σ(b)`, and let `u = 0` on
`[a, c]`, `u = x` on `[σ(c), d]`, `u = 0` on `[σ(d), σ²(b)]`,
with `u^Δ` the forward difference quotient at `c` and `d`. Then
`ℱ(u) = C + D`, where `C = -p(c) x(c) x^Δ(c)` if `μ(c) = 0` and `C = p(c) x(c) x^σ(c) / μ(c)` if
`μ(c) > 0`, and `D = p(d) x(d) x^Δ(d)` if `μ(d) = 0` and `D = p(d) x(d) x^σ(d) / μ(d)` if
`μ(d) > 0`. -/
theorem quadFunctional_cutoff {p q x : ℝ → ℝ} (hyp : SelfAdjointHyp T p q)
    (hx : IsSolution T p q 0 x) {a b c d : ℝ} (ha : a ∈ T) (hb : b ∈ kappa2 T) (hc : c ∈ T)
    (hd : d ∈ T) (hac : a ≤ c) (hcd : T.σ c < d) (hdb : d ≤ T.σ b) :
    let u : ℝ → ℝ := fun t ↦ if t ≤ c then 0 else if t ≤ d then x t else 0
    let u' : ℝ → ℝ := fun t ↦
      if t < c then 0
      else if t = c ∨ t = d then (u (T.σ t) - u t) / T.μ t
      else if t < d then T.deltaDeriv x t else 0
    quadFunctional T p q a b u u' =
      (if T.μ c = 0 then -(p c * x c * T.deltaDeriv x c)
        else p c * x c * x (T.σ c) / T.μ c) +
      (if T.μ d = 0 then p d * x d * T.deltaDeriv x d
        else p d * x d * x (T.σ d) / T.μ d) := by
  sorry

/-- **Theorem 4.57** (Jacobi's condition). Let `p > 0`. Then (4.1) is disconjugate on
`[a, σ²(b)]` if and only if `ℱ` is positive definite on `𝒜`. -/
theorem jacobi {p q : ℝ → ℝ} (hyp : SelfAdjointHyp T p q) (hp : ∀ t ∈ T, 0 < p t) {a b : ℝ}
    (ha : a ∈ T) (hb : b ∈ kappa2 T) (hab : a ≤ b) :
    IsDisconjugateOn T p q a (T.σ (T.σ b)) ↔ IsPosDefOn T p q a b := by
  sorry

/-- **Exercise 4.58.** If `p > 0`, then `(p x^Δ)^Δ = 0` is disconjugate on every interval. -/
theorem disconjugate_q_zero {p : ℝ → ℝ} (hyp : SelfAdjointHyp T p 0) (hp : ∀ t ∈ T, 0 < p t)
    (a b : ℝ) : IsDisconjugateOn T p 0 a b := by
  rintro v hv ⟨t₁, t₂, h12, g1, g2⟩
  exact disconjugate_of_pos_aux hyp hp (fundamental_integral_inv hyp T.nonempty'.some_mem).1 v hv
    h12 g1 g2 (c₀ := min a (min (T.ρ t₁) (T.ρ t₂))) (min_le_left _ _)
    (fun _ ↦ (min_le_right _ _).trans (min_le_left _ _))
    (fun _ ↦ (min_le_right _ _).trans (min_le_right _ _)) (fun _ _ _ _ ↦ one_pos)

end BPCh4
