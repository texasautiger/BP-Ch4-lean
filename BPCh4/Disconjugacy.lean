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
  set B := T.σ (T.σ b) with hBdef
  have hbT := T.kappa_subset hb.1
  have hσbT := T.sigma_mem hbT
  have hBT : B ∈ T := T.sigma_mem hσbT
  have hbσb := T.le_sigma b
  have hσbB : T.σ b ≤ B := T.le_sigma _
  have haB : a ≤ B := hab.trans (hbσb.trans hσbB)
  have hak : a ∈ T.kappa := mem_kappa_of_le ha hb.1 hab
  have h0 : T.IsRdContinuous (0 : ℝ → ℝ) := isRdContinuous_const T (0 : ℝ)
  rcases haB.lt_or_eq with haB' | haB'
  swap
  · obtain ⟨w, hw, hw0, -⟩ := exists_isSolution hyp h0 hak 1 0
    refine ⟨w, hw, fun t _ h1 h2 ↦ ?_⟩
    rw [le_antisymm (h2.trans haB'.symm.le) h1, hw0]
    exact one_pos
  have hd0 : ∀ y : ℝ → ℝ, (∀ t ∈ T, y t = 0) → ∀ t ∈ T.kappa, T.deltaDeriv y t = 0 :=
    fun y hy t ht ↦ ((hasDeltaDerivAt_const T (0 : ℝ) t).congr_of_eventuallyEq
      (by filter_upwards [self_mem_nhdsWithin] with s hs using (hy s hs).symm)
      (hy _ (T.sigma_mem (T.kappa_subset ht))).symm).deltaDeriv_eq ht
  -- `u(a) = 0`, `u^Δ(a) = 1`
  obtain ⟨u, hu, hu0, hu1⟩ := exists_isSolution hyp h0 hak 0 1
  have hza : IsGenZeroIn T p u a B a := ⟨ha, le_rfl, haB, Or.inl hu0⟩
  have hnu : ∀ s, a < s → ¬IsGenZeroIn T p u a B s := fun s has g ↦ by
    have := hd0 u (hdis u hu ⟨a, s, has, hza, g⟩) a hak
    rw [hu1] at this
    exact one_ne_zero this
  have hcu := hu.1.continuousOn
  have hupos : ∀ t ∈ T, a ≤ t → t ≤ B → a < t → 0 < u t := by
    refine T.induction_Icc ha (fun h ↦ absurd h (lt_irrefl a)) ?_ ?_ ?_
    · intro t ht hat htB hrs hS _
      have hσB : T.σ t ≤ B := T.sigma_le_of_lt hBT htB
      have hσT := T.sigma_mem ht
      rcases hat.lt_or_eq with hat' | rfl
      · have hut := hS hat'
        by_contra hle
        rw [not_lt] at hle
        rcases hle.lt_or_eq with hneg | hzero
        · refine hnu _ (hat'.trans hrs.2) ⟨hσT, (hat'.trans hrs.2).le, hσB, Or.inr
            ⟨hat'.trans hrs.2, T.isLeftScattered_sigma_of_isRightScattered hrs, ?_⟩⟩
          rw [T.rho_sigma_of_isRightScattered hrs]
          have := mul_pos (hp t ht) hut
          nlinarith
        · exact hnu _ (hat'.trans hrs.2) ⟨hσT, (hat'.trans hrs.2).le, hσB, Or.inl hzero⟩
      · have e := (hu.1.1 a hak).hasDeltaDerivAt.apply_sigma ht
        rw [smul_eq_mul, hu0, hu1] at e
        rw [e]
        have hμ : 0 < T.μ a := lt_of_le_of_ne (T.mu_nonneg a)
          (fun h ↦ hrs.2.ne ((T.mu_eq_zero_iff a).mp h.symm).symm)
        linarith
    · intro t ht hat _ hrd hS
      rcases hat.lt_or_eq with hat' | rfl
      · have hev : ∀ᶠ s in 𝓝[(T : Set ℝ)] t, 0 < u s := (hcu t ht).eventually
          (lt_mem_nhds (hS hat'))
        rw [eventually_nhdsWithin_iff, Metric.eventually_nhds_iff] at hev
        obtain ⟨δ, hδ, hball⟩ := hev
        exact ⟨δ, hδ, fun s hs hts hsδ _ _ ↦
          hball (by rw [Real.dist_eq, abs_of_pos (by linarith)]; linarith) hs⟩
      · have hev := (hu.1.1 a hak).hasDeltaDerivAt (1 / 2) (by norm_num)
        rw [hrd.2.1, hu1, eventually_nhdsWithin_iff, Metric.eventually_nhds_iff] at hev
        obtain ⟨δ, hδ, hball⟩ := hev
        refine ⟨δ, hδ, fun s hs hts hsδ _ _ ↦ ?_⟩
        have h1 := hball (by rw [Real.dist_eq, abs_of_pos (by linarith)]; linarith) hs
        rw [smul_eq_mul, Real.norm_eq_abs, abs_of_neg (by linarith : a - s < 0), hu0] at h1
        have := (abs_le.mp h1).2
        linarith
    · intro t ht hat htB hld hprev _
      have := (T.isLeftDense_iff_nhdsWithin_Iio_neBot ht).mp hld
      have hge : 0 ≤ u t := by
        refine ge_of_tendsto ((hcu t ht).tendsto.mono_left
          (nhdsWithin_mono t (inter_subset_left : (T : Set ℝ) ∩ Iio t ⊆ T))) ?_
        filter_upwards [nhdsWithin_le_nhds (Ioi_mem_nhds hat), self_mem_nhdsWithin]
          with s hs1 hs2
        exact (hprev s hs2.1 (le_of_lt hs1) hs2.2 hs1).le
      exact lt_of_le_of_ne hge fun h ↦ hnu t hat ⟨ht, hat.le, htB, Or.inl h.symm⟩
  -- `v(σ(b)) = μ(σ(b))`, `v^Δ(σ(b)) = -1`, so `v(σ²(b)) = 0`
  obtain ⟨v, hv, hv0, hv1⟩ := exists_isSolution hyp h0 hb.2 (T.μ (T.σ b)) (-1)
  have hvB : v B = 0 := by
    have e := (hv.1.1 _ hb.2).hasDeltaDerivAt.apply_sigma hσbT
    rw [smul_eq_mul, hv0, hv1] at e
    rw [hBdef, e]
    ring
  have hzB : IsGenZeroIn T p v a B B := ⟨hBT, haB, le_rfl, Or.inl hvB⟩
  have hnv : ∀ s, s < B → ¬IsGenZeroIn T p v a B s := fun s hsB g ↦ by
    have := hd0 v (hdis v hv ⟨s, B, hsB, g, hzB⟩) _ hb.2
    rw [hv1] at this
    norm_num at this
  have hcv := hv.1.continuousOn
  have hvpos : ∀ t ∈ T, t ≤ B → a ≤ t → t < B → 0 < v t := by
    refine T.induction_left hBT (fun _ h ↦ absurd h (lt_irrefl B)) ?_ ?_ ?_
    · intro t ht htB hls hS hρa hρB
      have hρT := T.rho_mem ht
      have hσρ : T.σ (T.ρ t) = t := T.sigma_rho_of_isLeftScattered hls
      rcases htB.lt_or_eq with htB' | rfl
      · have hvt := hS (hρa.trans (T.rho_le t)) htB'
        by_contra hle
        rw [not_lt] at hle
        rcases hle.lt_or_eq with hneg | hzero
        · refine hnv t htB' ⟨ht, hρa.trans (T.rho_le t), htB, Or.inr
            ⟨hρa.trans_lt hls.2, hls, ?_⟩⟩
          have := mul_pos (hp _ hρT) hvt
          nlinarith
        · exact hnv _ hρB ⟨hρT, hρa, hρB.le, Or.inl hzero⟩
      · -- `t = σ²(b)` is left-scattered
        by_cases hσ : T.σ b < T.σ (T.σ b)
        · have hrs : T.IsRightScattered (T.σ b) := ⟨hσbT, hσ⟩
          rw [T.rho_sigma_of_isRightScattered hrs, hv0]
          exact lt_of_le_of_ne (T.mu_nonneg _)
            (fun h ↦ hσ.ne ((T.mu_eq_zero_iff _).mp h.symm).symm)
        · have hσeq : T.σ (T.σ b) = T.σ b := le_antisymm (not_lt.mp hσ) (T.le_sigma _)
          have hBσ : B = T.σ b := by rw [hBdef, hσeq]
          have hσr : T.σ (T.ρ B) = T.σ b := by rw [hσρ, hBσ]
          have hrlt : T.ρ B < T.σ b := by rw [← hBσ]; exact hls.2
          have hr2 : T.ρ B ∈ kappa2 T := mem_kappa2_of_lt hρT hb.2 hrlt
          have hμr : 0 < T.μ (T.ρ B) := lt_of_le_of_ne (T.mu_nonneg _)
            (fun h ↦ by
              have := (T.mu_eq_zero_iff _).mp h.symm
              rw [hσr] at this
              exact hrlt.ne this.symm)
          have hvσr : v (T.σ (T.ρ B)) = 0 := by rw [hσρ]; exact hvB
          have hL : T.deltaDeriv (quasiDeriv T p v) (T.ρ B) + q (T.ρ B) * v (T.σ (T.ρ B)) = 0 :=
            hv.2 _ hr2
          rw [hvσr, mul_zero, add_zero] at hL
          have eq := (hv.1.3 _ hr2).hasDeltaDerivAt.apply_sigma hρT
          rw [smul_eq_mul, hL, mul_zero, add_zero, hσr] at eq
          simp only [quasiDeriv] at eq
          rw [hv1] at eq
          have ev := (hv.1.1 _ hr2.1).hasDeltaDerivAt.apply_sigma hρT
          rw [smul_eq_mul, hvσr] at ev
          have hpr := hp _ hρT
          have hpσ := hp _ hσbT
          have hd : T.deltaDeriv v (T.ρ B) < 0 := by nlinarith
          nlinarith
    · intro t ht htB hld hS
      rcases htB.lt_or_eq with htB' | rfl
      · by_cases hat : a ≤ t
        · have hev : ∀ᶠ s in 𝓝[(T : Set ℝ)] t, 0 < v s := (hcv t ht).eventually
            (lt_mem_nhds (hS hat htB'))
          rw [eventually_nhdsWithin_iff, Metric.eventually_nhds_iff] at hev
          obtain ⟨δ, hδ, hball⟩ := hev
          exact ⟨δ, hδ, fun s hs hts hst _ _ ↦
            hball (by rw [Real.dist_eq, abs_of_neg (by linarith)]; linarith) hs⟩
        · exact ⟨1, one_pos, fun s _ _ hst has _ ↦ absurd (has.trans hst.le) hat⟩
      · -- `σ²(b)` is left-dense, so `σ(b) = σ²(b)` is right-dense
        have hσeq : T.σ (T.σ b) = T.σ b := by
          by_contra hne
          have hrs : T.IsRightScattered (T.σ b) :=
            ⟨hσbT, lt_of_le_of_ne (T.le_sigma _) (Ne.symm hne)⟩
          have := (T.isLeftScattered_sigma_of_isRightScattered hrs).2
          rw [hld.2.1] at this
          exact lt_irrefl _ this
        have hσσ : T.σ (T.σ b) = T.σ (T.σ (T.σ b)) := by rw [hσeq, hσeq]
        have hev := (hv.1.1 _ hb.2).hasDeltaDerivAt (1 / 2) (by norm_num)
        rw [hv1, ← hσeq, ← hσσ, eventually_nhdsWithin_iff,
          Metric.eventually_nhds_iff] at hev
        obtain ⟨δ, hδ, hball⟩ := hev
        refine ⟨δ, hδ, fun s hs hts hst _ _ ↦ ?_⟩
        have h1 := hball (by rw [Real.dist_eq, abs_of_neg (by linarith)]; linarith) hs
        rw [smul_eq_mul, Real.norm_eq_abs, abs_of_pos (by linarith : 0 < T.σ (T.σ b) - s)]
          at h1
        rw [← hBdef, hvB] at h1
        have := (abs_le.mp h1).2
        linarith
    · intro t ht htB hrd hnext hat _
      have := (T.isRightDense_iff_nhdsWithin_Ioi_neBot ht).mp hrd
      have hge : 0 ≤ v t := by
        refine ge_of_tendsto ((hcv t ht).tendsto.mono_left
          (nhdsWithin_mono t (inter_subset_left : (T : Set ℝ) ∩ Ioi t ⊆ T))) ?_
        filter_upwards [nhdsWithin_le_nhds (Iio_mem_nhds htB), self_mem_nhdsWithin]
          with s hs1 hs2
        exact (hnext s hs2.1 hs2.2 hs1.le (hat.trans (le_of_lt hs2.2)) hs1).le
      exact lt_of_le_of_ne hge fun h ↦ hnv t htB ⟨ht, hat, htB.le, Or.inl h.symm⟩
  refine ⟨fun s ↦ 1 * u s + 1 * v s, hu.linear_comb hv 1 1, fun t ht h1 h2 ↦ ?_⟩
  simp only [one_mul]
  rcases h1.lt_or_eq with hat | rfl
  · rcases h2.lt_or_eq with htB | rfl
    · linarith [hupos t ht h1 h2 hat, hvpos t ht h2 h1 htB]
    · rw [hvB]
      linarith [hupos _ ht h1 le_rfl hat]
  · rw [hu0]
    linarith [hvpos _ ht h2 le_rfl haB']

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

open MeasureTheory in
/-- A point with `σ(e) = e` has `Δ`-measure `0`. -/
theorem deltaMeasure_singleton_eq_zero {e : ℝ} (he : T.σ e = e) : T.deltaMeasure {e} = 0 := by
  rw [deltaMeasure, FunLike.coe_add, Pi.add_apply, Measure.sum_apply _ (measurableSet_singleton e),
    Measure.restrict_apply (measurableSet_singleton e),
    measure_mono_null inter_subset_left (Real.volume_singleton), zero_add]
  refine tsum_eq_zero_iff.mpr fun u ↦ ?_
  rw [FunLike.coe_smul, Pi.smul_apply, smul_eq_mul,
    Measure.dirac_apply' _ (measurableSet_singleton e)]
  have hmem : (u : ℝ) ∉ ({e} : Set ℝ) := by
    intro h
    rw [mem_singleton_iff] at h
    have := u.2.lt_sigma
    rw [h, he] at this
    exact lt_irrefl _ this
  simp [hmem]

open MeasureTheory in
/-- Two functions agreeing on `T ∩ [a, b)` off a `Δ`-null set `S`: if the second is
rd-continuous, the first is integrable on `[a, b)` and the integrals agree. -/
theorem deltaIntegral_congr_Ico_ae {f g : ℝ → ℝ} {a b : ℝ} (ha : a ∈ T) (hb : b ∈ T)
    (hab : a ≤ b) (hg : T.IsRdContinuous g) {S : Set ℝ} (hS : T.deltaMeasure S = 0)
    (h : ∀ t ∈ T, a ≤ t → t < b → t ∉ S → f t = g t) :
    MeasureTheory.IntegrableOn f (Ico a b) T.deltaMeasure ∧
      T.deltaIntegral f a b = T.deltaIntegral g a b := by
  have hae : ∀ᵐ t ∂T.deltaMeasure, t ∈ Ico a b → f t = g t := by
    filter_upwards [T.ae_mem_deltaMeasure, MeasureTheory.compl_mem_ae_iff.mpr hS]
      with t ht htS htI
    exact h t ht htI.1 htI.2 htS
  refine ⟨(hg.integrableOn_Ico ha hb).congr_fun_ae ?_, ?_⟩
  · exact ((MeasureTheory.ae_restrict_iff' measurableSet_Ico).mpr hae).mono
      fun t ht ↦ ht.symm
  · rw [T.deltaIntegral_of_le f hab, T.deltaIntegral_of_le g hab]
    exact MeasureTheory.setIntegral_congr_ae measurableSet_Ico hae

open MeasureTheory in
/-- Additivity over adjacent intervals for functions integrable on both pieces. -/
theorem deltaIntegral_add_adjacent_of_integrableOn {f : ℝ → ℝ} {a b c : ℝ} (hab : a ≤ b)
    (hbc : b ≤ c) (h1 : MeasureTheory.IntegrableOn f (Ico a b) T.deltaMeasure)
    (h2 : MeasureTheory.IntegrableOn f (Ico b c) T.deltaMeasure) :
    MeasureTheory.IntegrableOn f (Ico a c) T.deltaMeasure ∧
      T.deltaIntegral f a b + T.deltaIntegral f b c = T.deltaIntegral f a c := by
  refine ⟨by simpa [Ico_union_Ico_eq_Ico hab hbc] using h1.union h2, ?_⟩
  rw [T.deltaIntegral_of_le f hab, T.deltaIntegral_of_le f hbc,
    T.deltaIntegral_of_le f (hab.trans hbc),
    ← MeasureTheory.setIntegral_union (Set.disjoint_left.mpr fun _ h h' ↦ not_lt.mpr h'.1 h.2 :
      Disjoint (Ico a b) (Ico b c)) measurableSet_Ico h1 h2,
    Ico_union_Ico_eq_Ico hab hbc]

open MeasureTheory in
/-- The `Δ`-measure of `{t | t = e ∧ μ(e) = 0}` is `0`. -/
theorem deltaMeasure_rd_point (e : ℝ) : T.deltaMeasure {t | t = e ∧ T.μ e = 0} = 0 := by
  by_cases hμ : T.μ e = 0
  · exact measure_mono_null (fun t ht ↦ ht.1)
      (deltaMeasure_singleton_eq_zero ((T.mu_eq_zero_iff e).mp hμ))
  · exact measure_mono_null (fun t ht ↦ (hμ ht.2).elim) MeasureTheory.measure_empty

/-- Points of `T` below an element of `T^κ` lie in `T^κ`. -/
theorem mem_kappa_of_le' {t s : ℝ} (ht : t ∈ T) (hs : s ∈ T.kappa) (h : t ≤ s) :
    t ∈ T.kappa := by
  rcases h.lt_or_eq with h | rfl
  · exact T.mem_kappa_of_lt ht (T.kappa_subset hs) h
  · exact hs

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
  classical
  intro u u'
  have hcd' : c < d := (T.le_sigma c).trans_lt hcd
  have hσc : T.σ c ∈ T := T.sigma_mem hc
  have hσd : T.σ d ∈ T := T.sigma_mem hd
  have hσb : T.σ b ∈ T.kappa := hb.2
  have hσσb : T.σ (T.σ b) ∈ T := T.sigma_mem (T.kappa_subset hσb)
  have hdσσ : T.σ d ≤ T.σ (T.σ b) := T.sigma_mono (T.kappa_subset hσb) hdb
  have hdκ : d ∈ T.kappa := mem_kappa_of_le' hd hσb hdb
  have hκ2 : ∀ r ∈ T, r < d → r ∈ kappa2 T := by
    intro r hr hrd
    refine mem_kappa2_of_le hr hb ?_
    by_contra h
    rw [not_le] at h
    have := T.sigma_le_of_lt hr h
    linarith
  -- values of `u` and `u'`
  have hu0 : ∀ t, t ≤ c → u t = 0 := fun t ht ↦ by
    change (if t ≤ c then (0 : ℝ) else if t ≤ d then x t else 0) = 0
    rw [ite_eq_left ht]
  have hux : ∀ t, c < t → t ≤ d → u t = x t := fun t h1 h2 ↦ by
    change (if t ≤ c then (0 : ℝ) else if t ≤ d then x t else 0) = x t
    rw [ite_eq_right (not_le.mpr h1), ite_eq_left h2]
  have hu1 : ∀ t, d < t → u t = 0 := fun t h ↦ by
    change (if t ≤ c then (0 : ℝ) else if t ≤ d then x t else 0) = 0
    rw [ite_eq_right (not_le.mpr (hcd'.trans h)), ite_eq_right (not_le.mpr h)]
  have hu'0 : ∀ t, t < c → u' t = 0 := fun t ht ↦ by
    change (if t < c then (0 : ℝ) else if t = c ∨ t = d then (u (T.σ t) - u t) / T.μ t
      else if t < d then T.deltaDeriv x t else 0) = 0
    rw [ite_eq_left ht]
  have hu'c : u' c = (u (T.σ c) - u c) / T.μ c := by
    change (if c < c then (0 : ℝ) else if c = c ∨ c = d then (u (T.σ c) - u c) / T.μ c
      else if c < d then T.deltaDeriv x c else 0) = _
    rw [ite_eq_right (lt_irrefl c), ite_eq_left (Or.inl rfl)]
  have hu'd : u' d = (u (T.σ d) - u d) / T.μ d := by
    change (if d < c then (0 : ℝ) else if d = c ∨ d = d then (u (T.σ d) - u d) / T.μ d
      else if d < d then T.deltaDeriv x d else 0) = _
    rw [ite_eq_right (not_lt.mpr hcd'.le), ite_eq_left (Or.inr rfl)]
  have hu'x : ∀ t, c < t → t < d → u' t = T.deltaDeriv x t := fun t h1 h2 ↦ by
    change (if t < c then (0 : ℝ) else if t = c ∨ t = d then (u (T.σ t) - u t) / T.μ t
      else if t < d then T.deltaDeriv x t else 0) = _
    rw [ite_eq_right (not_lt.mpr h1.le), ite_eq_right (by rintro (h | h) <;> linarith),
      ite_eq_left h2]
  have hu'1 : ∀ t, d < t → u' t = 0 := fun t h ↦ by
    change (if t < c then (0 : ℝ) else if t = c ∨ t = d then (u (T.σ t) - u t) / T.μ t
      else if t < d then T.deltaDeriv x t else 0) = 0
    rw [ite_eq_right (not_lt.mpr (hcd'.trans h).le),
      ite_eq_right (by rintro (h' | h') <;> linarith), ite_eq_right (not_lt.mpr h.le)]
  change T.deltaIntegral (fun t ↦ p t * u' t ^ 2 - q t * u (T.σ t) ^ 2) a (T.σ (T.σ b)) = _
  obtain ⟨F, hF⟩ : ∃ F : ℝ → ℝ, F = fun t ↦ p t * u' t ^ 2 - q t * u (T.σ t) ^ 2 := ⟨_, rfl⟩
  rw [← hF]
  -- `[a, c)`: the integrand vanishes
  obtain ⟨i1, e1⟩ := deltaIntegral_congr_Ico_ae (f := F) ha hc hac (isRdContinuous_const T 0)
    MeasureTheory.measure_empty (fun t _ _ h2 _ ↦ by
      rw [hF]
      beta_reduce
      rw [hu'0 t h2, hu0 _ (T.sigma_le_of_lt hc h2)]
      ring)
  rw [T.deltaIntegral_const ha hc, smul_zero] at e1
  -- `[c, σ(c))` and `[d, σ(d))`: single points
  have hpt : ∀ e ∈ T, MeasureTheory.IntegrableOn F (Ico e (T.σ e)) T.deltaMeasure := by
    intro e he
    refine (deltaIntegral_congr_Ico_ae (f := F) he (T.sigma_mem he) (T.le_sigma e)
      (isRdContinuous_const T (F e)) MeasureTheory.measure_empty
      (fun t ht h1 h2 _ ↦ ?_)).1
    rcases h1.lt_or_eq with h1 | h1
    · exact absurd ht (T.not_mem_of_lt_of_lt_sigma h1 h2)
    · rw [h1]
  -- `[σ(c), d)`: integration by parts
  have hQe := IsRdContinuous.of_continuousOn (continuousOn_extend_kappa hx.1.2)
  have hxσ := (IsRdContinuous.of_continuousOn hx.1.continuousOn).sigmaComp
  have hg3 : T.IsRdContinuous (fun t ↦
      (if t ∈ T.kappa then quasiDeriv T p x t else 0) *
        (if t ∈ T.kappa then quasiDeriv T p x t else 0) * (p t)⁻¹ -
        q t * (x (T.σ t) * x (T.σ t))) :=
    ((hQe.mul hQe).mul hyp.rdContinuous_inv_p).sub (hyp.rdContinuous_q.mul (hxσ.mul hxσ))
  obtain ⟨i3, e3⟩ := deltaIntegral_congr_Ico_ae (f := F) hσc hd hcd.le hg3
    (deltaMeasure_rd_point c) (fun t ht h1 h2 hS ↦ by
      have hct : c < t := lt_of_le_of_ne ((T.le_sigma c).trans h1) (fun h ↦ hS ⟨h.symm,
        (T.mu_eq_zero_iff c).mpr (le_antisymm (by rw [h] at h1 ⊢; exact h1) (T.le_sigma c))⟩)
      have htκ := hκ2 t ht h2
      have hp0 : p t * (p t)⁻¹ = 1 := mul_inv_cancel₀ (hyp.ne_zero t ht)
      rw [hF]
      beta_reduce
      rw [hu'x t hct h2, hux _ (hct.trans_le (T.le_sigma t)) (T.sigma_le_of_lt hd h2),
        ite_eq_left htκ.1]
      unfold quasiDeriv
      linear_combination (-(p t * T.deltaDeriv x t ^ 2)) * hp0)
  rw [deltaIntegral_eq_sub_of_hasDeltaDerivAt_Ico hg3 hσc hd hcd.le
    (F := fun t ↦ x t * quasiDeriv T p x t) (fun r hr _ h2 ↦ by
      have hr2 := hκ2 r hr h2
      have hL := hx.2 r hr2
      unfold L at hL
      simp only [Pi.zero_apply] at hL
      have hp0 : p r * (p r)⁻¹ = 1 := mul_inv_cancel₀ (hyp.ne_zero r hr)
      convert (hx.1.1 r hr2.1).hasDeltaDerivAt.mul (hx.1.3 r hr2).hasDeltaDerivAt hr using 1
      simp only [ite_eq_left hr2.1]
      rw [show T.deltaDeriv (quasiDeriv T p x) r = -(q r * x (T.σ r)) by linarith]
      unfold quasiDeriv
      linear_combination (p r * T.deltaDeriv x r ^ 2) * hp0)
    ((hx.1.continuousOn d hd).mul
      ((hx.1.2 d hdκ).mono_of_mem_nhdsWithin (eventually_mem_kappa hdκ)))] at e3
  -- `[σ(d), σ²(b))`: the integrand vanishes
  obtain ⟨i5, e5⟩ := deltaIntegral_congr_Ico_ae (f := F) hσd hσσb hdσσ
    (isRdContinuous_const T 0) (deltaMeasure_rd_point d) (fun t ht h1 _ hS ↦ by
      have hdt : d < t := lt_of_le_of_ne ((T.le_sigma d).trans h1) (fun h ↦ hS ⟨h.symm,
        (T.mu_eq_zero_iff d).mpr (le_antisymm (by rw [h] at h1 ⊢; exact h1) (T.le_sigma d))⟩)
      rw [hF]
      beta_reduce
      rw [hu'1 t hdt, hu1 _ (hdt.trans_le (T.le_sigma t))]
      ring)
  rw [T.deltaIntegral_const hσd hσσb, smul_zero] at e5
  -- assemble
  obtain ⟨i12, s1⟩ := deltaIntegral_add_adjacent_of_integrableOn hac (T.le_sigma c) i1 (hpt c hc)
  obtain ⟨i123, s2⟩ := deltaIntegral_add_adjacent_of_integrableOn (hac.trans (T.le_sigma c))
    hcd.le i12 i3
  obtain ⟨i1234, s3⟩ := deltaIntegral_add_adjacent_of_integrableOn
    ((hac.trans (T.le_sigma c)).trans hcd.le) (T.le_sigma d) i123 (hpt d hd)
  obtain ⟨-, s4⟩ := deltaIntegral_add_adjacent_of_integrableOn
    (((hac.trans (T.le_sigma c)).trans hcd.le).trans (T.le_sigma d)) hdσσ i1234 i5
  rw [← s4, ← s3, ← s2, ← s1, e1, e3, e5, T.deltaIntegral_sigma F hc, T.deltaIntegral_sigma F hd,
    smul_eq_mul, smul_eq_mul]
  have hC : T.μ c * F c - x (T.σ c) * quasiDeriv T p x (T.σ c) =
      if T.μ c = 0 then -(p c * x c * T.deltaDeriv x c)
        else p c * x c * x (T.σ c) / T.μ c := by
    have hc2 : c ∈ kappa2 T := hκ2 c hc hcd'
    by_cases hμc : T.μ c = 0
    · rw [ite_eq_left hμc, hμc, zero_mul, (T.mu_eq_zero_iff c).mp hμc]
      unfold quasiDeriv
      ring
    · rw [ite_eq_right hμc]
      have hσc_gt : c < T.σ c := lt_of_le_of_ne (T.le_sigma c)
        (fun h ↦ hμc ((T.mu_eq_zero_iff c).mpr h.symm))
      have ex := (hx.1.1 c hc2.1).hasDeltaDerivAt.apply_sigma hc
      have eQ := (hx.1.3 c hc2).hasDeltaDerivAt.apply_sigma hc
      rw [smul_eq_mul] at ex eQ
      have hL := hx.2 c hc2
      unfold L at hL
      simp only [Pi.zero_apply] at hL
      rw [eQ, show T.deltaDeriv (quasiDeriv T p x) c = -(q c * x (T.σ c)) by linarith, hF]
      beta_reduce
      rw [hu'c, hux _ hσc_gt hcd.le, hu0 c le_rfl]
      unfold quasiDeriv
      rw [ex]
      field_simp
      ring
  have hD : x d * quasiDeriv T p x d + T.μ d * F d =
      if T.μ d = 0 then p d * x d * T.deltaDeriv x d
        else p d * x d * x (T.σ d) / T.μ d := by
    by_cases hμd : T.μ d = 0
    · rw [ite_eq_left hμd, hμd, zero_mul, add_zero]
      unfold quasiDeriv
      ring
    · rw [ite_eq_right hμd]
      have hσd_gt : d < T.σ d := lt_of_le_of_ne (T.le_sigma d)
        (fun h ↦ hμd ((T.mu_eq_zero_iff d).mpr h.symm))
      have ex := (hx.1.1 d hdκ).hasDeltaDerivAt.apply_sigma hd
      rw [smul_eq_mul] at ex
      rw [hF]
      beta_reduce
      rw [hu'd, hu1 _ hσd_gt, hux d hcd' le_rfl]
      unfold quasiDeriv
      rw [ex]
      field_simp
      ring
  rw [← hC, ← hD]
  ring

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
