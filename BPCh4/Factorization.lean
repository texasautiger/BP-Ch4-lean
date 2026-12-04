/-
Copyright (c) 2026 John M. Davis. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: John M. Davis
-/
import BPCh4.Oscillation

/-!
# Pólya and Trench factorizations, recessive solutions (Bohner & Peterson, §4.3)

Let `ω = sup T`; if `ω < ∞` it is assumed that `ρ(ω) = ω`. The interval `[a, ω)` is
`{t ∈ T | a ≤ t, t < ω}`, and limits "as `t → ω⁻`" are taken along `T`.

## Main definitions

* `BPCh4.HasLeftDenseEnd T`: `sup T = ∞`, or `ω = sup T < ∞` with `ρ(ω) = ω`.
* `BPCh4.endFilter T`: the filter of `t → ω⁻` along `T`.
* `BPCh4.BeforeEnd T t`: `t ∈ T` and `t < ω`.

## Main statements

* `BPCh4.polya_factorization` (Theorem 4.59).
* `BPCh4.trench_factorization` (Theorem 4.60).
* `BPCh4.exists_recessive` (Theorem 4.61).
* `BPCh4.leighton_wintner` (Theorem 4.64, Leighton–Wintner theorem).

## Implementation notes

* In Theorem 4.59 the factorization `Lx = ρ₁^σ {ρ₂ (ρ₁ x)^Δ}^Δ` with `ρ₁ = 1/u`,
  `ρ₂ = p u u^σ` holds for any `p ≠ 0`; the positivity `ρ₂ > 0` asserted in the book needs
  `p > 0` at right-dense points (as for (4.19)) and is stated under `p > 0`.
* The factorizations are stated as the identity on `T^{κ²}` (resp. on `[a, ω) ∩ T^{κ²}`) for
  `x ∈ 𝔻`, with the `Δ`-differentiability of `ρ₂ (ρ₁ x)^Δ` included in the conclusion.
-/

open Set Filter Topology

namespace BPCh4

open TimeScale BPCh3

variable (T : TimeScale)

/-- `sup T = ∞`, or `ω = sup T < ∞` is left-dense (`ρ(ω) = ω`). -/
def HasLeftDenseEnd : Prop :=
  (∀ t, ∃ s ∈ T, t < s) ∨ (BddAbove (T : Set ℝ) ∧ T.IsLeftDense (sSup (T : Set ℝ)))

/-- The filter of `t → ω⁻` along `T`, `ω = sup T`. -/
noncomputable def endFilter : Filter ℝ :=
  open scoped Classical in
  if BddAbove (T : Set ℝ) then 𝓝[(T : Set ℝ) ∩ Iio (sSup (T : Set ℝ))] (sSup (T : Set ℝ))
  else atTop ⊓ 𝓟 (T : Set ℝ)

/-- `t ∈ T` and `t < ω = sup T`. -/
def BeforeEnd (t : ℝ) : Prop :=
  t ∈ T ∧ ¬IsGreatest (T : Set ℝ) t

variable {T}

/-- **Theorem 4.59** (Pólya factorization). If (4.1) has a solution `u` without generalized
zeros in `T`, then for `x ∈ 𝔻`, with `ρ₁ = 1/u` and `ρ₂ = p u u^σ`,
`Lx = ρ₁^σ {ρ₂ (ρ₁ x)^Δ}^Δ` on `T^{κ²}`. -/
theorem polya_factorization {p q u x : ℝ → ℝ} (_hyp : SelfAdjointHyp T p q)
    (hu : IsSolution T p q 0 u) (hz : ∀ t ∈ T, ¬HasGenZeroAt T p u t) (hx : IsInD T p x)
    {t : ℝ} (ht : t ∈ kappa2 T) :
    T.HasDeltaDerivAt
      (fun s ↦ p s * u s * u (T.σ s) * T.deltaDeriv (fun r ↦ x r / u r) s)
      (u (T.σ t) * L T p q x t) t := by
  have hu0 : ∀ s ∈ T, u s ≠ 0 := fun s hs ↦ ne_zero_of_no_genZero hz hs
  have heq : ∀ s ∈ T.kappa, lagrangeBracket T p u x s =
      p s * u s * u (T.σ s) * T.deltaDeriv (fun r ↦ x r / u r) s := by
    intro s hs
    have hsT := T.kappa_subset hs
    have h1 := hu0 s hsT
    have h2 := hu0 _ (T.sigma_mem hsT)
    rw [lagrangeBracket_eq, ((hx.1 s hs).hasDeltaDerivAt.div (hu.1.1 s hs).hasDeltaDerivAt hsT
      h1 h2).deltaDeriv_eq hs]
    simp only [quasiDeriv]
    field_simp
  have h := (lagrange_identity (q := q) hu.1 hx ht).congr_kappa_real ht heq
  have hL : L T p q u t = 0 := hu.2 t ht
  rw [hL, mul_zero, sub_zero] at h
  exact h

/-- **Theorem 4.59**: `ρ₂ = p u u^σ > 0` on `T^κ` when `p > 0`. -/
theorem polya_factorization_pos {p q u : ℝ → ℝ} (_hyp : SelfAdjointHyp T p q)
    (hp : ∀ t ∈ T, 0 < p t) (_hu : IsSolution T p q 0 u)
    (hz : ∀ t ∈ T, ¬HasGenZeroAt T p u t) {t : ℝ} (ht : t ∈ T.kappa) :
    0 < p t * u t * u (T.σ t) := by
  have htT := T.kappa_subset ht
  have hu0 := ne_zero_of_no_genZero hz htT
  have huσ := ne_zero_of_no_genZero hz (T.sigma_mem htT)
  rcases T.sigma_eq_self_or_isRightScattered htT with hσ | hrs
  · rw [hσ, mul_assoc]
    exact mul_pos (hp t htT) (mul_self_pos.mpr hu0)
  · have h := hz _ (T.sigma_mem htT)
    simp only [HasGenZeroAt, not_or, not_and, not_lt] at h
    have h' := h.2 (T.isLeftScattered_sigma_of_isRightScattered hrs)
    rw [T.rho_sigma_of_isRightScattered hrs] at h'
    exact lt_of_le_of_ne h' (mul_ne_zero (mul_ne_zero (hp t htT).ne' hu0) huσ).symm

/-- **Theorem 4.60** (Trench factorization). Let `a ∈ T`, `p > 0`, `ω = sup T` with `ρ(ω) = ω` if
`ω < ∞`. If (4.1) has a solution that is positive on `[a, ω)`, there are functions `γ₁, γ₂`,
positive on `[a, ω)`, with `∫_a^ω Δt / γ₂(t) = ∞` (4.29), such that for every `x ∈ 𝔻`,
`Lx = γ₁^σ {γ₂ (γ₁ x)^Δ}^Δ` on `[a, ω) ∩ T^{κ²}`. -/
theorem trench_factorization {p q : ℝ → ℝ} (hyp : SelfAdjointHyp T p q)
    (hp : ∀ t ∈ T, 0 < p t) (hend : HasLeftDenseEnd T) {a : ℝ} (ha : a ∈ T)
    (hpos : ∃ u, IsSolution T p q 0 u ∧ ∀ t, BeforeEnd T t → a ≤ t → 0 < u t) :
    ∃ γ₁ γ₂ : ℝ → ℝ, (∀ t, BeforeEnd T t → a ≤ t → 0 < γ₁ t ∧ 0 < γ₂ t) ∧
      Tendsto (fun t ↦ T.deltaIntegral (fun s ↦ 1 / γ₂ s) a t) (endFilter T) atTop ∧
      ∀ x, IsInD T p x → ∀ t ∈ kappa2 T, BeforeEnd T t → a ≤ t →
        T.HasDeltaDerivAt (fun s ↦ γ₂ s * T.deltaDeriv (fun r ↦ γ₁ r * x r) s)
          (L T p q x t / γ₁ (T.σ t)) t := by
  sorry

/-- **Theorem 4.61** (recessive and dominant solutions). Let `a ∈ T`, `p > 0`, `ω = sup T` with
`ρ(ω) = ω` if `ω < ∞`. If (4.1) has a solution positive on `[a, ω)`, there is a solution `u`
positive on `[a, ω)` (a *recessive* solution at `ω`) such that every solution `v` with
`W(u, v) ≠ 0` (a *dominant* solution) satisfies `u(t)/v(t) → 0` as `t → ω⁻`,
`∫_a^ω Δt / (p u u^σ) = ∞`, `∫_b^ω Δt / (p v v^σ) < ∞` for `b < ω` close to `ω`, and (4.31)
`p v^Δ / v > p u^Δ / u` for `t < ω` close to `ω`. -/
theorem exists_recessive {p q : ℝ → ℝ} (hyp : SelfAdjointHyp T p q) (hp : ∀ t ∈ T, 0 < p t)
    (hend : HasLeftDenseEnd T) {a : ℝ} (ha : a ∈ T)
    (hpos : ∃ u, IsSolution T p q 0 u ∧ ∀ t, BeforeEnd T t → a ≤ t → 0 < u t) :
    ∃ u, IsSolution T p q 0 u ∧ (∀ t, BeforeEnd T t → a ≤ t → 0 < u t) ∧
      Tendsto (fun t ↦ T.deltaIntegral (fun s ↦ 1 / (p s * u s * u (T.σ s))) a t)
        (endFilter T) atTop ∧
      ∀ v, IsSolution T p q 0 v → (∀ t ∈ T.kappa, wronskian T u v t ≠ 0) →
        Tendsto (fun t ↦ u t / v t) (endFilter T) (𝓝 0) ∧
        (∃ b, BeforeEnd T b ∧ a ≤ b ∧ ∃ l : ℝ,
          Tendsto (fun t ↦ T.deltaIntegral (fun s ↦ 1 / (p s * v s * v (T.σ s))) b t)
            (endFilter T) (𝓝 l)) ∧
        ∀ᶠ t in endFilter T, quasiDeriv T p u t / u t < quasiDeriv T p v t / v t := by
  sorry

/-- **Theorem 4.64** (Leighton–Wintner theorem). Let `a ∈ T`, `p > 0`, `sup T = ∞`, and (4.32)
`∫_a^∞ Δt / p(t) = ∫_a^∞ q(t) Δt = ∞`. Then (4.1) is oscillatory on `[a, ∞)`. -/
theorem leighton_wintner {p q : ℝ → ℝ} (hyp : SelfAdjointHyp T p q) (hp : ∀ t ∈ T, 0 < p t)
    (hT : ∀ t, ∃ s ∈ T, t < s) {a : ℝ} (ha : a ∈ T)
    (hp_top : ∀ C : ℝ, ∃ t₁ ∈ T, ∀ t ∈ T, t₁ ≤ t → C ≤ T.deltaIntegral (fun s ↦ 1 / p s) a t)
    (hq_top : ∀ C : ℝ, ∃ t₁ ∈ T, ∀ t ∈ T, t₁ ≤ t → C ≤ T.deltaIntegral q a t) :
    IsOscillatory T p q a := by
  by_contra hosc
  obtain ⟨x, t₀, hx, ht₀, hat₀, hpos⟩ := exists_pos_solution_of_not_oscillatory hyp hp hT ha hosc
  have hq := hyp.rdContinuous_q
  have hpinv : T.IsRdContinuous (fun s ↦ 1 / p s) := by
    simpa only [one_div] using hyp.rdContinuous_inv_p
  have hk : ∀ t ∈ T, t ∈ T.kappa := fun t ht ↦ (mem_kappa2_of_unbounded hT ht).1
  -- Step 1: `x^Δ < 0` on `[T₁, ∞)`, since `z = p x^Δ / x → -∞`
  obtain ⟨t₁, -, hC⟩ := hq_top (p t₀ * riccatiSubst T p x t₀ /
    (p t₀ + T.μ t₀ * riccatiSubst T p x t₀) + T.deltaIntegral q a t₀ + 1)
  obtain ⟨T₁, hT₁, hlt⟩ := hT (max t₀ t₁)
  have hT₁₀ : t₀ < T₁ := lt_of_le_of_lt (le_max_left _ _) hlt
  have hdec : ∀ t ∈ T, T₁ ≤ t → T.deltaDeriv x t < 0 := by
    intro t ht h
    have h1 : t₀ < t := hT₁₀.trans_le h
    have hle := riccati_integral_le hyp hp hT hx hpos ht₀ ht le_rfl h1
    have hadd := T.deltaIntegral_add_adjacent hq ha ht₀ ht
    have h2 := hC t ht ((le_max_right _ _).trans (hlt.le.trans h))
    have hz : riccatiSubst T p x t < 0 := by linarith
    have hxt := hpos t ht h1.le
    have e : p t * T.deltaDeriv x t = riccatiSubst T p x t * x t := by
      rw [riccatiSubst, quasiDeriv]
      field_simp
    have hpx : p t * T.deltaDeriv x t < 0 := by
      rw [e]
      exact mul_neg_of_neg_of_pos hz hxt
    by_contra hge
    rw [not_lt] at hge
    exact absurd hpx (not_lt.mpr (mul_nonneg (hp t ht).le hge))
  -- Step 2: a minimum `m ≥ T₁` of `Q(t) = ∫_a^t q` on `[T₁, ∞)`
  have hQc : ContinuousOn (fun t ↦ T.deltaIntegral q a t) (T : Set ℝ) := fun t ht ↦
    (T.hasDeltaDerivAt_deltaIntegral hq ha ht).continuousWithinAt ht
  obtain ⟨t₂, -, hC2⟩ := hq_top (T.deltaIntegral q a T₁ + 1)
  have hK : IsCompact ((T : Set ℝ) ∩ Icc T₁ (max T₁ t₂)) := isCompact_Icc.inter_left T.isClosed
  obtain ⟨m, ⟨hmT, hm1, -⟩, hmin⟩ := hK.exists_isMinOn ⟨T₁, hT₁, le_rfl, le_max_left _ _⟩
    (hQc.mono inter_subset_left)
  have hQm : ∀ t ∈ T, m ≤ t → T.deltaIntegral q a m ≤ T.deltaIntegral q a t := by
    intro t ht hmt
    by_cases htR : t ≤ max T₁ t₂
    · exact isMinOn_iff.mp hmin t ⟨ht, hm1.trans hmt, htR⟩
    · rw [not_le] at htR
      have h1 := isMinOn_iff.mp hmin T₁ ⟨hT₁, le_rfl, le_max_left _ _⟩
      have h2 := hC2 t ht ((le_max_right _ _).trans htR.le)
      linarith
  have hQ0 : ∀ t ∈ T, m ≤ t → 0 ≤ T.deltaIntegral q m t := fun t ht hmt ↦ by
    have := T.deltaIntegral_add_adjacent hq ha hmT ht
    linarith [hQm t ht hmt]
  -- Step 3: `p x^Δ + (∫_m^t q) x` is nonincreasing, so `p x^Δ ≤ (p x^Δ)(m)` on `[m, ∞)`
  have hy : ∀ t ∈ T, m ≤ t → quasiDeriv T p x t ≤ quasiDeriv T p x m := by
    intro t ht hmt
    have hd : ∀ r ∈ T, m ≤ r → T.HasDeltaDerivAt
        (fun r ↦ quasiDeriv T p x r + T.deltaIntegral q m r * x r)
        (T.deltaIntegral q m r * T.deltaDeriv x r) r := by
      intro r hr hmr
      have hr2 := mem_kappa2_of_unbounded hT hr
      have hL : T.deltaDeriv (quasiDeriv T p x) r + q r * x (T.σ r) = 0 := hx.2 r hr2
      convert (hx.1.3 r hr2).hasDeltaDerivAt.add
        ((T.hasDeltaDerivAt_deltaIntegral hq hmT hr).mul' (hx.1.1 r (hk r hr)).hasDeltaDerivAt
          hr) using 1
      linarith
    have h := le_of_hasDeltaDerivAt_nonpos
      (f' := fun r ↦ T.deltaIntegral q m r * T.deltaDeriv x r) hmT ht hmt
      (fun r hr h1 _ ↦ ⟨hd r hr h1, mul_nonpos_of_nonneg_of_nonpos (hQ0 r hr h1)
        (hdec r hr (hm1.trans h1)).le⟩)
      ((hd t ht hmt).continuousWithinAt ht)
    simp only [T.deltaIntegral_self, zero_mul, add_zero] at h
    have := mul_nonneg (hQ0 t ht hmt) (hpos t ht (hT₁₀.le.trans (hm1.trans hmt))).le
    linarith
  -- Step 4: `x(t) ≤ x(m) + (p x^Δ)(m) ∫_m^t Δs/p`, which tends to `-∞`
  have hym : quasiDeriv T p x m < 0 := mul_neg_of_pos_of_neg (hp m hmT) (hdec m hmT hm1)
  have hx_le : ∀ t ∈ T, m ≤ t →
      x t ≤ x m + quasiDeriv T p x m * T.deltaIntegral (fun s ↦ 1 / p s) m t := by
    intro t ht hmt
    have hd : ∀ r ∈ T, m ≤ r → T.HasDeltaDerivAt
        (fun r ↦ x r - quasiDeriv T p x m * T.deltaIntegral (fun s ↦ 1 / p s) m r)
        ((quasiDeriv T p x r - quasiDeriv T p x m) / p r) r := by
      intro r hr _
      have hpr := (hp r hr).ne'
      convert (hx.1.1 r (hk r hr)).hasDeltaDerivAt.sub
        ((T.hasDeltaDerivAt_deltaIntegral hpinv hmT hr).const_mul (quasiDeriv T p x m)) using 1
      simp only [quasiDeriv]
      field_simp
    have h := le_of_hasDeltaDerivAt_nonpos hmT ht hmt
      (fun r hr h1 _ ↦ ⟨hd r hr h1, div_nonpos_of_nonpos_of_nonneg
        (by linarith [hy r hr h1]) (hp r hr).le⟩)
      ((hd t ht hmt).continuousWithinAt ht)
    simp only [T.deltaIntegral_self, mul_zero, sub_zero] at h
    linarith
  obtain ⟨t₃, -, hC3⟩ := hp_top (T.deltaIntegral (fun s ↦ 1 / p s) a m +
    (x m + 1) / -quasiDeriv T p x m)
  obtain ⟨t, ht, htlt⟩ := hT (max m t₃)
  have hmt : m ≤ t := (le_max_left _ _).trans htlt.le
  have h1 := hx_le t ht hmt
  have h2 := hC3 t ht ((le_max_right _ _).trans htlt.le)
  have hadd := T.deltaIntegral_add_adjacent hpinv ha hmT ht
  have hP : (x m + 1) / -quasiDeriv T p x m ≤ T.deltaIntegral (fun s ↦ 1 / p s) m t := by
    linarith
  have h3 : quasiDeriv T p x m * T.deltaIntegral (fun s ↦ 1 / p s) m t ≤ -(x m + 1) := by
    have := mul_le_mul_of_nonneg_left hP (neg_nonneg.mpr hym.le)
    rw [mul_div_cancel₀ _ (neg_ne_zero.mpr hym.ne)] at this
    linarith
  have := hpos t ht (hT₁₀.le.trans (hm1.trans hmt))
  linarith

end BPCh4
