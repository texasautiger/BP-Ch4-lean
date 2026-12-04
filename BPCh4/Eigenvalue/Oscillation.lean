/-
Copyright (c) 2026 John M. Davis. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: John M. Davis
-/
import BPCh4.Eigenvalue.Picone

/-!
# Oscillation and comparison theorems, Rayleigh's principle (Bohner & Peterson, §4.5)

## Main definitions

* `BPCh4.SLProblem.IsKthEigenvalue P k λ`: `λ` is an eigenvalue with exactly `k` eigenvalues
  below it, i.e. `λ = λ_{k+1}` in the book's numbering `λ₁ < λ₂ < ⋯`.
* `BPCh4.SLProblem.rayleigh P y`: the Rayleigh quotient `R(y) = -⟨L(y), y^σ⟩ / ‖y^σ‖²`.

## Main statements

* `BPCh4.SLProblem.zeroCount_eq` (Theorem 4.103).
* `BPCh4.SLProblem.dirichlet_le_rayleigh` (Theorem 4.104).
* `BPCh4.SLProblem.encard_eigenvalues` (Theorem 4.105).
* `BPCh4.SLProblem.finite_eigenvalues_le`, `BPCh4.SLProblem.oscillation` (Theorem 4.106).
* `BPCh4.SLProblem.comparison` (Theorem 4.107).
* `BPCh4.SLProblem.rayleigh_principle` (Theorem 4.108).

## Implementation notes

* Eigenvalues are referred to by the number of eigenvalues below them instead of an enumeration
  `λ₁ < λ₂ < ⋯` (with `λ_p = ∞` when fewer than `p` exist): `λ_{k+1}` is "the" `λ` with
  `IsKthEigenvalue P k λ`. Theorem 4.103 (`λ ∈ (λ*_k, λ*_{k+1}]` ⇒ `n(λ) = k`) is stated as
  `n(λ) = #{λ* eigenvalue of (4.52) : λ* < λ}`.
* The invertibility of the matrix `Z*` in Theorem 4.103 is an auxiliary statement used in the
  proofs of Theorems 4.103 and 4.104; it is not stated separately.
* Theorem 4.104 is stated for the comparison problem (4.52), whose eigenvalues it bounds (the
  printed constraint under the infimum is partly lost); this is how it is used in the proof of
  Theorem 4.105.
* `def α = 0` if `α ≠ 0` and `def α = 1` if `α = 0` (Theorem 4.105).
-/

open Set Filter Topology

namespace BPCh4

open TimeScale BPCh3

namespace SLProblem

variable {T : TimeScale} (P : SLProblem T)

/-- `λ` is an eigenvalue of (4.51) with exactly `k` eigenvalues below it (`λ = λ_{k+1}`). -/
def IsKthEigenvalue (k : ℕ) (lam : ℝ) : Prop :=
  P.IsEigenvalue lam ∧ {ν | P.IsEigenvalue ν ∧ ν < lam}.encard = k

/-- The Rayleigh quotient `R(y) = -⟨L(y), y^σ⟩ / ‖y^σ‖²`. -/
noncomputable def rayleigh (y : ℝ → ℝ) : ℝ :=
  -P.inner (L T 1 P.q y) (fun t ↦ y (T.σ t)) / P.norm (fun t ↦ y (T.σ t)) ^ 2

/-- `def α = 0` if `α ≠ 0`, `def α = 1` if `α = 0`. -/
noncomputable def defect (r : ℝ) : ℕ∞ :=
  open scoped Classical in if r = 0 then 1 else 0

/-! ### Continuity in `λ`, eigenvalues bounded below -/

theorem continuous_charFun : Continuous P.charFun :=
  continuous_iff_continuousAt.2 fun lam ↦ by
    obtain ⟨_, _, h, -⟩ := P.hasDerivAt_charFun lam
    exact h.continuousAt

theorem isClosed_eigenvalues : IsClosed {ν | P.IsEigenvalue ν} := by
  simp only [isEigenvalue_iff]
  exact isClosed_eq P.continuous_charFun continuous_const

theorem exists_lower_bound : ∃ L, ∀ ν, P.IsEigenvalue ν → L < ν := by
  obtain ⟨L, hL⟩ := Filter.eventually_atBot.1 P.charFun_pos_atBot
  refine ⟨L, fun ν hν ↦ ?_⟩
  by_contra h
  push Not at h
  rw [isEigenvalue_iff] at hν
  have := hL ν h
  rw [hν] at this
  exact lt_irrefl 0 this

theorem dirichlet_isEigenvalue_iff (ν : ℝ) :
    P.dirichlet.IsEigenvalue ν ↔ P.sol ν P.b = 0 := by
  rw [isEigenvalue_iff]
  change 1 * P.sol ν P.b + 0 * T.deltaDeriv (P.sol ν) P.b = 0 ↔ _
  simp

/-! ### A discrete intermediate value theorem -/

/-- If `y(u) ≠ 0` and `y(u) y(w) ≤ 0`, then `y` has a zero, or changes sign between `ρ(t)` and
`t`, at some `t ∈ (u, w]`. -/
theorem exists_zero_or_sign_change {y : ℝ → ℝ} (hy : ContinuousOn y (T : Set ℝ)) {u w : ℝ}
    (hu : u ∈ T) (hw : w ∈ T) (huw : u ≤ w) (h : y u * y w ≤ 0) (hu0 : y u ≠ 0) :
    ∃ t ∈ T, u < t ∧ t ≤ w ∧ (y t = 0 ∨ (T.IsLeftScattered t ∧ y (T.ρ t) * y t < 0)) := by
  by_contra hno
  push Not at hno
  have hwin : ∀ s ∈ T, y s ≠ 0 → ∃ δ > 0, ∀ r ∈ T, |r - s| < δ → 0 < y r * y s := by
    intro s hs h0
    obtain ⟨δ, hδ, hδ'⟩ := Metric.continuousWithinAt_iff.mp (hy s hs) |y s| (abs_pos.2 h0)
    refine ⟨δ, hδ, fun r hr hrs ↦ mul_pos_of_abs_sub_lt ?_⟩
    have := hδ' hr (by rwa [Real.dist_eq])
    rwa [Real.dist_eq] at this
  have key : ∀ s ∈ T, u ≤ s → s ≤ w → 0 < y s * y u := by
    refine T.induction_Icc hu (mul_self_pos.2 hu0) ?_ ?_ ?_
    · intro s hs hus hsw hrs hS
      have hσ := T.sigma_le_of_lt hw hsw
      obtain ⟨h1, h2⟩ := hno _ (T.sigma_mem hs) (hus.trans_lt hrs.lt_sigma) hσ
      have h3 := h2 (T.isLeftScattered_sigma_of_isRightScattered hrs)
      rw [T.rho_sigma_of_isRightScattered hrs] at h3
      have h4 : 0 < y s * y (T.σ s) := by
        rcases h3.lt_or_eq with h5 | h5
        · exact h5
        · rcases mul_eq_zero.1 h5.symm with h6 | h6
          · rw [h6, zero_mul] at hS; exact absurd hS (lt_irrefl 0)
          · exact absurd h6 h1
      nlinarith [mul_pos hS h4, sq_nonneg (y s)]
    · intro s hs _ _ _ hS
      obtain ⟨δ, hδ, hδ'⟩ := hwin s hs (left_ne_zero_of_mul hS.ne')
      refine ⟨δ, hδ, fun r hr hsr hrδ _ ↦ ?_⟩
      have h1 := hδ' r hr (abs_sub_lt_of_mem' hsr.le le_rfl hrδ)
      nlinarith [mul_pos h1 hS, sq_nonneg (y s)]
    · intro s hs hus hsw hld hprev
      obtain ⟨δ, hδ, hδ'⟩ := hwin s hs (hno s hs hus hsw).1
      obtain ⟨r, hr, h1, h2⟩ :=
        (T.isLeftDense_iff hs).1 hld (min δ (s - u)) (lt_min hδ (sub_pos.2 hus))
      have hur : u ≤ r := by linarith [min_le_right δ (s - u)]
      have e1 := hδ' r hr
        (abs_sub_lt_of_mem le_rfl h2.le (by linarith [min_le_left δ (s - u)]))
      have e2 := hprev r hr hur h2
      nlinarith [mul_pos e1 e2, sq_nonneg (y r)]
  have := key w hw huw le_rfl
  linarith [mul_comm (y u) (y w)]

theorem one_le_genZerosIoc_of_sign {y : ℝ → ℝ} (hy : ContinuousOn y (T : Set ℝ)) {u w : ℝ}
    (hu : u ∈ T) (hw : w ∈ T) (hau : P.a ≤ u) (huw : u ≤ w) (h : y u * y w ≤ 0)
    (hu0 : y u ≠ 0) : 1 ≤ (P.genZerosIoc y u w).encard := by
  obtain ⟨t, ht, hut, htw, hz⟩ := exists_zero_or_sign_change hy hu hw huw h hu0
  exact one_le_encard_iff_nonempty.2 ⟨t, ⟨ht, hau.trans_lt hut, htw, hz⟩, hut⟩

/-! ### Theorem 4.103

The twin of `genZerosLe_le`: for `ν` near `λ`, `x(·, ν)` has at least as many generalized zeros
in `(a, s]` as `x(·, λ)`, except for a zero of `x(·, λ)` at `s` that `x(·, ν)` has not reached
yet. Together they show that `n` is locally constant, except at a zero `λ` of `x(b, ·)`,
where it jumps by one. -/

/-- The invariant for the lower bound on the zero count. -/
theorem genZerosLe_ge (lam : ℝ) : ∀ s ∈ T, P.a ≤ s → s ≤ P.b →
    ∀ᶠ ν in 𝓝 lam,
      (P.genZerosLe (P.sol lam) s).encard ≤ (P.genZerosLe (P.sol ν) s).encard + 1 ∧
      ((P.sol lam s = 0 → 0 ≤ P.sol ν s * T.deltaDeriv (P.sol lam) s) →
        (P.genZerosLe (P.sol lam) s).encard ≤ (P.genZerosLe (P.sol ν) s).encard) := by
  have hx := P.sol_isSolution lam
  have hne := P.sol_ne_zero lam
  have hxν : ∀ ν, IsInD T 1 (P.sol ν) := fun ν ↦ (P.sol_isSolution ν).1
  have hD0 : ∀ t ∈ T, t ≤ P.b → P.sol lam t = 0 → T.deltaDeriv (P.sol lam) t ≠ 0 :=
    fun t ht htb h0 h ↦ by
      have := P.sq_add_sq_pos hx hne (P.mem_kappa_of_le_b ht htb)
      rw [h0, h] at this; norm_num at this
  have hunifD : ∀ ε > 0, ∀ᶠ ν in 𝓝 lam, ∀ r ∈ T, T.ρ P.a ≤ r → r ≤ P.b →
      |T.deltaDeriv (P.sol ν) r - T.deltaDeriv (P.sol lam) r| < ε :=
    fun ε hε ↦ (P.sol_unif lam hε).mono fun ν h r hr h1 h2 ↦ (h r hr h1 h2).2
  have hunif : ∀ ε > 0, ∀ᶠ ν in 𝓝 lam, ∀ r ∈ T, T.ρ P.a ≤ r → r ≤ P.b →
      |P.sol ν r - P.sol lam r| < ε :=
    fun ε hε ↦ (P.sol_unif lam hε).mono fun ν h r hr h1 h2 ↦ (h r hr h1 h2).1
  have hsgn : ∀ t ∈ T, P.a ≤ t → t ≤ P.b → P.sol lam t ≠ 0 →
      ∀ᶠ ν in 𝓝 lam, 0 < P.sol ν t * P.sol lam t := fun t ht hat htb h0 ↦
    P.eventually_sol_mul_pos lam ht (P.rho_a_le_a.trans hat) htb h0
  refine T.induction_Icc P.a_mem ?_ ?_ ?_ ?_
  · -- `s = a`
    have e : ∀ y, P.genZerosLe y P.a = ∅ := fun y ↦
      eq_empty_iff_forall_notMem.2 fun t ⟨_, h1, h2, _⟩ ↦ absurd h1 (not_lt.2 h2)
    exact Eventually.of_forall fun ν ↦ ⟨by simp [e], fun _ ↦ by simp [e]⟩
  · -- right-scattered step
    intro s hs has hsb hrs hev
    have hσT := T.sigma_mem hs
    have hlt := hrs.lt_sigma
    have hσb : T.σ s ≤ P.b := T.sigma_le_of_lt P.b_mem_T hsb
    have hμ : 0 < T.μ s := (T.mu_pos_iff s).2 hlt
    have hsk := P.mem_kappa_of_le_b hs hsb.le
    have hs2 := P.mem_kappa2_of_lt_b hs hsb
    have hB := sol_sigma hx.1 hsk
    have hD := P.deltaDeriv_sigma hx hs2
    have hpos := P.sq_add_sq_pos hx hne hsk
    have hsplit : ∀ y, (P.genZerosLe y (T.σ s)).encard =
        (P.genZerosLe y s).encard + (P.genZerosIoc y s (T.σ s)).encard :=
      fun y ↦ P.encard_genZerosLe hlt.le
    have hev2 : ∀ᶠ ν in 𝓝 lam, (P.sol lam s ≠ 0 → 0 < P.sol ν s * P.sol lam s) ∧
        (P.sol lam (T.σ s) ≠ 0 → 0 < P.sol ν (T.σ s) * P.sol lam (T.σ s)) := by
      refine Eventually.and ?_ ?_
      · by_cases h : P.sol lam s = 0
        · exact Eventually.of_forall fun _ h' ↦ absurd h h'
        · exact (hsgn s hs has hsb.le h).mono fun _ h' _ ↦ h'
      · by_cases h : P.sol lam (T.σ s) = 0
        · exact Eventually.of_forall fun _ h' ↦ absurd h h'
        · exact (hsgn _ hσT (has.trans hlt.le) hσb h).mono fun _ h' _ ↦ h'
    filter_upwards [hev, hev2] with ν ⟨h1, h2⟩ ⟨h3, h4⟩
    rw [hsplit, hsplit]
    have hNx1 := P.genZerosIoc_sigma_encard_le_one (y := P.sol lam) (s := s)
    by_cases hB0 : P.sol lam (T.σ s) = 0
    · have hA0 : P.sol lam s ≠ 0 := by
        intro hA
        have hd : T.deltaDeriv (P.sol lam) s = 0 := by
          rw [hB0, hA, zero_add] at hB
          exact (mul_eq_zero.1 hB.symm).resolve_left hμ.ne'
        rw [hA, hd] at hpos; norm_num at hpos
      have hDσ : T.deltaDeriv (P.sol lam) (T.σ s) = T.deltaDeriv (P.sol lam) s := by
        rw [hD, hB0]; ring
      have hAD : P.sol lam s * T.deltaDeriv (P.sol lam) s < 0 := by
        have e : T.μ s * T.deltaDeriv (P.sol lam) s = -P.sol lam s := by linarith
        have h2' : 0 < P.sol lam s ^ 2 := by positivity
        have h3' : P.sol lam s * T.deltaDeriv (P.sol lam) s * T.μ s = -P.sol lam s ^ 2 := by
          linear_combination P.sol lam s * e
        by_contra hc
        push Not at hc
        nlinarith [mul_nonneg hc hμ.le]
      have hg := h2 fun h ↦ absurd h hA0
      have hAν := h3 hA0
      refine ⟨(add_le_add hg hNx1).trans (add_le_add le_self_add le_rfl), fun hnp ↦ ?_⟩
      have hnp' := hnp hB0
      rw [hDσ] at hnp'
      have hNν : 1 ≤ (P.genZerosIoc (P.sol ν) s (T.σ s)).encard := by
        refine P.one_le_genZerosIoc_sigma has hrs ?_
        rcases hnp'.lt_or_eq with h5 | h5
        · right
          by_contra hc
          push Not at hc
          nlinarith [mul_pos hAν h5, mul_nonneg hc (neg_nonneg.2 hAD.le)]
        · left
          refine (mul_eq_zero.1 h5.symm).resolve_right fun h ↦ ?_
          rw [h, mul_zero] at hAD
          exact lt_irrefl 0 hAD
      exact (add_le_add hg hNx1).trans (add_le_add le_rfl hNν)
    · have hBx := h4 hB0
      suffices key : (P.genZerosLe (P.sol lam) s).encard +
          (P.genZerosIoc (P.sol lam) s (T.σ s)).encard ≤
          (P.genZerosLe (P.sol ν) s).encard + (P.genZerosIoc (P.sol ν) s (T.σ s)).encard from
        ⟨key.trans le_self_add, fun _ ↦ key⟩
      by_cases hA0 : P.sol lam s = 0
      · have hNx := P.genZerosIoc_sigma_encard_eq_zero (y := P.sol lam) hrs hB0
          (by rw [hA0, zero_mul])
        rw [hNx, add_zero]
        have hBD : 0 < P.sol ν (T.σ s) * T.deltaDeriv (P.sol lam) s := by
          rw [hB, hA0, zero_add] at hBx; nlinarith
        by_cases hp : P.sol ν s * T.deltaDeriv (P.sol lam) s < 0
        · have hNν : 1 ≤ (P.genZerosIoc (P.sol ν) s (T.σ s)).encard := by
            refine P.one_le_genZerosIoc_sigma has hrs (Or.inr ?_)
            have hD2 : 0 < T.deltaDeriv (P.sol lam) s ^ 2 := by
              have : T.deltaDeriv (P.sol lam) s ≠ 0 := right_ne_zero_of_mul hBD.ne'
              positivity
            by_contra hc; push Not at hc
            nlinarith [mul_neg_of_neg_of_pos hp hBD, mul_nonneg hc hD2.le]
          exact h1.trans (add_le_add le_rfl hNν)
        · push Not at hp
          exact (h2 fun _ ↦ hp).trans le_self_add
      · have hAx := h3 hA0
        have hg := h2 fun h ↦ absurd h hA0
        by_cases hAB : P.sol lam s * P.sol lam (T.σ s) < 0
        · have hNν : 1 ≤ (P.genZerosIoc (P.sol ν) s (T.σ s)).encard := by
            refine P.one_le_genZerosIoc_sigma has hrs (Or.inr ?_)
            nlinarith [mul_pos hAx hBx]
          exact add_le_add hg (hNx1.trans hNν)
        · push Not at hAB
          rw [P.genZerosIoc_sigma_encard_eq_zero (y := P.sol lam) hrs hB0 hAB, add_zero]
          exact hg.trans le_self_add
  · -- right-dense step
    intro t ht hat htb _ hev
    have hrt : T.ρ P.a ≤ t := P.rho_a_le_a.trans hat
    have htk := P.mem_kappa_of_le_b ht htb.le
    have hsplit : ∀ y {s}, t ≤ s → (P.genZerosLe y s).encard =
        (P.genZerosLe y t).encard + (P.genZerosIoc y t s).encard :=
      fun y _ h ↦ P.encard_genZerosLe h
    by_cases h0 : P.sol lam t = 0
    · have hd0 := hD0 t ht htb.le h0
      obtain ⟨δ, hδ, hwx, hwν⟩ :=
        P.exists_sign_window (continuousWithinAt_deltaDeriv hx.1 htk) hd0 hunifD
      refine ⟨δ, hδ, fun s hs hts hsδ hsb ↦ ?_⟩
      have hdx : ∀ r ∈ T, t ≤ r → r < s → 0 < T.deltaDeriv (P.sol lam) r *
          T.deltaDeriv (P.sol lam) t :=
        fun r hr h1 h2 ↦ hwx r hr (abs_sub_lt_of_mem' h1 h2.le hsδ)
      have hNx := P.genZerosIoc_encard_eq_zero_of_nonneg hx.1 ht hsb hdx (by rw [h0, zero_mul])
      have hXs : 0 < P.sol lam s * T.deltaDeriv (P.sol lam) t := by
        have := P.mul_lt_of_deriv hx.1 ht hs hts hsb hdx
        rwa [h0, zero_mul] at this
      have hXs0 : P.sol lam s ≠ 0 := left_ne_zero_of_mul hXs.ne'
      filter_upwards [hev, hsgn s hs (hat.trans hts.le) hsb hXs0] with ν ⟨e1, e2⟩ hν
      suffices key : (P.genZerosLe (P.sol lam) s).encard ≤ (P.genZerosLe (P.sol ν) s).encard
        from ⟨key.trans le_self_add, fun _ ↦ key⟩
      rw [hsplit _ hts.le, hsplit _ hts.le, hNx, add_zero]
      by_cases hp : P.sol ν t * T.deltaDeriv (P.sol lam) t < 0
      · refine e1.trans (add_le_add le_rfl ?_)
        refine P.one_le_genZerosIoc_of_sign (hxν ν).continuousOn ht hs hat hts.le ?_
          (left_ne_zero_of_mul hp.ne)
        have hD2 : 0 < T.deltaDeriv (P.sol lam) t ^ 2 := by positivity
        by_contra hc; push Not at hc
        nlinarith [mul_pos hν hXs, mul_neg_of_neg_of_pos hp (mul_pos hν hXs),
          mul_pos hc hD2]
      · push Not at hp
        exact (e2 fun _ ↦ hp).trans le_self_add
    · obtain ⟨δ, hδ, hwx, hwν⟩ := P.exists_sign_window (hx.1.continuousOn t ht) h0 hunif
      refine ⟨δ, hδ, fun s hs hts hsδ hsb ↦ ?_⟩
      have hNx := P.genZerosIoc_encard_eq_zero_of_sign (y := P.sol lam) ht
        fun r hr h1 h2 ↦ hwx r hr (abs_sub_lt_of_mem' h1 h2 hsδ)
      filter_upwards [hev, hwν] with ν ⟨_, e2⟩ hν
      suffices key : (P.genZerosLe (P.sol lam) s).encard ≤ (P.genZerosLe (P.sol ν) s).encard
        from ⟨key.trans le_self_add, fun _ ↦ key⟩
      rw [hsplit _ hts.le, hsplit _ hts.le, hNx, add_zero]
      exact (e2 fun h ↦ absurd h h0).trans le_self_add
  · -- left-dense step
    intro t ht hat htb hld hprev
    have htk := P.mem_kappa_of_le_b ht htb
    have hpick : ∀ δ > 0, ∃ r₀ ∈ T, P.a ≤ r₀ ∧ t - δ < r₀ ∧ r₀ < t := fun δ hδ ↦ by
      obtain ⟨r₀, hr₀, h1, h2⟩ :=
        (T.isLeftDense_iff ht).1 hld (min δ (t - P.a)) (lt_min hδ (sub_pos.2 hat))
      exact ⟨r₀, hr₀, by linarith [min_le_right δ (t - P.a)],
        by linarith [min_le_left δ (t - P.a)], h2⟩
    by_cases h0 : P.sol lam t = 0
    · have hd0 := hD0 t ht htb h0
      obtain ⟨δ, hδ, hwx, -⟩ :=
        P.exists_sign_window (continuousWithinAt_deltaDeriv hx.1 htk) hd0 hunifD
      obtain ⟨r₀, hr₀, har, htr, hrt₀⟩ := hpick δ hδ
      have hsplit : ∀ y, (P.genZerosLe y t).encard =
          (P.genZerosLe y r₀).encard + (P.genZerosIoc y r₀ t).encard :=
        fun y ↦ P.encard_genZerosLe hrt₀.le
      have hdx : ∀ r ∈ T, r₀ ≤ r → r < t → 0 < T.deltaDeriv (P.sol lam) r *
          T.deltaDeriv (P.sol lam) t :=
        fun r hr h1 h2 ↦ hwx r hr (abs_sub_lt_of_mem h1 h2.le htr)
      have hNx1 := P.genZerosIoc_encard_le_one hx.1 hr₀ htb hdx
      have hXr : P.sol lam r₀ * T.deltaDeriv (P.sol lam) t < 0 := by
        have := P.mul_lt_of_deriv hx.1 hr₀ ht hrt₀ htb hdx
        rwa [h0, zero_mul] at this
      have hXr0 : P.sol lam r₀ ≠ 0 := left_ne_zero_of_mul hXr.ne
      filter_upwards [hprev r₀ hr₀ har hrt₀, hsgn r₀ hr₀ har (hrt₀.le.trans htb) hXr0]
        with ν ⟨_, e2⟩ hν
      have hg := e2 fun h ↦ absurd h hXr0
      rw [hsplit, hsplit]
      refine ⟨(add_le_add hg hNx1).trans (add_le_add le_self_add le_rfl), fun hnp ↦ ?_⟩
      refine add_le_add hg (hNx1.trans ?_)
      refine P.one_le_genZerosIoc_of_sign (hxν ν).continuousOn hr₀ ht har hrt₀.le ?_
        (left_ne_zero_of_mul hν.ne')
      have hnp' := hnp h0
      have hD2 : 0 < T.deltaDeriv (P.sol lam) t ^ 2 := by positivity
      by_contra hc; push Not at hc
      nlinarith [mul_neg_of_pos_of_neg hν hXr, mul_nonneg hnp'
        (neg_nonneg.2 (mul_neg_of_pos_of_neg hν hXr).le), mul_pos hc hD2]
    · obtain ⟨δ, hδ, hwx, hwν⟩ := P.exists_sign_window (hx.1.continuousOn t ht) h0 hunif
      obtain ⟨r₀, hr₀, har, htr, hrt₀⟩ := hpick δ hδ
      have hsplit : ∀ y, (P.genZerosLe y t).encard =
          (P.genZerosLe y r₀).encard + (P.genZerosIoc y r₀ t).encard :=
        fun y ↦ P.encard_genZerosLe hrt₀.le
      have hNx := P.genZerosIoc_encard_eq_zero_of_sign (y := P.sol lam) hr₀
        fun r hr h1 h2 ↦ hwx r hr (abs_sub_lt_of_mem h1 h2 htr)
      have hXr0 : P.sol lam r₀ ≠ 0 :=
        left_ne_zero_of_mul (hwx r₀ hr₀ (abs_sub_lt_of_mem le_rfl hrt₀.le htr)).ne'
      filter_upwards [hprev r₀ hr₀ har hrt₀] with ν ⟨_, e2⟩
      have hg := e2 fun h ↦ absurd h hXr0
      suffices key : (P.genZerosLe (P.sol lam) t).encard ≤ (P.genZerosLe (P.sol ν) t).encard
        from ⟨key.trans le_self_add, fun _ ↦ key⟩
      rw [hsplit, hsplit, hNx, add_zero]
      exact hg.trans le_self_add

theorem encard_genZerosLe_b (y : ℝ → ℝ) :
    (P.genZerosLe y P.b).encard =
      (P.genZeros y).encard + open scoped Classical in if y P.b = 0 then 1 else 0 := by
  by_cases hb : y P.b = 0
  · have e : P.genZerosLe y P.b = P.genZeros y ∪ {P.b} := by
      refine (P.genZerosLe_subset y).antisymm (union_subset (P.genZeros_subset_genZerosLe y) ?_)
      rintro t rfl
      exact ⟨P.b_mem_T, P.a_lt_b, le_rfl, Or.inl hb⟩
    rw [e, encard_union_eq, encard_singleton, ite_eq_left hb]
    rw [disjoint_singleton_right]
    rintro ⟨_, ⟨-, h, -⟩ | ⟨-, -, -, h⟩⟩
    · exact lt_irrefl _ h
    · rw [hb, mul_zero] at h; exact lt_irrefl _ h
  · rw [ite_eq_right hb, add_zero]
    exact congrArg encard ((P.genZerosLe_subset_of_ne y hb).antisymm
      (P.genZeros_subset_genZerosLe y))

/-- If `x(b, λ) = 0`, then `x(b, ν) x^Δ(b, λ)` has the sign of `ν - λ` for `ν` near `λ`. -/
theorem sol_b_sign {lam : ℝ} (h0 : P.sol lam P.b = 0) :
    (∀ᶠ ν in 𝓝[<] lam, P.sol ν P.b * T.deltaDeriv (P.sol lam) P.b < 0) ∧
      ∀ᶠ ν in 𝓝[>] lam, 0 < P.sol ν P.b * T.deltaDeriv (P.sol lam) P.b := by
  obtain ⟨d₀, d₁, h₀, -, hid⟩ := P.hasDerivAt_sol lam P.b_mem_T P.rho_a_lt_b.le le_rfl
  have hpos := P.integral_sq_pos (P.sol_isSolution lam) (P.sol_ne_zero lam)
  set D := T.deltaDeriv (P.sol lam) P.b
  have hd : 0 < d₀ * D := by rw [h0, zero_mul, zero_sub] at hid; linarith
  have hh : HasDerivAt (fun ν ↦ P.sol ν P.b * D) (d₀ * D) lam := h₀.mul_const D
  have hs := (hasDerivAt_iff_tendsto_slope.1 hh).eventually (lt_mem_nhds hd)
  have hs' : ∀ ν, slope (fun ν ↦ P.sol ν P.b * D) lam ν = P.sol ν P.b * D / (ν - lam) := by
    intro ν; rw [slope_def_field, h0, zero_mul, sub_zero]
  constructor
  · filter_upwards [nhdsWithin_mono _ (fun _ h ↦ ne_of_lt h) hs, self_mem_nhdsWithin]
      with ν h1 h2
    rw [hs'] at h1
    rcases div_pos_iff.1 h1 with ⟨-, h⟩ | ⟨h, -⟩
    · exact absurd h (not_lt.2 (sub_nonpos.2 (le_of_lt h2)))
    · exact h
  · filter_upwards [nhdsWithin_mono _ (fun _ h ↦ ne_of_gt h) hs, self_mem_nhdsWithin]
      with ν h1 h2
    rw [hs'] at h1
    rcases div_pos_iff.1 h1 with ⟨h, -⟩ | ⟨-, h⟩
    · exact h
    · exact absurd h (not_lt.2 (sub_nonneg.2 (le_of_lt h2)))

/-- `n` is locally constant, except that it jumps by one just after a zero `λ` of `x(b, ·)`. -/
theorem zeroCount_local (lam : ℝ) :
    (∀ᶠ ν in 𝓝[<] lam, P.zeroCount ν = P.zeroCount lam) ∧
      ∀ᶠ ν in 𝓝[>] lam, P.zeroCount ν =
        P.zeroCount lam + open scoped Classical in if P.sol lam P.b = 0 then 1 else 0 := by
  obtain ⟨-, hle⟩ := P.genZerosLe_le lam P.b P.b_mem_T P.a_lt_b.le le_rfl
  have hge := P.genZerosLe_ge lam P.b P.b_mem_T P.a_lt_b.le le_rfl
  have hn : ∀ ν, P.sol ν P.b ≠ 0 → (P.genZerosLe (P.sol ν) P.b).encard = P.zeroCount ν :=
    fun ν h ↦ by rw [encard_genZerosLe_b, ite_eq_right h, add_zero]; rfl
  by_cases h0 : P.sol lam P.b = 0
  · have hn0 : (P.genZerosLe (P.sol lam) P.b).encard = P.zeroCount lam + 1 := by
      rw [encard_genZerosLe_b, ite_eq_left h0]; rfl
    obtain ⟨hl, hr⟩ := P.sol_b_sign h0
    rw [ite_eq_left h0]
    constructor
    · filter_upwards [nhdsWithin_le_nhds hle, nhdsWithin_le_nhds hge, hl] with ν e1 e2 hν
      have hb : P.sol ν P.b ≠ 0 := left_ne_zero_of_mul hν.ne
      have := le_antisymm (e1.2 h0 hν) e2.1
      rw [hn0, hn ν hb] at this
      exact WithTop.add_right_cancel ENat.one_ne_top this
    · filter_upwards [nhdsWithin_le_nhds hle, nhdsWithin_le_nhds hge, hr] with ν e1 e2 hν
      have hb : P.sol ν P.b ≠ 0 := left_ne_zero_of_mul hν.ne'
      rw [← hn0, ← hn ν hb]
      exact le_antisymm e1.1 (e2.2 fun _ ↦ hν.le)
  · rw [ite_eq_right h0, add_zero]
    have hev : ∀ᶠ ν in 𝓝 lam, P.zeroCount ν = P.zeroCount lam := by
      filter_upwards [hle, hge, P.eventually_sol_mul_pos lam P.b_mem_T P.rho_a_lt_b.le le_rfl h0]
        with ν e1 e2 hν
      rw [← hn ν (left_ne_zero_of_mul hν.ne'), ← hn lam h0]
      exact le_antisymm e1.1 (e2.2 fun h ↦ absurd h h0)
    exact ⟨nhdsWithin_le_nhds hev, nhdsWithin_le_nhds hev⟩

/-- The number of eigenvalues of (4.52) below `λ`. -/
theorem dirichletCount_local (lam : ℝ) :
    (∀ᶠ ν in 𝓝[<] lam, {e | P.dirichlet.IsEigenvalue e ∧ e < ν}.encard =
        {e | P.dirichlet.IsEigenvalue e ∧ e < lam}.encard) ∧
      ∀ᶠ ν in 𝓝[>] lam, {e | P.dirichlet.IsEigenvalue e ∧ e < ν}.encard =
        {e | P.dirichlet.IsEigenvalue e ∧ e < lam}.encard +
          open scoped Classical in if P.sol lam P.b = 0 then 1 else 0 := by
  obtain ⟨ε, hε, hiso⟩ := Metric.eventually_nhds_iff.1
    (eventually_nhdsWithin_iff.1 (P.dirichlet.isolated lam))
  have hno : ∀ e, |e - lam| < ε → e ≠ lam → ¬P.dirichlet.IsEigenvalue e := fun e h1 h2 ↦
    hiso (by rwa [Real.dist_eq]) h2
  constructor
  · filter_upwards [Ioo_mem_nhdsLT (sub_lt_self lam hε)] with ν ⟨h1, h2⟩
    congr 1
    ext e
    refine ⟨fun ⟨he, hlt⟩ ↦ ⟨he, hlt.trans h2⟩, fun ⟨he, hlt⟩ ↦ ⟨he, ?_⟩⟩
    by_contra hc
    push Not at hc
    exact hno e (abs_sub_lt_of_mem hc hlt.le (by linarith)) hlt.ne he
  · filter_upwards [Ioo_mem_nhdsGT (lt_add_of_pos_right lam hε)] with ν ⟨h1, h2⟩
    have e : {e | P.dirichlet.IsEigenvalue e ∧ e < ν} =
        {e | P.dirichlet.IsEigenvalue e ∧ e < lam} ∪ {e | e = lam ∧ P.sol lam P.b = 0} := by
      ext e
      constructor
      · rintro ⟨he, hlt⟩
        rcases lt_trichotomy e lam with h | h | h
        · exact Or.inl ⟨he, h⟩
        · exact Or.inr ⟨h, h ▸ (P.dirichlet_isEigenvalue_iff e).1 he⟩
        · exact absurd he (hno e (abs_sub_lt_of_mem' h.le hlt.le (by linarith)) h.ne')
      · rintro (⟨he, hlt⟩ | ⟨rfl, h⟩)
        · exact ⟨he, hlt.trans h1⟩
        · exact ⟨(P.dirichlet_isEigenvalue_iff _).2 h, h1⟩
    rw [e, encard_union_eq]
    · congr 1
      split_ifs with h
      · rw [show {e | e = lam ∧ P.sol lam P.b = 0} = {lam} by ext e; simp [h],
          encard_singleton]
      · rw [show {e | e = lam ∧ P.sol lam P.b = 0} = ∅ by ext e; simp [h], encard_empty]
    · rw [Set.disjoint_left]
      rintro e ⟨-, hlt⟩ ⟨rfl, -⟩
      exact lt_irrefl _ hlt

/-- A real induction: two functions that agree near `-∞`, are left continuous, and have the
same jumps from the right agree everywhere. -/
theorem eq_of_local {g h : ℝ → ℕ∞} (hbot : ∀ᶠ ν in atBot, g ν = h ν)
    (hl : ∀ lam, ∀ᶠ ν in 𝓝[<] lam, g ν = g lam ∧ h ν = h lam)
    (hr : ∀ lam, g lam = h lam → ∀ᶠ ν in 𝓝[>] lam, g ν = h ν) (lam : ℝ) : g lam = h lam := by
  by_contra hne
  set S := {ν | g ν ≠ h ν}
  obtain ⟨L, hL⟩ := Filter.eventually_atBot.1 hbot
  have hS : S.Nonempty := ⟨lam, hne⟩
  have hbdd : BddBelow S := ⟨L, fun s hs ↦ by
    by_contra h; exact hs (hL s (not_le.1 h).le)⟩
  set m := sInf S
  have hm : g m = h m := by
    obtain ⟨ν, ⟨e1, e2⟩, hν⟩ := ((hl m).and self_mem_nhdsWithin).exists
    have : g ν = h ν := by
      by_contra h'
      exact not_le.2 hν (csInf_le hbdd h')
    rw [← e1, ← e2, this]
  obtain ⟨u, hu, hsub⟩ := mem_nhdsGT_iff_exists_Ioo_subset.1 (hr m hm)
  obtain ⟨s, hs, hsu⟩ := exists_lt_of_csInf_lt hS (show m < u from hu)
  have hms : m < s := (csInf_le hbdd hs).lt_of_ne fun h' ↦ hs (h' ▸ hm)
  exact hs (hsub ⟨hms, hsu⟩)

/-- **Theorem 4.103.** `n(λ) = k` for `λ ∈ (λ*_k, λ*_{k+1}]`, where `λ*_1 < λ*_2 < ⋯` are the
eigenvalues of (4.52): `n(λ)` is the number of eigenvalues of (4.52) below `λ`. -/
theorem zeroCount_eq (lam : ℝ) :
    P.zeroCount lam = {ν | P.dirichlet.IsEigenvalue ν ∧ ν < lam}.encard := by
  refine eq_of_local ?_ (fun l ↦ (P.zeroCount_local l).1.and (P.dirichletCount_local l).1)
    (fun l hl ↦ ?_) lam
  · obtain ⟨L, hL⟩ := P.dirichlet.exists_lower_bound
    filter_upwards [P.zeroCount_atBot, eventually_le_atBot L] with ν h1 h2
    rw [h1, eq_comm, encard_eq_zero, eq_empty_iff_forall_notMem]
    exact fun e ⟨he, hlt⟩ ↦ absurd ((hL e he).trans hlt) (not_lt.2 h2)
  · filter_upwards [(P.zeroCount_local l).2, (P.dirichletCount_local l).2] with ν h1 h2
    rw [h1, h2, hl]

/-- **Theorem 4.104.** Let `λ*_1 < ⋯ < λ*_k` be the first `k` eigenvalues of (4.52), with
eigenfunctions `x*_ν`, `‖x*_ν^σ‖ = 1`. If `y ∈ 𝔻`, `R_a(y) = 0`, `y(b) = 0`, `y^σ ≠ 0` and
`y^σ ⊥ x*_ν^σ` for `ν ≤ k`, then (4.52) has a `(k+1)`-st eigenvalue `λ*_{k+1} ≤ R(y)`. -/
theorem dirichlet_le_rayleigh {k : ℕ} {ls : Fin k → ℝ} {xs : Fin k → ℝ → ℝ}
    (hls : ∀ i : Fin k, P.dirichlet.IsKthEigenvalue i (ls i))
    (hxs : ∀ i, P.dirichlet.IsEigenfunction (ls i) (xs i))
    (hnorm : ∀ i, P.norm (fun t ↦ xs i (T.σ t)) = 1) {y : ℝ → ℝ} (hy : IsInD T 1 y)
    (hya : P.Ra y = 0) (hyb : y P.b = 0) (hy0 : P.norm (fun t ↦ y (T.σ t)) ≠ 0)
    (horth : ∀ i, P.inner (fun t ↦ y (T.σ t)) (fun t ↦ xs i (T.σ t)) = 0) :
    ∃ l, P.dirichlet.IsKthEigenvalue k l ∧ l ≤ P.rayleigh y := by
  sorry

/-- **Theorem 4.105.** The number of eigenvalues of (4.51) is
`|[a, b]| - def(β - αμ(ρ(a))) - def δ`. -/
theorem encard_eigenvalues :
    {lam | P.IsEigenvalue lam}.encard =
      {t | t ∈ T ∧ P.a ≤ t ∧ t ≤ P.b}.encard - defect (P.β - P.α * T.μ (T.ρ P.a)) -
        defect P.δ := by
  sorry

/-- **Theorem 4.106** (first part). The eigenvalues of (4.51) can be arranged as
`-∞ < λ₁ < λ₂ < ⋯`: there are finitely many below any bound. -/
theorem finite_eigenvalues_le (l : ℝ) : {lam | P.IsEigenvalue lam ∧ lam ≤ l}.Finite := by
  sorry

/-- **Theorem 4.106** (oscillation theorem). An eigenfunction for `λ_{k+1}` has exactly `k`
generalized zeros in the open interval `(a, b)`. -/
theorem oscillation {k : ℕ} {lam : ℝ} (hk : P.IsKthEigenvalue k lam) {x : ℝ → ℝ}
    (hx : P.IsEigenfunction lam x) : (P.genZeros x).encard = k := by
  sorry

/-- **Theorem 4.107** (comparison theorem). `λ_k ≤ λ*_k < λ_{k+1}`. -/
theorem comparison {k : ℕ} {l l' : ℝ} (hl : P.IsKthEigenvalue k l)
    (hl' : P.dirichlet.IsKthEigenvalue k l') :
    l ≤ l' ∧ ∀ l'', P.IsKthEigenvalue (k + 1) l'' → l' < l'' := by
  sorry

/-- **Theorem 4.108** (Rayleigh's principle). Let `λ₁ < ⋯ < λ_{k+1}` be the first `k + 1`
eigenvalues of (4.51) with eigenfunctions `x_ν`, `‖x_ν^σ‖ = 1`. Then
`λ_{k+1} = min {R(y) : R_a(y) = R_b(y) = 0, ⟨y^σ, x_ν^σ⟩ = 0 for ν ≤ k}`. -/
theorem rayleigh_principle {k : ℕ} {ls : Fin (k + 1) → ℝ} {xs : Fin (k + 1) → ℝ → ℝ}
    (hls : ∀ i : Fin (k + 1), P.IsKthEigenvalue i (ls i))
    (hxs : ∀ i, P.IsEigenfunction (ls i) (xs i))
    (hnorm : ∀ i, P.norm (fun t ↦ xs i (T.σ t)) = 1) :
    P.rayleigh (xs (Fin.last k)) = ls (Fin.last k) ∧
      ∀ y, IsInD T 1 y → P.Ra y = 0 → P.Rb y = 0 → P.norm (fun t ↦ y (T.σ t)) ≠ 0 →
        (∀ i : Fin k, P.inner (fun t ↦ y (T.σ t)) (fun t ↦ xs i.castSucc (T.σ t)) = 0) →
        ls (Fin.last k) ≤ P.rayleigh y := by
  sorry

end SLProblem

end BPCh4
