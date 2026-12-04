/-
Copyright (c) 2026 John M. Davis. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: John M. Davis
-/
import BPCh4.Eigenvalue.Oscillation

/-!
# The number of eigenvalues (Bohner & Peterson, Theorem 4.105)

## Main statements

* `BPCh4.SLProblem.encard_eigenvalues` (Theorem 4.105).

## Implementation notes

Write `N = |[a, b]|`, `d = def(β - αμ(ρ(a)))`, and `E`, `F` for the sets of eigenvalues of
(4.52) and (4.51).

* Upper bound. If `N < ∞`, an eigenfunction of (4.52) for `λ*_{k+1}` has `k` generalized zeros
  in `(a, b)` (Theorem 4.103) at points of `(a, b)` other than `σ(a)` when `d = 1`, so
  `|E| ≤ N - 1 - d`. The interlacing gives `|F| ≤ |E| + 1` for `δ ≠ 0`.
* Lower bound. Theorem 4.104 is applied to test functions `y = c₀ y₀ + ∑ c_j y_j`, where
  `y₀` solves `y^ΔΔ = 0` with the initial values of (4.51) at `ρ(a)` and `y_j` solves
  `y^ΔΔ = f_j` with zero initial values, for tent functions `f_j`. The book gives no details
  here.
-/

open Set Filter Topology

namespace BPCh4

open TimeScale BPCh3

namespace SLProblem

variable {T : TimeScale} (P : SLProblem T)

/-- The points of `[a, b]`. -/
def Iab : Set ℝ := {t | t ∈ T ∧ P.a ≤ t ∧ t ≤ P.b}

theorem isRightScattered_of_finite (hfin : P.Iab.Finite) {t : ℝ} (ht : t ∈ T) (hat : P.a ≤ t)
    (htb : t < P.b) : T.IsRightScattered t := by
  rcases T.sigma_eq_self_or_isRightScattered ht with hσ | hrs
  · exfalso
    have hS : {s | s ∈ P.Iab ∧ t < s}.Finite := hfin.subset fun s hs ↦ hs.1
    obtain ⟨m, ⟨⟨-, -, hmb⟩, htm⟩, hmin⟩ := Set.exists_min_image _ id hS
      ⟨P.b, ⟨P.b_mem_T, P.a_lt_b.le, le_rfl⟩, htb⟩
    obtain ⟨s, hsT, hts, hsm⟩ :=
      (T.isRightDense_iff ht).1 ⟨ht, hσ, P.b, P.b_mem_T, htb⟩ (m - t) (by linarith)
    have := hmin s ⟨⟨hsT, hat.trans hts.le, by linarith⟩, hts⟩
    simp only [id] at this
    linarith
  · exact hrs

theorem genZeros_subset_Iab (y : ℝ → ℝ) : P.genZeros y ⊆ P.Iab := by
  rintro t ⟨ht, ⟨h1, h2, -⟩ | ⟨h1, h2, -⟩⟩
  · exact ⟨ht, h1.le, h2.le⟩
  · exact ⟨ht, h1.le, h2⟩

theorem sol_sigma_a_ne_zero {ν : ℝ} (hd : P.β - P.α * T.μ (T.ρ P.a) = 0)
    (hrs : T.IsRightScattered P.a) : P.sol ν (T.σ P.a) ≠ 0 := by
  intro h
  have hx := P.sol_isSolution ν
  have hak := P.mem_kappa_of_le_b P.a_mem P.a_lt_b.le
  have hpos := P.sq_add_sq_pos hx (P.sol_ne_zero ν) hak
  have ha : P.sol ν P.a = 0 := by rw [P.sol_a, hd]
  have hs := sol_sigma hx.1 hak
  rw [h, ha, zero_add] at hs
  have hd' : T.deltaDeriv (P.sol ν) P.a = 0 :=
    (mul_eq_zero.1 hs.symm).resolve_left hrs.mu_pos.ne'
  rw [ha, hd'] at hpos; norm_num at hpos

theorem not_mem_genZeros_b {y : ℝ → ℝ} (hb : y P.b = 0) : P.b ∉ P.genZeros y := by
  rintro ⟨-, ⟨-, h, -⟩ | ⟨-, -, -, h⟩⟩
  · exact lt_irrefl _ h
  · rw [hb, mul_zero] at h; exact lt_irrefl _ h

theorem encard_defect_set :
    {t | t = T.σ P.a ∧ P.β - P.α * T.μ (T.ρ P.a) = 0}.encard =
      defect (P.β - P.α * T.μ (T.ρ P.a)) := by
  unfold defect
  split_ifs with h
  · rw [show {t | t = T.σ P.a ∧ P.β - P.α * T.μ (T.ρ P.a) = 0} = {T.σ P.a} by
      ext t; simp [h], encard_singleton]
  · rw [show {t | t = T.σ P.a ∧ P.β - P.α * T.μ (T.ρ P.a) = 0} = ∅ by
      ext t; simp [h], encard_empty]

/-- An eigenfunction of (4.52) has its generalized zeros in `(a, b) \ D`, where `D = {σ(a)}`
if `x(a) = 0` and `D = ∅` otherwise. -/
theorem genZeros_add_le (hfin : P.Iab.Finite) {e : ℝ} (he : P.sol e P.b = 0) :
    (P.genZeros (P.sol e)).encard + 2 + defect (P.β - P.α * T.μ (T.ρ P.a)) ≤
      P.Iab.encard := by
  have hars := P.isRightScattered_of_finite hfin P.a_mem le_rfl P.a_lt_b
  set S := P.genZeros (P.sol e)
  set D := {t | t = T.σ P.a ∧ P.β - P.α * T.μ (T.ρ P.a) = 0}
  have hsub : S ∪ {P.a} ∪ {P.b} ∪ D ⊆ P.Iab := by
    refine union_subset (union_subset (union_subset (P.genZeros_subset_Iab _) ?_) ?_) ?_
    · rintro t rfl; exact ⟨P.a_mem, le_rfl, P.a_lt_b.le⟩
    · rintro t rfl; exact ⟨P.b_mem_T, P.a_lt_b.le, le_rfl⟩
    · rintro t ⟨rfl, -⟩
      exact ⟨T.sigma_mem P.a_mem, T.le_sigma _, T.sigma_le_of_lt P.b_mem_T P.a_lt_b⟩
  have h1 : Disjoint S {P.a} := by
    rw [disjoint_singleton_right]
    rintro ⟨-, ⟨h, -⟩ | ⟨h, -⟩⟩ <;> exact lt_irrefl _ h
  have h2 : Disjoint (S ∪ {P.a}) {P.b} := by
    rw [disjoint_singleton_right]
    rintro (h | h)
    · exact P.not_mem_genZeros_b he h
    · exact P.a_lt_b.ne' h
  have h3 : Disjoint (S ∪ {P.a} ∪ {P.b}) D := by
    rw [Set.disjoint_right]
    rintro t ⟨rfl, hd⟩
    have hx0 := P.sol_sigma_a_ne_zero (ν := e) hd hars
    rintro ((h | h) | h)
    · rcases h with ⟨-, ⟨-, -, h⟩ | ⟨-, -, -, h⟩⟩
      · exact hx0 h
      · rw [T.rho_sigma_of_isRightScattered hars, P.sol_a, hd, zero_mul] at h
        exact lt_irrefl _ h
    · exact hars.lt_sigma.ne' h
    · rw [h] at hx0; exact hx0 he
  have := encard_le_encard hsub
  rw [encard_union_eq h3, encard_union_eq h2, encard_union_eq h1, encard_singleton,
    encard_singleton, P.encard_defect_set] at this
  convert this using 2
  rw [add_assoc, one_add_one_eq_two]

/-- The upper bound in Theorem 4.105 for (4.52): `|E| ≤ N - 1 - d`. -/
theorem dirichlet_bound (hfin : P.Iab.Finite) (k : ℕ)
    (hk : (k : ℕ∞) < {ν | P.dirichlet.IsEigenvalue ν}.encard) :
    (k : ℕ∞) + 2 + defect (P.β - P.α * T.μ (T.ρ P.a)) ≤ P.Iab.encard := by
  obtain ⟨S, hSE, hSk⟩ := exists_subset_encard_eq (Order.add_one_le_of_lt hk)
  have hSfin : S.Finite := Set.finite_of_encard_eq_coe (k := k + 1) (by rw [hSk]; rfl)
  obtain ⟨l, hlS, hcount⟩ := exists_encard_lt_eq hSfin (k := k)
    (by rw [hSk]; exact_mod_cast Nat.lt_succ_self k)
  have hl : P.sol l P.b = 0 := (P.dirichlet_isEigenvalue_iff l).1 (hSE hlS)
  have hle : (k : ℕ∞) ≤ (P.genZeros (P.sol l)).encard := by
    rw [← hcount, ← zeroCount, P.zeroCount_eq]
    exact encard_le_encard fun e ⟨he, hel⟩ ↦ ⟨hSE he, hel⟩
  exact (add_le_add (add_le_add hle le_rfl) le_rfl).trans (P.genZeros_add_le hfin hl)

/-! ### Test functions for Theorem 4.104 -/

theorem inner_sum_left {ι : Type*} (s : Finset ι) (c : ι → ℝ) {G : ι → ℝ → ℝ}
    (hG : ∀ i, ContinuousOn (G i) (T : Set ℝ)) {f : ℝ → ℝ}
    (hf : ContinuousOn f (T : Set ℝ)) :
    P.inner (fun t ↦ ∑ i ∈ s, c i * G i (T.σ t)) (fun t ↦ f (T.σ t)) =
      ∑ i ∈ s, c i * P.inner (fun t ↦ G i (T.σ t)) (fun t ↦ f (T.σ t)) := by
  unfold inner
  have e : (fun t ↦ (∑ i ∈ s, c i * G i (T.σ t)) * f (T.σ t)) =
      fun t ↦ ∑ i ∈ s, c i * (G i (T.σ t) * f (T.σ t)) := by
    funext t; rw [Finset.sum_mul]; exact Finset.sum_congr rfl fun i _ ↦ by ring
  rw [e, deltaIntegral_sum_mul s c (fun i ↦ (isRdContinuous_sigma (hG i)).mul
    (isRdContinuous_sigma hf)) P.rho_a_mem P.b_mem_T]

/-- If `‖y^σ‖ = 0`, then `y^σ = 0` on `[ρ(a), b)`. -/
theorem sigma_eq_zero_of_inner_self {y : ℝ → ℝ} (hy : ContinuousOn y (T : Set ℝ))
    (h : P.inner (fun t ↦ y (T.σ t)) (fun t ↦ y (T.σ t)) = 0) :
    ∀ t ∈ T, T.ρ P.a ≤ t → t < P.b → y (T.σ t) = 0 := by
  have hrb := P.rho_a_lt_b
  have hg : T.IsRdContinuous (fun τ ↦ y (T.σ τ) * y (T.σ τ)) :=
    (isRdContinuous_sigma hy).mul (isRdContinuous_sigma hy)
  unfold inner at h
  rw [T.deltaIntegral_of_le _ hrb.le] at h
  have hae := (MeasureTheory.setIntegral_eq_zero_iff_of_nonneg_ae
    (Filter.Eventually.of_forall fun τ ↦ mul_self_nonneg _) (hg.integrableOn_Ico P.rho_a_mem
      P.b_mem_T)).mp h
  intro t ht h1 h2
  exact mul_self_eq_zero.1 (eq_zero_of_ae_eq_zero hg P.b_mem_T hae ht h1 h2)

/-- Linear algebra for the test functions: from more than `k + 1` generators `G_i ∈ 𝔻` with
`R_a(G_i) = 0`, whose combinations satisfying the boundary condition `u y(b) + v y^Δ(b) = 0` are
determined by their values `y^σ` on `[ρ(a), b)`, one gets an admissible `y` with `y^σ ≠ 0`
orthogonal to `k` given functions. -/
theorem exists_test {ι : Type*} [Fintype ι] {k : ℕ} (G : ι → ℝ → ℝ)
    (hG : ∀ i, IsInD T 1 (G i)) (hRa : ∀ i, P.Ra (G i) = 0) (u v : ℝ)
    (hind : ∀ c : ι → ℝ,
      u * ∑ i, c i * G i P.b + v * ∑ i, c i * T.deltaDeriv (G i) P.b = 0 →
      (∀ t ∈ T, T.ρ P.a ≤ t → t < P.b → ∑ i, c i * G i (T.σ t) = 0) → c = 0)
    (xs : Fin k → ℝ → ℝ) (hxs : ∀ j, ContinuousOn (xs j) (T : Set ℝ))
    (hcard : k + 1 < Fintype.card ι) :
    ∃ y, IsInD T 1 y ∧ P.Ra y = 0 ∧ u * y P.b + v * T.deltaDeriv y P.b = 0 ∧
      P.norm (fun t ↦ y (T.σ t)) ≠ 0 ∧
      ∀ j, P.inner (fun t ↦ y (T.σ t)) (fun t ↦ xs j (T.σ t)) = 0 := by
  classical
  obtain ⟨i₀⟩ : Nonempty ι := Fintype.card_pos_iff.1 (by omega)
  have hGc : ∀ i, ContinuousOn (G i) (T : Set ℝ) := fun i ↦ (hG i).continuousOn
  let M : Matrix (Option (Fin k)) ι ℝ := Matrix.of fun r i ↦ match r with
    | none => u * G i P.b + v * T.deltaDeriv (G i) P.b
    | some j => P.inner (fun t ↦ G i (T.σ t)) (fun t ↦ xs j (T.σ t))
  have hker : LinearMap.ker M.mulVecLin ≠ ⊥ := LinearMap.ker_ne_bot_of_finrank_lt (by
    simp only [Module.finrank_fintype_fun_eq_card, Fintype.card_option, Fintype.card_fin]
    exact hcard)
  obtain ⟨c, hc, hc0⟩ := (Submodule.ne_bot_iff _).1 hker
  rw [LinearMap.mem_ker, Matrix.mulVecLin_apply] at hc
  have hrow : ∀ r, ∑ i, M r i * c i = 0 := fun r ↦ by
    have := congrFun hc r
    simpa only [Matrix.mulVec, dotProduct, Pi.zero_apply] using this
  set y : ℝ → ℝ := fun t ↦ ∑ i, c i * G i t
  have hyD := (P.isInD_sum Finset.univ (hG i₀) (c := c) hG).1
  have hΔ : ∀ t ∈ T.kappa, T.deltaDeriv y t = ∑ i, c i * T.deltaDeriv (G i) t :=
    fun t ht ↦ P.deltaDeriv_sum _ (hG i₀) c hG ht
  have hB : u * y P.b + v * T.deltaDeriv y P.b = 0 := by
    rw [hΔ _ P.b_mem]
    have := hrow none
    simp only [M, Matrix.of_apply] at this
    rw [← this, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun i _ ↦ by ring
  refine ⟨y, hyD, ?_, hB, fun hn ↦ hc0 ?_, fun j ↦ ?_⟩
  · change P.α * y (T.ρ P.a) + P.β * T.deltaDeriv y (T.ρ P.a) = 0
    rw [hΔ _ P.rho_a_mem_kappa, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_eq_zero fun i _ ↦ ?_
    have := hRa i
    change P.α * G i (T.ρ P.a) + P.β * T.deltaDeriv (G i) (T.ρ P.a) = 0 at this
    linear_combination c i * this
  · have h0 : P.inner (fun t ↦ y (T.σ t)) (fun t ↦ y (T.σ t)) = 0 := by
      have := P.inner_self_pos (f := fun t ↦ y (T.σ t))
      by_contra hne
      have hge : 0 ≤ P.inner (fun t ↦ y (T.σ t)) (fun t ↦ y (T.σ t)) := by
        unfold inner
        exact deltaIntegral_nonneg_of_nonneg P.rho_a_lt_b.le fun t _ _ _ ↦ mul_self_nonneg _
      unfold norm at hn
      rw [Real.sqrt_eq_zero hge] at hn
      exact hne hn
    exact hind c (by rw [← hΔ _ P.b_mem]; exact hB)
      (P.sigma_eq_zero_of_inner_self hyD.continuousOn h0)
  · rw [P.inner_sum_left _ c hGc (hxs j)]
    have := hrow (some j)
    simp only [M, Matrix.of_apply] at this
    rw [← this]
    exact Finset.sum_congr rfl fun i _ ↦ by ring

end SLProblem

end BPCh4
