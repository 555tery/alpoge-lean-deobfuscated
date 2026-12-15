/- Reading edition
Bounds the height of a root of a nonzero polynomial over a number field by the coefficient
height plus degree times log 2, using place-by-place estimates of leading coefficient
times root.
-/

import P.Arithmetic.N.NormalizedHeightBoundSteps

noncomputable section
namespace ArithmeticCore.WeightedCopyFamily.IsolatedPointHeightBound
open NumberField Height AdmissibleAbsValues Polynomial Module

private lemma log_height_le_of_place_bounds {K : Type*} [Field K] [AdmissibleAbsValues K] {ι ι' : Type*}
    [Fintype ι] [Fintype ι'] {x : ι → K} {y : ι' → K} (hx : x ≠ 0) (hy : y ≠ 0) {C : ℝ} (hC : 0 ≤ C)
    (hSup4 : ∀ v ∈ archAbsVal (K := K), ⨆ i, v (x i) ≤ C * ⨆ j, v (y j))
    (hnon : ∀ v ∈ nonarchAbsVal (K := K), ⨆ i, v (x i) ≤ ⨆ j, v (y j)) :
    mulHeight x ≤ C ^ totalWeight K * mulHeight y := by
  rw [mulHeight_eq hx, mulHeight_eq hy]
  calc _ ≤ (archAbsVal.map fun v ↦ C * ⨆ j, v (y j)).prod * ∏ᶠ v : nonarchAbsVal, ⨆ j, v.val (y j) :=
        mul_le_mul
          (Multiset.prod_map_le_prod_map₀ _ _ (fun v _ ↦ Real.iSup_nonneg_of_nonnegHomClass v _) hSup4)
          (finprod_le_finprod₀ (by fun_prop) (fun v ↦ Real.iSup_nonneg_of_nonnegHomClass v.val _)
            (by fun_prop) fun v ↦ hnon v.val v.prop)
          (finprod_nonneg fun v ↦ Real.iSup_nonneg_of_nonnegHomClass v.val _)
          (Multiset.prod_map_nonneg fun v _ ↦ mul_nonneg hC (Real.iSup_nonneg_of_nonnegHomClass v _))
    _ = _ := by
        rw [Multiset.prod_map_mul, Multiset.map_const', Multiset.prod_replicate, totalWeight, mul_assoc]

private lemma leading_term_eq_neg_sum_of_eval_eq_zero {F : Type*} [Field F] {p : F[X]} {a : F} (ha : p.eval a = 0) :
    p.leadingCoeff * a ^ p.natDegree = -∑ k ∈ Finset.range p.natDegree, p.coeff k * a ^ k := by
  rw [eval_eq_sum_range, Finset.sum_range_succ, coeff_natDegree] at ha
  linear_combination ha

private lemma coeff_abs_le_sup_coeffs {F : Type*} [Field F] (v : AbsoluteValue F ℝ) (p : F[X]) {k : ℕ}
    (hk : k ≤ p.natDegree) : v (p.coeff k) ≤ ⨆ j : Fin (p.natDegree + 1), v (p.coeff j) :=
  Finite.le_ciSup_of_le (f := fun j : Fin (p.natDegree + 1) ↦ v (p.coeff j)) ⟨k, Nat.lt_succ_of_le hk⟩ le_rfl

private lemma leading_coeff_abs_le_sup {F : Type*} [Field F] (v : AbsoluteValue F ℝ) (p : F[X]) :
    v p.leadingCoeff ≤ ⨆ j : Fin (p.natDegree + 1), v (p.coeff j) := by
  have h := coeff_abs_le_sup_coeffs v p (le_refl p.natDegree)
  rwa [coeff_natDegree] at h

private lemma abs_leading_coeff_mul_root_le {F : Type*} [Field F] (v : AbsoluteValue F ℝ) {p : F[X]} {a : F}
    (ha : p.eval a = 0) :
    v (p.leadingCoeff * a) ≤ 2 * ⨆ j : Fin (p.natDegree + 1), v (p.coeff j) := by
  have hcM := leading_coeff_abs_le_sup v p
  have hc0 := v.nonneg p.leadingCoeff
  have hM : 0 ≤ ⨆ j : Fin (p.natDegree + 1), v (p.coeff j) := hc0.trans hcM
  rw [map_mul]
  rcases le_or_gt (v a) 1 with h1 | h1
  · nlinarith [v.nonneg a]
  have hsum : v p.leadingCoeff * v a ^ p.natDegree ≤
      (⨆ j : Fin (p.natDegree + 1), v (p.coeff j)) * ∑ k ∈ Finset.range p.natDegree, v a ^ k := by
    calc v p.leadingCoeff * v a ^ p.natDegree = v (p.leadingCoeff * a ^ p.natDegree) := by
          rw [map_mul, map_pow]
      _ = v (∑ k ∈ Finset.range p.natDegree, p.coeff k * a ^ k) := by
          rw [leading_term_eq_neg_sum_of_eval_eq_zero ha, AbsoluteValue.map_neg]
      _ ≤ ∑ k ∈ Finset.range p.natDegree, v (p.coeff k * a ^ k) := v.sum_le _ _
      _ ≤ ∑ k ∈ Finset.range p.natDegree, (⨆ j : Fin (p.natDegree + 1), v (p.coeff j)) * v a ^ k :=
          Finset.sum_le_sum fun k hk ↦ by
            rw [map_mul, map_pow]
            exact mul_le_mul_of_nonneg_right
              (coeff_abs_le_sup_coeffs v p (Finset.mem_range.mp hk).le) (by positivity)
      _ = _ := (Finset.mul_sum ..).symm
  have hGeom := geom_sum_mul (v a) p.natDegree
  have hPowBound8 : 0 < v a ^ p.natDegree := by positivity
  have h2 : v p.leadingCoeff * v a ^ p.natDegree * (v a - 1) ≤
      (⨆ j : Fin (p.natDegree + 1), v (p.coeff j)) * (v a ^ p.natDegree - 1) := by
    rw [← hGeom, ← mul_assoc]
    exact mul_le_mul_of_nonneg_right hsum (by linarith)
  have h3 : v p.leadingCoeff * (v a - 1) * v a ^ p.natDegree ≤
      (⨆ j : Fin (p.natDegree + 1), v (p.coeff j)) * v a ^ p.natDegree := by
    nlinarith
  have h4 := le_of_mul_le_mul_right h3 hPowBound8
  nlinarith

private lemma nonarch_leading_mul_root_le_sup2 {F : Type*} [Field F] {v : AbsoluteValue F ℝ}
    (hWitness : IsNonarchimedean v) {p : F[X]} (hp : p ≠ 0) {a : F} (ha : p.eval a = 0) :
    v (p.leadingCoeff * a) ≤ ⨆ j : Fin (p.natDegree + 1), v (p.coeff j) := by
  have hcM := leading_coeff_abs_le_sup v p
  have hc0 := v.nonneg p.leadingCoeff
  have hM : 0 ≤ ⨆ j : Fin (p.natDegree + 1), v (p.coeff j) := hc0.trans hcM
  rw [map_mul]
  rcases le_or_gt (v a) 1 with h1 | h1
  · nlinarith [v.nonneg a]
  have hd : 0 < p.natDegree := by
    rcases Nat.eq_zero_or_pos p.natDegree with h0 | h0
    · have h := leading_term_eq_neg_sum_of_eval_eq_zero ha
      rw [h0, Finset.range_zero, Finset.sum_empty, neg_zero, pow_zero, mul_one,
        leadingCoeff_eq_zero] at h
      exact absurd h hp
    · exact h0
  have hsum : v p.leadingCoeff * v a ^ p.natDegree ≤
      (⨆ j : Fin (p.natDegree + 1), v (p.coeff j)) * v a ^ (p.natDegree - 1) := by
    calc v p.leadingCoeff * v a ^ p.natDegree = v (p.leadingCoeff * a ^ p.natDegree) := by
          rw [map_mul, map_pow]
      _ = v (∑ k ∈ Finset.range p.natDegree, p.coeff k * a ^ k) := by
          rw [leading_term_eq_neg_sum_of_eval_eq_zero ha, AbsoluteValue.map_neg]
      _ ≤ ⨆ k : Finset.range p.natDegree, v (p.coeff k * a ^ (k : ℕ)) := hWitness.apply_sum_le
      _ ≤ _ := by
          have : Nonempty (Finset.range p.natDegree) := ⟨⟨0, Finset.mem_range.mpr hd⟩⟩
          refine ciSup_le fun k ↦ ?_
          have hk := Finset.mem_range.mp k.2
          rw [map_mul, map_pow]
          exact mul_le_mul (coeff_abs_le_sup_coeffs v p hk.le) (pow_le_pow_right₀ h1.le (by omega))
            (by positivity) hM
  have he : v a ^ p.natDegree = v a * v a ^ (p.natDegree - 1) := by
    rw [← pow_succ', Nat.sub_add_cancel hd]
  have hPowBound8 : 0 < v a ^ (p.natDegree - 1) := by positivity
  rw [he, ← mul_assoc] at hsum
  exact le_of_mul_le_mul_right hsum hPowBound8

theorem polynomial_root_height_bound2 : PolynomialRootHeightBound4 := by
  intro F _ _ p a hp ha
  have hc : p.leadingCoeff ≠ 0 := leadingCoeff_ne_zero.mpr hp
  have hx : p.leadingCoeff • ![a, 1] ≠ 0 := by
    intro h
    have h1 := congrFun h 1
    simp only [Pi.smul_apply, Matrix.cons_val_one, Matrix.cons_val_fin_one, smul_eq_mul, mul_one,
      Pi.zero_apply] at h1
    exact hc h1
  have hy : (fun k : Fin (p.natDegree + 1) ↦ p.coeff k) ≠ 0 := by
    intro h
    have h1 := congrFun h (Fin.last _)
    simp only [Fin.val_last, coeff_natDegree, Pi.zero_apply] at h1
    exact hc h1
  have key : mulHeight ![a, 1] ≤
      2 ^ totalWeight F * mulHeight (fun k : Fin (p.natDegree + 1) ↦ p.coeff k) := by
    rw [← mulHeight_smul_eq_mulHeight ![a, 1] hc]
    refine log_height_le_of_place_bounds hx hy (by norm_num) (fun v _ ↦ ?_) (fun v hWitness ↦ ?_)
    · refine ciSup_le fun i ↦ ?_
      fin_cases i
      · exact abs_leading_coeff_mul_root_le v ha
      · show v (p.leadingCoeff * 1) ≤ _
        rw [mul_one]
        have := leading_coeff_abs_le_sup v p
        have h0 : 0 ≤ v p.leadingCoeff := v.nonneg _
        linarith
    · refine ciSup_le fun i ↦ ?_
      fin_cases i
      · exact nonarch_leading_mul_root_le_sup2 (isNonarchimedean v hWitness) hp ha
      · show v (p.leadingCoeff * 1) ≤ _
        rw [mul_one]
        exact leading_coeff_abs_le_sup v p
  rw [logHeight_eq_log_mulHeight, logHeight_eq_log_mulHeight, ← totalWeight_eq_finrank F]
  calc Real.log (mulHeight ![a, 1]) ≤
        Real.log (2 ^ totalWeight F * mulHeight (fun k : Fin (p.natDegree + 1) ↦ p.coeff k)) :=
        Real.log_le_log (mulHeight_pos _) key
    _ = _ := by
        rw [Real.log_mul (by positivity) (mulHeight_ne_zero _), Real.log_pow]
        ring

end ArithmeticCore.WeightedCopyFamily.IsolatedPointHeightBound
