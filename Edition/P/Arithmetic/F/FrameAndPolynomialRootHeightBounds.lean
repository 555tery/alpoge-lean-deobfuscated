/- Reading edition
Combines local absolute value estimates to bound a frame’s logarithmic height by its first
coordinate height and to control heights of roots of small polynomials.
-/

import P.Arithmetic.U.UniformQuadrupleHeightReduction

noncomputable section

namespace ArithmeticCore.DiophantineExamples.Field

open Classical MvPolynomial ArithmeticCore.ValuationComplexes ArithmeticCore.PadicCubicGrowth ArithmeticCore.DiophantineExamples.ExplicitInequalities2 IntermediateField NumberField Height Module
open IsDedekindDomain GaussNorm

namespace frame_and_root_height_bounds

open AdmissibleAbsValues in
theorem logHeight_le_of_place_bounds2 {K : Type} [Field K] [AdmissibleAbsValues K] {ι ι' : Type} [Finite ι]
    [Finite ι'] (x : ι → K) (y : ι' → K) (hx : x ≠ 0) (C : ℝ) (hC : 1 ≤ C)
    (hSup4 : ∀ v ∈ archAbsVal (K := K), ∀ j, v (y j) ≤ C * ⨆ i, v (x i))
    (hna : ∀ v ∈ nonarchAbsVal (K := K), ∀ j, v (y j) ≤ ⨆ i, v (x i)) :
    logHeight y ≤ totalWeight K * Real.log C + logHeight x := by
  rcases eq_or_ne y 0 with rfl | hy
  · have h1 : 0 ≤ Real.log C := Real.log_nonneg hC
    have h2 := logHeight_nonneg x
    simp only [logHeight_zero]
    positivity
  have : Nonempty ι' := (Function.ne_iff.mp hy).nonempty
  have hle : mulHeight y ≤ C ^ totalWeight K * mulHeight x := by
    rw [mulHeight_eq hy, mulHeight_eq hx, ← mul_assoc]
    have hA : (archAbsVal.map fun v ↦ ⨆ j, v (y j)).prod ≤
        C ^ totalWeight K * (archAbsVal.map fun v ↦ ⨆ i, v (x i)).prod := by
      have e : C ^ totalWeight K * (archAbsVal.map fun v ↦ ⨆ i, v (x i)).prod =
          (archAbsVal.map fun v ↦ C * ⨆ i, v (x i)).prod := by
        rw [Multiset.prod_map_mul, Multiset.map_const', Multiset.prod_replicate, totalWeight]
      rw [e]
      exact Multiset.prod_map_le_prod_map₀ _ _
        (fun v _ ↦ Real.iSup_nonneg_of_nonnegHomClass v _)
        fun v hWitness ↦ ciSup_le fun j ↦ hSup4 v hWitness j
    have hN : ∏ᶠ v : nonarchAbsVal (K := K), ⨆ j, v.val (y j) ≤
        ∏ᶠ v : nonarchAbsVal (K := K), ⨆ i, v.val (x i) :=
      finprod_le_finprod₀ (by fun_prop (disch := assumption))
        (fun v ↦ Real.iSup_nonneg_of_nonnegHomClass v.val _) (by fun_prop (disch := assumption))
        fun v ↦ ciSup_le fun j ↦ hna v.val v.prop j
    gcongr
    · exact finprod_nonneg fun v ↦ Real.iSup_nonneg_of_nonnegHomClass v.val _
    · exact mul_nonneg (by positivity)
        (Multiset.prod_map_nonneg fun v _ ↦ Real.iSup_nonneg_of_nonnegHomClass v _)
  have hDegZero : 0 < C := by linarith
  simp only [logHeight_eq_log_mulHeight]
  calc Real.log (mulHeight y) ≤ Real.log (C ^ totalWeight K * mulHeight x) :=
        Real.log_le_log (mulHeight_pos y) hle
    _ = totalWeight K * Real.log C + Real.log (mulHeight x) := by
        rw [Real.log_mul (by positivity) (mulHeight_ne_zero x), Real.log_pow]

theorem iSup_abs_pair_one {K : Type} [Field K] (v : AbsoluteValue K ℝ) (x : K) :
    ⨆ i, v (![x, 1] i) = max (v x) 1 := by
  apply le_antisymm
  · refine ciSup_le fun i ↦ ?_
    fin_cases i <;> simp
  · refine max_le ?_ ?_
    · exact Finite.le_ciSup_of_le (0 : Fin 2) (by simp)
    · exact Finite.le_ciSup_of_le (1 : Fin 2) (by simp)

theorem mul_le_of_mul_pow_le_mul_pow_pred {A B u : ℝ} {D : ℕ} (hD : 1 ≤ D) (hu : 0 < u) (h : A * u ^ D ≤ B * u ^ (D - 1)) :
    A * u ≤ B := by
  have e : u ^ D = u * u ^ (D - 1) := by rw [← pow_succ']; congr 1; omega
  rw [e, ← mul_assoc] at h
  exact le_of_mul_le_mul_right h (pow_pos hu _)

theorem pow_mul_pow_le_mul_pow_pred {M t u : ℝ} {i j D : ℕ} (hM : 1 ≤ M) (hPos12 : 0 ≤ t) (ht : t ≤ M) (hu : M ≤ u)
    (hij : i + j ≤ D) (hj : j < D) : t ^ i * u ^ j ≤ M * u ^ (D - 1) := by
  have h1 : t ^ i ≤ M ^ (D - j) :=
    (pow_le_pow_left₀ hPos12 ht i).trans (pow_le_pow_right₀ hM (by omega))
  have h2 : M ^ (D - j) = M * M ^ (D - 1 - j) := by rw [← pow_succ']; congr 1; omega
  have h3 : M ^ (D - 1 - j) ≤ u ^ (D - 1 - j) := pow_le_pow_left₀ (by linarith) hu _
  have h4 : u ^ (D - 1 - j) * u ^ j = u ^ (D - 1) := by rw [← pow_add]; congr 1; omega
  have hu0 : 0 ≤ u := by linarith
  calc t ^ i * u ^ j ≤ M * M ^ (D - 1 - j) * u ^ j := by
        rw [← h2]; exact mul_le_mul_of_nonneg_right h1 (pow_nonneg hu0 _)
    _ ≤ M * u ^ (D - 1 - j) * u ^ j := by gcongr
    _ = M * u ^ (D - 1) := by rw [mul_assoc, h4]

end frame_and_root_height_bounds

namespace frame_and_root_height_bounds

theorem nonarchimedean_int_cast_le_one {K : Type} [Field K] (v : AbsoluteValue K ℝ) (hWitness : IsNonarchimedean v) (z : ℤ) :
    v (z : K) ≤ 1 :=
  IsNonarchimedean.apply_intCast_le_one (by simp) (by simp) (fun a ↦ v.map_neg a) hWitness

theorem abs_int_cast_le_natAbs {K : Type} [Field K] (v : AbsoluteValue K ℝ) (z : ℤ) :
    v (z : K) ≤ (z.natAbs : ℝ) := by
  rw [← v.apply_natAbs_eq]
  exact_mod_cast v.apply_nat_le_self z.natAbs

theorem aeval_pair_eq_sum_support2 {K : Type} [Field K] (Ψ : MvPolynomial (Fin 2) ℤ) (x y : K) :
    aeval ![x, y] Ψ = ∑ m ∈ Ψ.support, (Ψ.coeff m : K) * (x ^ m 0 * y ^ m 1) := by
  rw [aeval_def, eval₂_eq']
  refine Finset.sum_congr rfl fun m _ ↦ ?_
  simp [Fin.prod_univ_two]

theorem mono {Ψ : MvPolynomial (Fin 2) ℤ} {m : Fin 2 →₀ ℕ} (hm : m ∈ Ψ.support)
    (hNonzero : m ≠ Finsupp.single 1 Ψ.totalDegree) :
    m 0 + m 1 ≤ Ψ.totalDegree ∧ m 1 < Ψ.totalDegree := by
  have h := le_totalDegree hm
  rw [Finsupp.sum_fintype _ _ (by simp), Fin.sum_univ_two] at h
  refine ⟨h, lt_of_le_of_ne (by omega) fun h1 ↦ hNonzero ?_⟩
  ext i
  fin_cases i <;> simp <;> omega

theorem leading_y_coeff_mul_pow_eq_neg_sum {K : Type} [Field K] (Ψ : MvPolynomial (Fin 2) ℤ) (x y : K)
    (h0 : aeval ![x, y] Ψ = 0) (ha : Ψ.coeff (Finsupp.single 1 Ψ.totalDegree) ≠ 0) :
    (Ψ.coeff (Finsupp.single 1 Ψ.totalDegree) : K) * y ^ Ψ.totalDegree =
      -∑ m ∈ Ψ.support.erase (Finsupp.single 1 Ψ.totalDegree),
        (Ψ.coeff m : K) * (x ^ m 0 * y ^ m 1) := by
  have hs := aeval_pair_eq_sum_support2 Ψ x y
  rw [h0, ← Finset.add_sum_erase _ _ (MvPolynomial.mem_support_iff.mpr ha)] at hs
  simp only [Finsupp.single_eq_same, Finsupp.single_apply, one_ne_zero, ite_false, pow_zero,
    one_mul] at hs
  linear_combination -hs

theorem nonarchimedean_scaled_y_le {K : Type} [Field K] (v : AbsoluteValue K ℝ) (hWitness : IsNonarchimedean v)
    (Ψ : MvPolynomial (Fin 2) ℤ) (x y : K) (h0 : aeval ![x, y] Ψ = 0) (hD : 1 ≤ Ψ.totalDegree)
    (ha : Ψ.coeff (Finsupp.single 1 Ψ.totalDegree) ≠ 0) :
    v ((Ψ.coeff (Finsupp.single 1 Ψ.totalDegree) : K) * y) ≤ max (v x) 1 := by
  have hM : 1 ≤ max (v x) 1 := le_max_right _ _
  rw [map_mul]
  rcases le_or_gt (v y) (max (v x) 1) with hy | hy
  · calc _ ≤ 1 * max (v x) 1 := mul_le_mul (nonarchimedean_int_cast_le_one v hWitness _) hy (v.nonneg _) zero_le_one
      _ = _ := one_mul _
  refine mul_le_of_mul_pow_le_mul_pow_pred hD (by linarith) ?_
  rw [← map_pow, ← map_mul, leading_y_coeff_mul_pow_eq_neg_sum Ψ x y h0 ha, AbsoluteValue.map_neg]
  refine hWitness.apply_sum_le.trans (Real.iSup_le (fun m ↦ ?_) (by positivity))
  obtain ⟨hm1, hHalfBound⟩ := mono (Finset.mem_of_mem_erase m.2) (Finset.ne_of_mem_erase m.2)
  rw [map_mul, map_mul, map_pow, map_pow]
  calc _ ≤ 1 * (max (v x) 1 * v y ^ (Ψ.totalDegree - 1)) :=
        mul_le_mul (nonarchimedean_int_cast_le_one v hWitness _)
          (pow_mul_pow_le_mul_pow_pred hM (v.nonneg _) (le_max_left _ _) hy.le hm1 hHalfBound) (by positivity) zero_le_one
    _ = _ := one_mul _

theorem scaled_y_abs_le {K : Type} [Field K] (v : AbsoluteValue K ℝ) (n : ℕ)
    (Ψ : MvPolynomial (Fin 2) ℤ) (hΨ : Bounded2 n Ψ) (x y : K) (h0 : aeval ![x, y] Ψ = 0)
    (hD : 1 ≤ Ψ.totalDegree) (ha : Ψ.coeff (Finsupp.single 1 Ψ.totalDegree) ≠ 0) :
    v ((Ψ.coeff (Finsupp.single 1 Ψ.totalDegree) : K) * y) ≤ 2 ^ n * max (v x) 1 := by
  have hM : 1 ≤ max (v x) 1 := le_max_right _ _
  have hS : (∑ m ∈ Ψ.support, ((Ψ.coeff m).natAbs : ℝ)) ≤ 2 ^ n := by exact_mod_cast hΨ.2
  have hmem := MvPolynomial.mem_support_iff.mpr ha
  rw [map_mul]
  rcases le_or_gt (v y) (max (v x) 1) with hy | hy
  · have h1 : v (Ψ.coeff (Finsupp.single 1 Ψ.totalDegree) : K) ≤ 2 ^ n :=
      (abs_int_cast_le_natAbs v _).trans <| (Finset.single_le_sum (fun m _ ↦ by positivity) hmem).trans hS
    exact mul_le_mul h1 hy (v.nonneg _) (by positivity)
  refine mul_le_of_mul_pow_le_mul_pow_pred hD (by linarith) ?_
  rw [← map_pow, ← map_mul, leading_y_coeff_mul_pow_eq_neg_sum Ψ x y h0 ha, AbsoluteValue.map_neg]
  refine (v.sum_le _ _).trans ?_
  have hT : ∀ m ∈ Ψ.support.erase (Finsupp.single 1 Ψ.totalDegree),
      v ((Ψ.coeff m : K) * (x ^ m 0 * y ^ m 1)) ≤
        ((Ψ.coeff m).natAbs : ℝ) * (max (v x) 1 * v y ^ (Ψ.totalDegree - 1)) := by
    intro m hm
    obtain ⟨hm1, hHalfBound⟩ := mono (Finset.mem_of_mem_erase hm) (Finset.ne_of_mem_erase hm)
    rw [map_mul, map_mul, map_pow, map_pow]
    exact mul_le_mul (abs_int_cast_le_natAbs v _)
      (pow_mul_pow_le_mul_pow_pred hM (v.nonneg _) (le_max_left _ _) hy.le hm1 hHalfBound) (by positivity) (by positivity)
  refine (Finset.sum_le_sum hT).trans ?_
  rw [← Finset.sum_mul, mul_assoc (2 ^ n : ℝ)]
  have hsub := (Finset.sum_le_sum_of_subset_of_nonneg (f := fun m ↦ ((Ψ.coeff m).natAbs : ℝ))
    (Finset.erase_subset (Finsupp.single 1 Ψ.totalDegree) Ψ.support)
    (fun _ _ _ ↦ by positivity)).trans hS
  exact mul_le_mul_of_nonneg_right hsub (by positivity)

end frame_and_root_height_bounds

namespace frame_and_root_height_bounds

theorem top_coeff_totalDegree (Ψ : MvPolynomial (Fin 2) ℤ) :
    (top Ψ).coeff Ψ.totalDegree = (Ψ.coeff (Finsupp.single 1 Ψ.totalDegree) : ℚ) := by
  unfold top
  rw [aeval_def, eval₂_eq', Polynomial.finsetSum_coeff,
    Finset.sum_eq_single (Finsupp.single 1 Ψ.totalDegree)]
  · simp [coeff_homogeneousComponent, Fin.prod_univ_two]
  · intro m hm hNonzero
    simp only [Fin.prod_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one, one_pow, one_mul]
    rw [MvPolynomial.mem_support_iff, coeff_homogeneousComponent] at hm
    split_ifs at hm with hdeg
    · rw [Finsupp.degree_eq_sum, Fin.sum_univ_two] at hdeg
      have h1 : m 1 ≠ Ψ.totalDegree := by
        intro h1
        apply hNonzero
        ext i
        fin_cases i <;> simp <;> omega
      simp [Polynomial.coeff_X_pow, Ne.symm h1]
    · exact absurd rfl hm
  · intro h
    rw [MvPolynomial.notMem_support_iff] at h
    simp [h]

theorem degree_pos2 (Ψ : MvPolynomial (Fin 2) ℤ) (h : Irreducible (map (Int.castRingHom ℚ) Ψ)) :
    1 ≤ Ψ.totalDegree := by
  by_contra h0
  have hAtZero : Ψ.totalDegree = 0 := by omega
  rw [totalDegree_eq_zero_iff_eq_C] at hAtZero
  rw [hAtZero, map_C] at h
  rcases eq_or_ne ((Int.castRingHom ℚ) (Ψ.coeff 0)) 0 with h1 | h1
  · rw [h1, C_0] at h
    exact not_irreducible_zero h
  · exact h.not_isUnit ((isUnit_iff_ne_zero.mpr h1).map C)

theorem coeff_single_totalDegree_ne_zero (Ψ : MvPolynomial (Fin 2) ℤ) (h1 : (top Ψ).natDegree = Ψ.totalDegree)
    (h2 : (top Ψ).Separable) : Ψ.coeff (Finsupp.single 1 Ψ.totalDegree) ≠ 0 := by
  intro h
  have hl : (top Ψ).leadingCoeff ≠ 0 := Polynomial.leadingCoeff_ne_zero.mpr h2.ne_zero
  rw [Polynomial.leadingCoeff, h1, top_coeff_totalDegree, h, Int.cast_zero] at hl
  exact hl rfl

end frame_and_root_height_bounds

namespace frame_and_root_height_bounds

theorem leadingCoeff_mul_pow_eq_neg_sum {K : Type} [Field K] (f : Polynomial ℤ) (x : K) (h0 : Polynomial.aeval x f = 0) :
    (f.leadingCoeff : K) * x ^ f.natDegree =
      -∑ i ∈ Finset.range f.natDegree, (f.coeff i : K) * x ^ i := by
  rw [Polynomial.aeval_eq_sum_range, Finset.sum_range_succ] at h0
  simp only [zsmul_eq_mul] at h0
  rw [Polynomial.leadingCoeff]
  linear_combination h0

theorem natDegree_pos_of_root {K : Type} [Field K] [CharZero K] (f : Polynomial ℤ) (hf : f ≠ 0) (x : K)
    (h0 : Polynomial.aeval x f = 0) : 1 ≤ f.natDegree := by
  by_contra h
  have h1 : f.natDegree = 0 := by omega
  have hc : f.coeff 0 ≠ 0 := by
    have := Polynomial.leadingCoeff_ne_zero.mpr hf
    rwa [Polynomial.leadingCoeff, h1] at this
  rw [Polynomial.eq_C_of_natDegree_eq_zero h1, Polynomial.aeval_C] at h0
  simp only [eq_intCast, Int.cast_eq_zero] at h0
  exact hc h0

theorem nonarchimedean_scaled_root_le_one {K : Type} [Field K] (v : AbsoluteValue K ℝ) (hWitness : IsNonarchimedean v)
    (f : Polynomial ℤ) (x : K) (h0 : Polynomial.aeval x f = 0) (hm : 1 ≤ f.natDegree) :
    v ((f.leadingCoeff : K) * x) ≤ 1 := by
  rw [map_mul]
  rcases le_or_gt (v x) 1 with hx | hx
  · calc _ ≤ 1 * 1 := mul_le_mul (nonarchimedean_int_cast_le_one v hWitness _) hx (v.nonneg _) zero_le_one
      _ = 1 := one_mul _
  refine mul_le_of_mul_pow_le_mul_pow_pred (B := 1) hm (by linarith) ?_
  rw [← map_pow, ← map_mul, leadingCoeff_mul_pow_eq_neg_sum f x h0, AbsoluteValue.map_neg, one_mul]
  refine hWitness.apply_sum_le.trans (Real.iSup_le (fun i ↦ ?_) (by positivity))
  have hi := Finset.mem_range.mp i.2
  rw [map_mul, map_pow]
  calc _ ≤ 1 * v x ^ (f.natDegree - 1) :=
        mul_le_mul (nonarchimedean_int_cast_le_one v hWitness _) (pow_le_pow_right₀ hx.le (by omega)) (by positivity)
          zero_le_one
    _ = _ := one_mul _

theorem scaled_root_abs_le_coeff_sum {K : Type} [Field K] (v : AbsoluteValue K ℝ) (f : Polynomial ℤ) (x : K)
    (h0 : Polynomial.aeval x f = 0) (hm : 1 ≤ f.natDegree) :
    v ((f.leadingCoeff : K) * x) ≤
      ∑ i ∈ Finset.range (f.natDegree + 1), ((f.coeff i).natAbs : ℝ) := by
  have hlead : ((f.leadingCoeff).natAbs : ℝ) ≤
      ∑ i ∈ Finset.range (f.natDegree + 1), ((f.coeff i).natAbs : ℝ) :=
    Finset.single_le_sum (f := fun i ↦ ((f.coeff i).natAbs : ℝ)) (fun _ _ ↦ by positivity)
      (Finset.self_mem_range_succ _)
  rw [map_mul]
  rcases le_or_gt (v x) 1 with hx | hx
  · calc _ ≤ (∑ i ∈ Finset.range (f.natDegree + 1), ((f.coeff i).natAbs : ℝ)) * 1 :=
          mul_le_mul ((abs_int_cast_le_natAbs v _).trans hlead) hx (v.nonneg _) (by positivity)
      _ = _ := mul_one _
  refine mul_le_of_mul_pow_le_mul_pow_pred hm (by linarith) ?_
  rw [← map_pow, ← map_mul, leadingCoeff_mul_pow_eq_neg_sum f x h0, AbsoluteValue.map_neg]
  refine (v.sum_le _ _).trans ?_
  have hT : ∀ i ∈ Finset.range f.natDegree, v ((f.coeff i : K) * x ^ i) ≤
      ((f.coeff i).natAbs : ℝ) * v x ^ (f.natDegree - 1) := by
    intro i hi
    have hi' := Finset.mem_range.mp hi
    rw [map_mul, map_pow]
    exact mul_le_mul (abs_int_cast_le_natAbs v _) (pow_le_pow_right₀ hx.le (by omega)) (by positivity)
      (by positivity)
  refine (Finset.sum_le_sum hT).trans ?_
  rw [← Finset.sum_mul]
  refine mul_le_mul_of_nonneg_right ?_ (by positivity)
  exact Finset.sum_le_sum_of_subset_of_nonneg (f := fun i ↦ ((f.coeff i).natAbs : ℝ))
    (fun i hi ↦ Finset.mem_range.mpr (by have := Finset.mem_range.mp hi; omega))
    (fun _ _ _ ↦ by positivity)

theorem log_three_mul_four_pow_le (n : ℕ) : Real.log (3 * 4 ^ n) ≤ 3 * n + 2 := by
  have h1 : (3 : ℝ) * 4 ^ n ≤ 2 ^ (3 * n + 2) := by
    have e : (2 : ℝ) ^ (3 * n + 2) = 4 * 8 ^ n := by rw [pow_add, pow_mul]; ring
    rw [e]
    have : (4 : ℝ) ^ n ≤ 8 ^ n := pow_le_pow_left₀ (by norm_num) (by norm_num) n
    nlinarith [pow_pos (by norm_num : (0 : ℝ) < 4) n]
  calc Real.log (3 * 4 ^ n) ≤ Real.log (2 ^ (3 * n + 2)) := Real.log_le_log (by positivity) h1
    _ = ((3 * n + 2 : ℕ) : ℝ) * Real.log 2 := by rw [Real.log_pow]
    _ ≤ ((3 * n + 2 : ℕ) : ℝ) * 1 := by gcongr; linarith [Real.log_two_lt_d9]
    _ = 3 * n + 2 := by push_cast; ring

theorem degree_mul_coeffBound_le_two_pow (n : ℕ) (hn : 1 ≤ n) : (6 * n ^ 2 + 1) * coeffHeightBound2 n ≤ 2 ^ auxDegreeBound3 n := by
  have h1 : 6 * n ^ 2 + 1 ≤ 2 ^ (6 * n ^ 2) := Nat.lt_two_pow_self
  have h2 : 6 * n ^ 2 + (5 * n + 5) ^ 2 ≤ auxDegreeBound3 n := by
    have a1 : n ≤ n ^ 3 := by
      calc n = n ^ 1 := (pow_one n).symm
        _ ≤ n ^ 3 := Nat.pow_le_pow_right hn (by norm_num)
    have a2 : n ^ 2 ≤ n ^ 3 := Nat.pow_le_pow_right hn (by norm_num)
    have a3 : 1 ≤ n ^ 3 := Nat.one_le_pow _ _ hn
    have hMulLeftLe : (9 * n) ^ 3 ≤ (9 * n) ^ 7 := Nat.pow_le_pow_right (by omega) (by norm_num)
    have hMulRightLe : (9 * n) ^ 3 = 729 * n ^ 3 := by ring
    have hGrowth10 : (5 * n + 5) ^ 2 = 25 * n ^ 2 + 50 * n + 25 := by ring
    unfold auxDegreeBound3
    omega
  unfold coeffHeightBound2
  calc (6 * n ^ 2 + 1) * 2 ^ (5 * n + 5) ^ 2 ≤ 2 ^ (6 * n ^ 2) * 2 ^ (5 * n + 5) ^ 2 :=
        Nat.mul_le_mul_right _ h1
    _ = 2 ^ (6 * n ^ 2 + (5 * n + 5) ^ 2) := (pow_add _ _ _).symm
    _ ≤ 2 ^ auxDegreeBound3 n := Nat.pow_le_pow_right (by norm_num) h2

end frame_and_root_height_bounds

namespace frame_and_root_height_bounds

theorem frame_logHeight_le {F : Type} [Field F] [NumberField F] (n : ℕ) (Ψ : MvPolynomial (Fin 2) ℤ)
    (c : Fin 4 → Fin 3 → ℤ) (s : Fin 4 → F) (b x y : F) (h : Frame n Ψ c s b x y) :
    logHeight s ≤ logHeight₁ x + finrank ℚ F * (3 * n + 2 : ℝ) := by
  obtain ⟨hsize, hirr, hinf, -, -, hPoint4⟩ := h
  obtain ⟨hProp, hs, h0⟩ := hPoint4
  have hD := degree_pos2 Ψ hirr
  have ha := coeff_single_totalDegree_ne_zero Ψ hinf.1 hinf.2.1
  set a : ℤ := Ψ.coeff (Finsupp.single 1 Ψ.totalDegree) with haDef
  have ha0 : (a : F) ≠ 0 := Int.cast_ne_zero.mpr ha
  have hb : b ≠ 0 := by
    have := hProp.2.1 0
    rw [hs 0] at this
    exact left_ne_zero_of_mul this
  set w : Fin 4 → F := fun i ↦ ratio_scalar_descends c (a : F) (a * x) (a * y) i with hw
  have hSwap : s = (b / a) • w := by
    funext i
    simp only [hs i, hw, ratio_scalar_descends, Pi.smul_apply, smul_eq_mul]
    field_simp
  have hx1 : (![x, 1] : Fin 2 → F) ≠ 0 := by
    intro h1
    have := congrFun h1 1
    simp at this
  have hCoeffBound : ∀ i j, ((c i j).natAbs : ℝ) ≤ 2 ^ n := fun i j ↦ by exact_mod_cast hsize.2 i j
  have haS : (a.natAbs : ℝ) ≤ 2 ^ n := by
    have hS : (∑ m ∈ Ψ.support, ((Ψ.coeff m).natAbs : ℝ)) ≤ 2 ^ n := by
      exact_mod_cast hsize.1.2
    exact (Finset.single_le_sum (f := fun m ↦ ((Ψ.coeff m).natAbs : ℝ)) (fun m _ ↦ by positivity)
      (MvPolynomial.mem_support_iff.mpr ha)).trans hS
  have hC : (1 : ℝ) ≤ 3 * 4 ^ n := by
    have := one_le_pow₀ (M₀ := ℝ) (a := 4) (by norm_num) (n := n)
    linarith
  have key := logHeight_le_of_place_bounds2 ![x, 1] w hx1 (3 * 4 ^ n) hC ?hSup4 ?hna
  case hSup4 =>
    intro v _ j
    rw [iSup_abs_pair_one]
    have hM : 1 ≤ max (v x) 1 := le_max_right _ _
    have e1 : v (a : F) ≤ 2 ^ n * max (v x) 1 :=
      ((abs_int_cast_le_natAbs v a).trans haS).trans (le_mul_of_one_le_right (by positivity) hM)
    have e2 : v ((a : F) * x) ≤ 2 ^ n * max (v x) 1 := by
      rw [map_mul]
      exact mul_le_mul ((abs_int_cast_le_natAbs v a).trans haS) (le_max_left _ _) (v.nonneg _) (by positivity)
    have e3 : v ((a : F) * y) ≤ 2 ^ n * max (v x) 1 := scaled_y_abs_le v n Ψ hsize.1 x y h0 hD ha
    have t : ∀ k (z : F), v z ≤ 2 ^ n * max (v x) 1 →
        v ((c j k : F) * z) ≤ 2 ^ n * (2 ^ n * max (v x) 1) := fun k z hz ↦ by
      rw [map_mul]
      exact mul_le_mul ((abs_int_cast_le_natAbs v _).trans (hCoeffBound j k)) hz (v.nonneg _) (by positivity)
    have h4 : (4 : ℝ) ^ n = 2 ^ n * 2 ^ n := by rw [← mul_pow]; norm_num
    show v (ratio_scalar_descends c (a : F) (a * x) (a * y) j) ≤ _
    unfold ratio_scalar_descends
    refine ((v.add_le _ _).trans (add_le_add (v.add_le _ _) le_rfl)).trans ?_
    rw [show (3 : ℝ) * 4 ^ n * max (v x) 1 = 2 ^ n * (2 ^ n * max (v x) 1) +
      2 ^ n * (2 ^ n * max (v x) 1) + 2 ^ n * (2 ^ n * max (v x) 1) by rw [h4]; ring]
    exact add_le_add (add_le_add (t 0 _ e1) (t 1 _ e2)) (t 2 _ e3)
  case hna =>
    intro v hWitness j
    have hv' : IsNonarchimedean v := AdmissibleAbsValues.isNonarchimedean v hWitness
    rw [iSup_abs_pair_one]
    have hM : 1 ≤ max (v x) 1 := le_max_right _ _
    have e1 : v ((c j 0 : F) * a) ≤ max (v x) 1 := by
      rw [map_mul]
      calc _ ≤ 1 * 1 := mul_le_mul (nonarchimedean_int_cast_le_one v hv' _) (nonarchimedean_int_cast_le_one v hv' _) (v.nonneg _) zero_le_one
        _ ≤ _ := by rw [one_mul]; exact hM
    have e2 : v ((c j 1 : F) * (a * x)) ≤ max (v x) 1 := by
      rw [map_mul, map_mul]
      calc _ ≤ 1 * (1 * max (v x) 1) :=
            mul_le_mul (nonarchimedean_int_cast_le_one v hv' _) (mul_le_mul (nonarchimedean_int_cast_le_one v hv' _) (le_max_left _ _)
              (v.nonneg _) zero_le_one) (by positivity) zero_le_one
        _ = _ := by ring
    have e3 : v ((c j 2 : F) * (a * y)) ≤ max (v x) 1 := by
      rw [map_mul]
      calc _ ≤ 1 * max (v x) 1 :=
            mul_le_mul (nonarchimedean_int_cast_le_one v hv' _) (nonarchimedean_scaled_y_le v hv' Ψ x y h0 hD ha) (v.nonneg _) zero_le_one
        _ = _ := one_mul _
    show v (ratio_scalar_descends c (a : F) (a * x) (a * y) j) ≤ _
    unfold ratio_scalar_descends
    exact (hv' _ _).trans (max_le ((hv' _ _).trans (max_le e1 e2)) e3)
  rw [hSwap, logHeight_smul_eq_logHeight _ (div_ne_zero hb ha0), logHeight₁_eq_logHeight]
  rw [totalWeight_eq_finrank] at key
  have hd : (0 : ℝ) ≤ finrank ℚ F := by positivity
  linarith [mul_le_mul_of_nonneg_left (log_three_mul_four_pow_le n) hd]

theorem height_le_of_small_polynomial_root {F : Type} [Field F] [NumberField F] (n : ℕ) (hn : 1 ≤ n) (f : Polynomial ℤ)
    (hf : IsBoundedSeparablePolynomial n f) (x : F) (h0 : Polynomial.aeval x f = 0) : ht x ≤ auxDegreeBound3 n := by
  obtain ⟨hsep, hdeg, hCoeffBound⟩ := hf
  have hfNeZero : f ≠ 0 := by
    intro h
    rw [h, Polynomial.map_zero] at hsep
    exact Polynomial.not_separable_zero hsep
  have hm := natDegree_pos_of_root f hfNeZero x h0
  have hlead : ((f.leadingCoeff).natAbs : ℝ) ≤
      ∑ i ∈ Finset.range (f.natDegree + 1), ((f.coeff i).natAbs : ℝ) :=
    Finset.single_le_sum (f := fun i ↦ ((f.coeff i).natAbs : ℝ)) (fun _ _ ↦ by positivity)
      (Finset.self_mem_range_succ _)
  have hS1 : (1 : ℝ) ≤ ∑ i ∈ Finset.range (f.natDegree + 1), ((f.coeff i).natAbs : ℝ) :=
    le_trans (Nat.one_le_cast.mpr (Int.natAbs_pos.mpr (Polynomial.leadingCoeff_ne_zero.mpr hfNeZero)))
      hlead
  have hla : (f.leadingCoeff : F) ≠ 0 :=
    Int.cast_ne_zero.mpr (Polynomial.leadingCoeff_ne_zero.mpr hfNeZero)
  have hBase4 : (![1] : Fin 1 → F) ≠ 0 := by
    intro h1
    have := congrFun h1 0
    simp at this
  have key := logHeight_le_of_place_bounds2 (![1] : Fin 1 → F) ((f.leadingCoeff : F) • ![x, 1]) hBase4 _ hS1 ?hSup4 ?hna
  case hSup4 =>
    intro v _ j
    have hsup : ⨆ i, v ((![1] : Fin 1 → F) i) = 1 := by simp
    rw [hsup, mul_one]
    fin_cases j
    · simpa using scaled_root_abs_le_coeff_sum v f x h0 hm
    · simpa using (abs_int_cast_le_natAbs v _).trans hlead
  case hna =>
    intro v hWitness j
    have hv' : IsNonarchimedean v := AdmissibleAbsValues.isNonarchimedean v hWitness
    have hsup : ⨆ i, v ((![1] : Fin 1 → F) i) = 1 := by simp
    rw [hsup]
    fin_cases j
    · simpa using nonarchimedean_scaled_root_le_one v hv' f x h0 hm
    · simpa using nonarchimedean_int_cast_le_one v hv' _
  rw [logHeight_smul_eq_logHeight _ hla, logHeight_eq_zero_of_subsingleton (![1] : Fin 1 → F),
    add_zero,
    totalWeight_eq_finrank] at key
  have hd : (0 : ℝ) < finrank ℚ F := by exact_mod_cast Module.finrank_pos
  have hsum : ∑ i ∈ Finset.range (f.natDegree + 1), ((f.coeff i).natAbs : ℝ) ≤
      (6 * n ^ 2 + 1 : ℕ) * (coeffHeightBound2 n : ℝ) := by
    have hc : ∀ i ∈ Finset.range (f.natDegree + 1), ((f.coeff i).natAbs : ℝ) ≤ coeffHeightBound2 n := by
      intro i _
      have : ((f.coeff i).natAbs : ℤ) ≤ coeffHeightBound2 n := by rw [Int.natCast_natAbs]; exact hCoeffBound i
      exact_mod_cast this
    refine (Finset.sum_le_sum hc).trans ?_
    rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
    gcongr
  have hPowBound8 : ((6 * n ^ 2 + 1 : ℕ) : ℝ) * (coeffHeightBound2 n : ℝ) ≤ 2 ^ auxDegreeBound3 n := by
    exact_mod_cast degree_mul_coeffBound_le_two_pow n hn
  have hlog : Real.log (∑ i ∈ Finset.range (f.natDegree + 1), ((f.coeff i).natAbs : ℝ)) ≤
      auxDegreeBound3 n := by
    calc _ ≤ Real.log (2 ^ auxDegreeBound3 n) := Real.log_le_log (by linarith) (hsum.trans hPowBound8)
      _ = auxDegreeBound3 n * Real.log 2 := by rw [Real.log_pow]
      _ ≤ auxDegreeBound3 n * 1 := by gcongr; linarith [Real.log_two_lt_d9]
      _ = auxDegreeBound3 n := mul_one _
  unfold ht
  rw [logHeight₁_eq_logHeight, div_le_iff₀ hd]
  linarith [mul_le_mul_of_nonneg_left hlog hd.le]

end frame_and_root_height_bounds

theorem frame_and_root_height_bounds : FrameHeightBounds := by
  intro F _ _ n Ψ c s b x y h
  refine ⟨frame_and_root_height_bounds.frame_logHeight_le n Ψ c s b x y h, fun f hf h0 ↦ ?_⟩
  have hn : 1 ≤ n := (frame_and_root_height_bounds.degree_pos2 Ψ h.exists_torsion_mul_eval_ne_zero).trans h.size.1.1
  exact frame_and_root_height_bounds.height_le_of_small_polynomial_root n hn f hf x h0

end ArithmeticCore.DiophantineExamples.Field
