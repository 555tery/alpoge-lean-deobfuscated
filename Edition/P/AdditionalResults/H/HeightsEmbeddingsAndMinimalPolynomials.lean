/- Reading edition
Relates multiplicative heights to bounds on complex conjugates and denominators, controls
minimal polynomial coefficients and discriminants, and converts small integer polynomial
roots into height bounds and vice versa.
-/

import P.AdditionalResults.C.ComputableFunctionClosureRules

namespace Computable2

open Height NumberField

variable {K k : Type} [Field K] [NumberField K] [Field k] [NumberField k]

theorem norm_embedding_le_mul_height4 (φ : K →+* ℂ) (z : K) : ‖φ z‖ ≤ mulHeight₁ z := by
  classical
  rw [NumberField.mulHeight₁_eq]
  have h1 : (1 : ℝ) ≤ ∏ᶠ v : FinitePlace K, max (v z) 1 := one_le_finprod fun v => le_max_right _ _
  have h2 : ‖φ z‖ ≤ ∏ v : InfinitePlace K, max (v z) 1 ^ v.mult := by
    calc ‖φ z‖ = InfinitePlace.mk φ z := (InfinitePlace.apply φ z).symm
      _ ≤ max (InfinitePlace.mk φ z) 1 := le_max_left _ _
      _ ≤ max (InfinitePlace.mk φ z) 1 ^ (InfinitePlace.mk φ).mult :=
          le_self_pow₀ (le_max_right _ _) (InfinitePlace.mult_ne_zero)
      _ ≤ _ := by
        rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ (InfinitePlace.mk φ))]
        refine le_mul_of_one_le_right (by positivity) ?_
        exact Finset.prod_induction _ (fun a => (1 : ℝ) ≤ a)
          (fun a b ha hb => one_le_mul_of_one_le_of_one_le ha hb) le_rfl
          fun v _ => one_le_pow₀ (le_max_right _ _)
  exact h2.trans (le_mul_of_one_le_right (by positivity) h1)

theorem mulHeight_le_pow_of_integral_bound {z : K} (hz : IsIntegral ℤ z) {C : ℝ} (hC : 1 ≤ C)
    (h : ∀ φ : K →+* ℂ, ‖φ z‖ ≤ C) : mulHeight₁ z ≤ C ^ Module.finrank ℚ K := by
  rw [NumberField.mulHeight₁_eq]
  have h1 : ∏ᶠ v : FinitePlace K, max (v z) 1 = 1 := by
    refine finprod_eq_one_of_forall_eq_one fun v => max_eq_right ?_
    rw [← FinitePlace.norm_embedding_eq]
    exact FinitePlace.norm_le_one K v.maximalIdeal (⟨z, hz⟩ : 𝓞 K)
  rw [h1, mul_one, ← InfinitePlace.sum_mult_eq, ← Finset.prod_pow_eq_pow_sum]
  refine Finset.prod_le_prod₀ (fun v _ => by positivity) fun v _ => ?_
  refine pow_le_pow_left₀ (by positivity) (max_le ?_ hC) _
  rw [← InfinitePlace.norm_embedding_eq]
  exact h _

theorem mulHeight_le_of_denom_bound {z : K} {d : ℕ} (hd : d ≠ 0) {C : ℝ} (hC : 1 ≤ C) (hdLeC : (d : ℝ) ≤ C)
    (hz : IsIntegral ℤ (d * z)) (h : ∀ φ : K →+* ℂ, ‖φ z‖ ≤ C) :
    mulHeight₁ z ≤ C ^ (3 * Module.finrank ℚ K) := by
  have h1 : mulHeight₁ (d : K) ≤ C ^ Module.finrank ℚ K :=
    mulHeight_le_pow_of_integral_bound (isIntegral_natCast d) hC fun φ => by simpa using hdLeC
  have h2 : mulHeight₁ (d * z : K) ≤ (C * C) ^ Module.finrank ℚ K :=
    mulHeight_le_pow_of_integral_bound hz (one_le_mul_of_one_le_of_one_le hC hC) fun φ => by
      rw [map_mul, norm_mul]
      exact mul_le_mul (by simpa using hdLeC) (h φ) (norm_nonneg _) (by linarith)
  have hd' : (d : K) ≠ 0 := by exact_mod_cast hd
  calc mulHeight₁ z = mulHeight₁ ((d : K)⁻¹ * (d * z)) := by rw [inv_mul_cancel_left₀ hd']
    _ ≤ mulHeight₁ (d : K)⁻¹ * mulHeight₁ (d * z : K) := mulHeight₁_mul_le _ _
    _ ≤ C ^ Module.finrank ℚ K * (C * C) ^ Module.finrank ℚ K := by
        rw [mulHeight₁_inv]
        exact mul_le_mul h1 h2 (mulHeight₁_nonneg _) (by positivity)
    _ = _ := by rw [← mul_pow, pow_mul]; congr 1; ring

theorem mulHeight_map_le (f : K →+* k) (z : K) :
    mulHeight₁ (f z) ≤ mulHeight₁ z ^ (3 * Module.finrank ℚ k) := by
  obtain ⟨d, hd, hle, hint⟩ := exists_nat_le_mulHeight₁ z
  refine mulHeight_le_of_denom_bound hd (one_le_mulHeight₁ z) hle ?_ fun φ => norm_embedding_le_mul_height4 (φ.comp f) z
  simpa using map_isIntegral_int f hint

theorem mulHeight_le_map (f : K →+* k) (z : K) :
    mulHeight₁ z ≤ mulHeight₁ (f z) ^ (3 * Module.finrank ℚ K) := by
  obtain ⟨d, hd, hle, hint⟩ := exists_nat_le_mulHeight₁ (f z)
  refine mulHeight_le_of_denom_bound hd (one_le_mulHeight₁ _) hle ?_ fun φ => ?_
  · refine (isIntegral_algHom_iff f.toIntAlgHom f.injective).1 ?_
    simpa using hint
  · let _ : Algebra K k := f.toAlgebra
    have : Algebra.IsAlgebraic K k := Algebra.IsAlgebraic.tower_top (K := ℚ) K
    have := ComplexEmbedding.lift_algebraMap_apply k φ z
    rw [← this]
    exact norm_embedding_le_mul_height4 _ _

theorem mulHeight_le_pow_mul {ι ι' : Type*} [Finite ι] [Finite ι'] {x : ι → k} {y : ι' → k}
    (hx : x ≠ 0) (hy : y ≠ 0) {C : ℝ} (hC : 0 ≤ C)
    (ha : ∀ (v : AbsoluteValue k ℝ) i, v (x i) ≤ C * ⨆ j, v (y j))
    (hn : ∀ v : AbsoluteValue k ℝ, IsNonarchimedean v → ∀ i, v (x i) ≤ ⨆ j, v (y j)) :
    mulHeight x ≤ C ^ totalWeight k * mulHeight y := by
  have : Nonempty ι := .intro (Function.ne_iff.mp hx).choose
  rw [Height.mulHeight_eq hx, Height.mulHeight_eq hy, ← mul_assoc]
  gcongr
  · exact finprod_nonneg fun v => Real.iSup_nonneg_of_nonnegHomClass v.val _
  · exact mul_nonneg (by positivity)
      (Multiset.prod_map_nonneg fun v _ => Real.iSup_nonneg_of_nonnegHomClass v _)
  · rw [← Multiset.prod_replicate, totalWeight, ← Multiset.map_const', ← Multiset.prod_map_mul]
    exact Multiset.prod_map_le_prod_map₀ _ _
      (fun v _ => Real.iSup_nonneg_of_nonnegHomClass v _) fun v _ => ciSup_le (ha v)
  · exact finprod_le_finprod₀ (by fun_prop)
      (fun v => Real.iSup_nonneg_of_nonnegHomClass v.val _)
      (by fun_prop)
      fun v => ciSup_le (hn v.val (AdmissibleAbsValues.isNonarchimedean _ v.prop))

end Computable2

namespace Computable2.IntegralityLemmas

open Height NumberField Polynomial Module
open scoped IntermediateField

variable {K : Type} [Field K] [NumberField K] {n B : ℕ}

theorem minpoly_natDegree_le3 {a : K} (ha : IsIntegral ℤ a) (hn : finrank ℚ K ≤ n) :
    (minpoly ℤ a).natDegree ≤ n := by
  have := minpoly.natDegree_le (A := ℚ) a
  rw [minpoly.isIntegrallyClosed_eq_field_fractions' ℚ ha, (minpoly.monic ha).natDegree_map] at this
  exact this.trans hn

theorem minpoly_coeff_natAbs_le2 {a : K} (ha : IsIntegral ℤ a) (hn : finrank ℚ K ≤ n) (hB : 1 ≤ B)
    (h : ∀ φ : K →+* ℂ, ‖φ a‖ ≤ B) (i : ℕ) : ((minpoly ℤ a).coeff i).natAbs ≤ (B * 2) ^ n := by
  have h1 := Embeddings.coeff_bdd_of_norm_le h i
  rw [minpoly.isIntegrallyClosed_eq_field_fractions' ℚ ha, coeff_map, eq_intCast,
    Int.norm_cast_rat, Int.norm_eq_abs, ← Int.cast_abs, Int.abs_eq_natAbs, Int.cast_natCast,
    max_eq_left (by exact_mod_cast hB)] at h1
  have h2 : ((minpoly ℤ a).coeff i).natAbs ≤
      B ^ finrank ℚ K * (finrank ℚ K).choose (finrank ℚ K / 2) := by exact_mod_cast h1
  rw [mul_pow]
  exact h2.trans (Nat.mul_le_mul (Nat.pow_le_pow_right hB hn)
    ((Nat.choose_le_two_pow _ _).trans (Nat.pow_le_pow_right two_pos hn)))

theorem exists_bounded_minpoly {z : K} {d : ℕ} (hd : d ≠ 0) (hdLeB : d ≤ B) (ha : IsIntegral ℤ (d * z))
    (hn : finrank ℚ K ≤ n) (h : ∀ φ : K →+* ℂ, ‖φ (d * z)‖ ≤ B) :
    ∃ g : ℤ[X], g ≠ 0 ∧ g.natDegree ≤ n ∧ (∀ i, (g.coeff i).natAbs ≤ (B * 2 * B) ^ n) ∧
      aeval z g = 0 := by
  have hB : 1 ≤ B := (Nat.pos_of_ne_zero hd).trans_le hdLeB
  have h1 := minpoly_natDegree_le3 ha hn
  refine ⟨(minpoly ℤ (d * z)).comp (C (d : ℤ) * X), ?_, ?_, fun i => ?_, ?_⟩
  · rw [Ne, comp_C_mul_X_eq_zero_iff (mem_nonZeroDivisors_of_ne_zero (by exact_mod_cast hd))]
    exact minpoly.ne_zero ha
  · rw [natDegree_le_iff_coeff_eq_zero]
    intro i hi
    rw [comp_C_mul_X_coeff, coeff_eq_zero_of_natDegree_lt (h1.trans_lt hi), zero_mul]
  · rw [comp_C_mul_X_coeff]
    rcases le_or_gt i n with hi | hi
    · rw [Int.natAbs_mul, Int.natAbs_pow, Int.natAbs_natCast, mul_pow (B * 2)]
      exact Nat.mul_le_mul (minpoly_coeff_natAbs_le2 ha hn hB h i)
        ((Nat.pow_le_pow_left hdLeB _).trans (Nat.pow_le_pow_right hB hi))
    · simp [coeff_eq_zero_of_natDegree_lt (h1.trans_lt hi)]
  · rw [aeval_comp]
    simp

theorem exists_poly_of_mulHeight_le {z : K} (hn : finrank ℚ K ≤ n) (h : mulHeight₁ z ≤ n) :
    ∃ g : ℤ[X], g ≠ 0 ∧ g.natDegree ≤ n ∧ (∀ i, (g.coeff i).natAbs ≤ (n * n * 2 * (n * n)) ^ n) ∧
      aeval z g = 0 := by
  obtain ⟨d, hd, hle, hint⟩ := exists_nat_le_mulHeight₁ z
  have h1 : d ≤ n := by exact_mod_cast hle.trans h
  refine exists_bounded_minpoly hd (h1.trans (Nat.le_mul_self n)) hint hn fun φ => ?_
  rw [map_mul, norm_mul, Nat.cast_mul]
  exact mul_le_mul (by simpa using h1) ((norm_embedding_le_mul_height4 φ z).trans h) (norm_nonneg _) (by positivity)

theorem norm_root_le8 {g : ℤ[X]} (h0 : g ≠ 0) (h : ∀ i, (g.coeff i).natAbs ≤ n) {z : ℂ}
    (hz : aeval z g = 0) : ‖z‖ ≤ (n + 1 : ℕ) := by
  have h1 : g.map (algebraMap ℤ ℂ) ≠ 0 :=
    (Polynomial.map_ne_zero_iff (algebraMap ℤ ℂ).injective_int).2 h0
  have h2 : (g.map (algebraMap ℤ ℂ)).IsRoot z := by rwa [IsRoot.def, eval_map_algebraMap]
  have h3 := h2.norm_lt_cauchyBound h1
  have h4 : cauchyBound (g.map (algebraMap ℤ ℂ)) ≤ n + 1 := by
    rw [cauchyBound]
    gcongr
    refine (div_le_self zero_le ?_).trans (Finset.sup_le fun i _ => ?_)
    · rw [leadingCoeff_map_of_injective (algebraMap ℤ ℂ).injective_int, ← NNReal.coe_le_coe]
      have := Int.one_le_abs (leadingCoeff_ne_zero.2 h0)
      simp only [eq_intCast, NNReal.coe_one, coe_nnnorm, Complex.norm_intCast]
      exact_mod_cast this
    · rw [← NNReal.coe_le_coe]
      simp only [coeff_map, eq_intCast, coe_nnnorm, Complex.norm_intCast, NNReal.coe_natCast]
      rw [← Int.cast_abs, Int.abs_eq_natAbs]
      exact_mod_cast h i
  exact_mod_cast (h3.le.trans h4)

omit [NumberField K] in
theorem exists_denom_and_conj_bound_of_root {g : ℤ[X]} (h0 : g ≠ 0) (h : ∀ i, (g.coeff i).natAbs ≤ n) {z : K}
    (hz : aeval z g = 0) : ∃ d : ℕ, d ≠ 0 ∧ d ≤ n ∧ IsIntegral ℤ (d * z) ∧
      ∀ φ : K →+* ℂ, ‖φ z‖ ≤ (n + 1 : ℕ) := by
  refine ⟨g.leadingCoeff.natAbs, Int.natAbs_ne_zero.2 (leadingCoeff_ne_zero.2 h0), h _, ?_,
    fun φ => norm_root_le8 h0 h ?_⟩
  · have h1 := isIntegral_leadingCoeff_smul g z hz
    rw [zsmul_eq_mul] at h1
    rw [← Int.cast_natCast]
    rcases Int.natAbs_eq g.leadingCoeff with h2 | h2
    · rwa [← h2]
    · rw [h2] at h1
      simpa using h1.neg
  · have := aeval_algHom_apply φ.toIntAlgHom z g
    simpa [hz] using this

theorem mulHeight_le_of_small_poly_root {g : ℤ[X]} (h0 : g ≠ 0) (h : ∀ i, (g.coeff i).natAbs ≤ n) {z : K}
    (hz : aeval z g = 0) (hn : finrank ℚ K ≤ n) : mulHeight₁ z ≤ ((n + 1) ^ (3 * n) : ℕ) := by
  obtain ⟨d, h1, h2, h3, h4⟩ := exists_denom_and_conj_bound_of_root h0 h hz
  have h5 : (1 : ℝ) ≤ (n + 1 : ℕ) := by exact_mod_cast Nat.succ_pos n
  refine (mulHeight_le_of_denom_bound h1 h5 (by exact_mod_cast h2.trans n.le_succ) h3 h4).trans ?_
  rw [Nat.cast_pow]
  exact pow_le_pow_right₀ h5 (by omega)

theorem discr_le_of_bounded_generator {a : K} (ha : IsIntegral ℤ a) (hg : ℚ⟮a⟯ = ⊤) (hn : finrank ℚ K ≤ n) (hB : 1 ≤ B)
    (h : ∀ φ : K →+* ℂ, ‖φ a‖ ≤ B) :
    (discr K).natAbs ≤ (((n + 1) * ((B * 2) ^ n * (n + 1) * B ^ n)) ^ n) ^ n := by
  let x : 𝓞 K := ⟨a, ha⟩
  have h1 := aeval_derivative_mem_differentIdeal ℤ ℚ K x (by
    change Algebra.adjoin ℚ {a} = ⊤
    rw [← IntermediateField.adjoin_simple_toSubalgebra_of_isAlgebraic
      (Algebra.IsAlgebraic.isAlgebraic a), hg]
    rfl)
  have h2 : minpoly ℤ x = minpoly ℤ a := (minpoly.algebraMap_eq RingOfIntegers.coe_injective x).symm
  rw [h2] at h1
  set y := aeval x (derivative (minpoly ℤ a)) with hy
  have h3 : (y : K) = aeval a (derivative (minpoly ℤ a)) :=
    (aeval_algebraMap_apply K x _).symm
  have h4 : (y : K) ≠ 0 := by
    have := (Algebra.IsSeparable.isSeparable ℚ a).aeval_derivative_ne_zero (minpoly.aeval ℚ a)
    rwa [minpoly.isIntegrallyClosed_eq_field_fractions' ℚ ha, derivative_map,
      aeval_map_algebraMap, ← h3] at this
  set C := (n + 1) * ((B * 2) ^ n * (n + 1) * B ^ n) with hC
  have hOneLe2 : 1 ≤ C := Nat.pos_of_ne_zero (by positivity)
  have h5 : ∀ φ : K →+* ℂ, ‖φ y‖ ≤ C := fun φ => by
    rw [h3, aeval_eq_sum_range' (n := n + 1)
      (Nat.lt_succ_of_le ((natDegree_derivative_le _).trans
        ((Nat.sub_le _ _).trans (minpoly_natDegree_le3 ha hn)))), map_sum]
    refine (norm_sum_le _ _).trans ((Finset.sum_le_card_nsmul _ _
      (((B * 2) ^ n * (n + 1) * B ^ n : ℕ) : ℝ) fun i hi => ?_).trans (by simp [hC]))
    have hi : i ≤ n := Nat.le_of_lt_succ (Finset.mem_range.1 hi)
    have hLeadNe7 : ((|(minpoly ℤ a).coeff (i + 1)| : ℤ) : ℝ) ≤ ((B * 2) ^ n : ℕ) := by
      rw [Int.abs_eq_natAbs]
      exact_mod_cast minpoly_coeff_natAbs_le2 ha hn hB h (i + 1)
    rw [coeff_derivative, zsmul_eq_mul, map_mul, map_intCast, map_pow, norm_mul, norm_pow,
      Complex.norm_intCast, Int.cast_mul, abs_mul, ← Int.cast_abs, Nat.cast_mul, Nat.cast_mul]
    refine mul_le_mul (mul_le_mul hLeadNe7 ?_ (abs_nonneg _) (by positivity)) ?_ (by positivity)
      (by positivity)
    · rw [abs_of_nonneg (by positivity)]
      exact_mod_cast Nat.succ_le_succ hi
    · rw [Nat.cast_pow]
      exact (pow_le_pow_left₀ (norm_nonneg _) (h φ) _).trans
        (pow_le_pow_right₀ (by exact_mod_cast hB) hi)
  have hLeadNe7 := mulHeight_le_pow_of_integral_bound y.isIntegral_coe (by exact_mod_cast hOneLe2) h5
  obtain ⟨d, hd, hle, hint⟩ := exists_nat_le_mulHeight₁ (y : K)⁻¹
  rw [mulHeight₁_inv] at hle
  have h7 : d ≤ C ^ n := by
    have : d ≤ C ^ finrank ℚ K := by exact_mod_cast hle.trans hLeadNe7
    exact this.trans (Nat.pow_le_pow_right hOneLe2 hn)
  have hAuxBound : (d : 𝓞 K) = y * ⟨_, hint⟩ := by
    apply RingOfIntegers.ext
    change ((d : 𝓞 K) : K) = y * (d * (y : K)⁻¹)
    rw [show ((d : 𝓞 K) : K) = d from map_natCast (algebraMap (𝓞 K) K) d]
    field_simp
  have hGrowth := Ideal.absNorm_dvd_absNorm_of_le
    ((Ideal.span_singleton_le_iff_mem _).2 (hAuxBound ▸ Ideal.mul_mem_right _ _ h1 :
      (d : 𝓞 K) ∈ differentIdeal ℤ (𝓞 K)))
  rw [absNorm_differentIdeal K, Ideal.absNorm_span_natCast, RingOfIntegers.rank] at hGrowth
  exact (Nat.le_of_dvd (by positivity) hGrowth).trans ((Nat.pow_le_pow_left h7 _).trans
    (Nat.pow_le_pow_right (by positivity) hn))

open MeasureTheory mixedEmbedding InfinitePlace NNReal ENNReal in
theorem exists_bounded_integral_generator {N : ℕ} (hn : finrank ℚ K ≤ n) (hN : (discr K).natAbs ≤ N) :
    ∃ a : K, IsIntegral ℤ a ∧ ℚ⟮a⟯ = ⊤ ∧ ∀ φ : K →+* ℂ, ‖φ a‖ ≤ (N * 2 ^ n + 2 : ℕ) := by
  let b : ℝ≥0 := (N * 2 ^ n + 1 : ℕ)
  have h0 : 1 ≤ (discr K).natAbs := Int.natAbs_pos.2 (discr_ne_zero K)
  have hb : minkowskiBound K 1 < b := by
    have h1 : ((N : ℝ≥0) * 2 ^ n) < b := by simp [b]
    refine lt_of_le_of_lt ?_ (coe_lt_coe.mpr h1)
    rw [minkowskiBound, volume_fundamentalDomain_fractionalIdealLatticeBasis,
      Units.val_one, FractionalIdeal.absNorm_one, Rat.cast_one,
      ENNReal.ofReal_one, one_mul, mixedEmbedding.finrank, volume_fundamentalDomain_latticeBasis,
      coe_mul, ENNReal.coe_pow, coe_ofNat, ← one_mul ((N : ℝ≥0) : ℝ≥0∞)]
    gcongr
    · exact pow_le_one₀ (by positivity) (by simp)
    · rw [NNReal.sqrt_le_iff_le_sq, ← NNReal.coe_le_coe, coe_nnnorm, Int.norm_eq_abs,
        ← Int.cast_abs, Int.abs_eq_natAbs, Int.cast_natCast]
      have : (discr K).natAbs ≤ N ^ 2 := by nlinarith
      exact_mod_cast this
    · exact one_le_two
  have hb1 : (b : ℝ) + 1 = (N * 2 ^ n + 2 : ℕ) := by simp [b]; ring
  obtain ⟨w⟩ : Nonempty (InfinitePlace K) := inferInstance
  rcases isReal_or_isComplex w with hw | hw
  · obtain ⟨a, h1, h2⟩ := exists_primitive_element_lt_of_isReal K hw (B := b) (hb.trans_le (by
      exact le_mul_of_one_le_left zero_le (mod_cast one_le_convexBodyLTFactor K)))
    refine ⟨a, a.isIntegral_coe, h1, (le_iff_le _ _).1 fun w => (h2 w).le.trans ?_⟩
    rw [← hb1, NNReal.coe_max]
    exact max_le (by linarith) (by simp)
  · obtain ⟨a, h1, h2⟩ := exists_primitive_element_lt_of_isComplex K hw (B := b) (hb.trans_le (by
      exact le_mul_of_one_le_left zero_le (mod_cast one_le_convexBodyLT'Factor K)))
    refine ⟨a, a.isIntegral_coe, h1, (le_iff_le _ _).1 fun w => (h2 w).le.trans ?_⟩
    rw [← hb1]
    exact Real.sqrt_le_iff.2 ⟨by positivity, by nlinarith [b.2]⟩

end Computable2.IntegralityLemmas
