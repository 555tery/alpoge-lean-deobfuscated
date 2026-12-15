/- Reading edition
Uses height invariance under embeddings and conjugacy to bound each rational minimal
polynomial coefficient’s height by the number field degree times one plus the element’s
height.
-/

module
public import P.Vojta.P.PlaceSumCompatibilityAndHeightReductions
public import P.Arithmetic.S.SplitPolynomialCoefficientHeights
public import P.Arithmetic.S.SeparablePolynomialRootEnumeration
public import P.Arithmetic.I.InfinitePlaceSumUnderExtension
public import P.Arithmetic.F.FinitePlaceHeightSumUnderExtension
public import P.Arithmetic.P.ProjectiveHeightExtensionByPlaces
public import P.Arithmetic.F.FrameBoundsFromSplittingFields

@[expose] public section

noncomputable section
namespace ArithmeticCore.V.Main7.Compatibility
open StatementData NumberField Height Polynomial Module

private theorem ht_map_number_field {F₀ F : Type} [Field F₀] [NumberField F₀] [Field F] [NumberField F] (f : F₀ →+* F)
    (x : F₀) : ht (f x) = ht x := by
  let := f.toAlgebra
  have hmul : finrank ℚ F₀ * finrank F₀ F = finrank ℚ F := Module.finrank_mul_finrank ℚ F₀ F
  have h := ArithmeticCore.ReciprocalDifferenceHeights.Frame.EffectiveMixedShimuraModelForm.frameBoundsFromSplitEstimates.log_height_one_algebra_map
    (ArithmeticCore.ReciprocalDifferenceHeights.Frame.EffectiveMixedShimuraModelForm.height_extension_of_place_sums ArithmeticCore.ReciprocalDifferenceHeights.Frame.EffectiveMixedShimuraModelForm.infinite_place_sum_extension
      ArithmeticCore.ReciprocalDifferenceHeights.Frame.EffectiveMixedShimuraModelForm.finite_place_sum_extension) F₀ F x
  have h0 : (0 : ℝ) < finrank F₀ F := by exact_mod_cast Module.finrank_pos
  have h1 : (0 : ℝ) < finrank ℚ F₀ := by exact_mod_cast Module.finrank_pos
  unfold ht
  change logHeight₁ (algebraMap F₀ F x) / _ = _
  rw [h, ← hmul]
  push_cast
  field_simp

private theorem ht_eq_of_minpoly_root2 {F L : Type} [Field F] [NumberField F] [Field L] [NumberField L]
    (x : F) {r : L} (hr : aeval r (minpoly ℚ x) = 0) : ht r = ht x := by
  have hx : IsIntegral ℚ x := Algebra.IsIntegral.isIntegral x
  have hmem : r ∈ (minpoly ℚ x).aroots L := mem_aroots.mpr ⟨minpoly.ne_zero hx, hr⟩
  set φ := (IntermediateField.algHomAdjoinIntegralEquiv ℚ hx).symm ⟨r, hmem⟩
  have hφ : φ (IntermediateField.AdjoinSimple.gen ℚ x) = r :=
    IntermediateField.algHomAdjoinIntegralEquiv_symm_apply_gen ℚ hx ⟨r, hmem⟩
  have h1 := ht_map_number_field φ.toRingHom (IntermediateField.AdjoinSimple.gen ℚ x)
  have h2 := ht_map_number_field (IntermediateField.adjoin ℚ ({x} : Set F)).val.toRingHom (IntermediateField.AdjoinSimple.gen ℚ x)
  simp only [AlgHom.toRingHom_eq_coe, RingHom.coe_coe, hφ] at h1
  simp only [AlgHom.toRingHom_eq_coe, RingHom.coe_coe, IntermediateField.coe_val,
    IntermediateField.AdjoinSimple.coe_gen] at h2
  rw [h1, h2]

theorem minpoly_coefficient_height_bound : MinpolyCoefficientHeightBound := by
  intro F _ _ x k
  have hx : IsIntegral ℚ x := Algebra.IsIntegral.isIntegral x
  set p := minpoly ℚ x with hp
  obtain ⟨L, _, _, hA, e, -, hMapEq12⟩ :=
    ArithmeticCore.ReciprocalDifferenceHeights.Frame.EffectiveMixedShimuraModelForm.separable_splitting_factorization ℚ p (minpoly.monic hx) (Algebra.IsSeparable.isSeparable ℚ x)
  obtain rfl : hA = DivisionRing.toRatAlgebra := Subsingleton.elim _ _
  have hRoot5 : ∀ j, ht (e j) = ht x := fun j => by
    refine ht_eq_of_minpoly_root2 x ?_
    rw [aeval_def, eval₂_eq_eval_map, ← hp, hMapEq12, eval_prod]
    exact Finset.prod_eq_zero (Finset.mem_univ j) (by simp)
  have hcoeff : algebraMap ℚ L (p.coeff k) = (∏ j, (X - C (e j))).coeff k := by
    rw [← hMapEq12, coeff_map]
  have hL : (0 : ℝ) < finrank ℚ L := by exact_mod_cast Module.finrank_pos
  have hL' : (finrank ℚ L : ℝ) ≠ 0 := hL.ne'
  have hlog : ∀ y : L, logHeight₁ y = finrank ℚ L * ht y := fun y => by
    unfold ht; field_simp
  have hbound := ArithmeticCore.ReciprocalDifferenceHeights.Frame.EffectiveMixedShimuraModelForm.split_polynomial_coeff_height_bound L e k
  rw [← hcoeff, hlog] at hbound
  simp only [hlog, hRoot5, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at hbound
  have hHeight : ht (p.coeff k) ≤ p.natDegree * (ht x + Real.log 2) := by
    rw [← ht_map_number_field (algebraMap ℚ L)]
    have hmul : (finrank ℚ L : ℝ) * ht (algebraMap ℚ L (p.coeff k)) ≤
        finrank ℚ L * (p.natDegree * (ht x + Real.log 2)) :=
      hbound.trans_eq (by ring)
    exact le_of_mul_le_mul_left hmul hL
  have hd : (p.natDegree : ℝ) ≤ finrank ℚ F := by exact_mod_cast minpoly.natDegree_le x
  have hx0 : 0 ≤ ht x := div_nonneg (zero_le_logHeight₁ x) (Nat.cast_nonneg _)
  have h2 : Real.log 2 ≤ 1 := by
    have := Real.log_le_sub_one_of_pos (x := 2) (by norm_num)
    linarith
  calc ht (p.coeff k) ≤ p.natDegree * (ht x + Real.log 2) := hHeight
    _ ≤ finrank ℚ F * (ht x + 1) := by
      gcongr

end ArithmeticCore.V.Main7.Compatibility
