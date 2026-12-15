/- Reading edition
Constructs a nonzero integer of bounded logarithmic height excluding bad primes for
irreducibility, then combines this with further conditions on reduced curve data.
-/

import P.ExplicitBounds.C.CommonDivisorBoundsUnderReduction
import P.ExplicitBounds.B.BivariateCoefficientHouseEstimates
import P.ExplicitBounds.C.CurveFactorizationRelationWitnesses
import P.ExplicitBounds.B.BinaryHomogenizationAndIrreducibility

noncomputable section

namespace ArithBounds.Curves2

open NumberField Polynomial AuxiliaryTheory ArithmeticCore ArithmeticCore.D
open AuxiliaryTheory.PrimeCoordinates (PrimeFieldClosure)

def combinedHeightConstant2 (a N d : ℕ) : ℕ :=
  d * ((3 * N + 1) * (3 * a * N + 1) + differentialRelationColumnCount a N) *
      (degreeConstant2 a N + (3 * N + 1) * (3 * a * N + 1) + differentialRelationColumnCount a N + 3) +
    d * ((2 * N + 1) * (2 * a * N + 1) + derivativeSyzygyColumnCount a N) *
      (degreeConstant2 a N + (2 * N + 1) * (2 * a * N + 1) + derivativeSyzygyColumnCount a N + 3)

private theorem le_constant {a N d : ℕ} (ha : 1 ≤ a) : N ≤ curveSelectionDegreeBound a N d := by
  have : N ≤ a ^ 2 * N ^ 4 :=
    (Nat.le_self_pow (by norm_num) N).trans (Nat.le_mul_of_pos_left _ (by positivity))
  unfold curveSelectionDegreeBound relationWeightCutoff
  nlinarith

private theorem log_bound_le_cast (d m n C : ℕ) (Λ : ℝ) (hΛ : 0 ≤ Λ) :
    (d : ℝ) * ((m : ℝ) + n) * ((2 * Λ + Real.log C) + Real.log ((m : ℝ) + n + 1)) ≤
      ((d * (m + n) * (C + m + n + 3) : ℕ) : ℝ) * (1 + Λ) := by
  have h1 : Real.log C ≤ C := Real.log_le_self (by positivity)
  have h2 : Real.log ((m : ℝ) + n + 1) ≤ (m : ℝ) + n + 1 := Real.log_le_self (by positivity)
  have h3 : (0 : ℝ) ≤ ((C : ℝ) + m + n + 1) * Λ := by positivity
  push_cast
  rw [mul_assoc ((d : ℝ) * _)]
  gcongr
  nlinarith

theorem exists_irreducibility_exception :
    ∀ (a N d : ℕ) (F : Type) [Field F] [NumberField F], Module.finrank ℚ F = d →
    ∀ (poly4 : (MvPolynomial (Fin 2) (𝓞 F))[X]) (α₁ β₁ : 𝓞 F) (cofactor : MvPolynomial (Fin 2) (𝓞 F))
      (Λ : ℝ), 0 ≤ Λ →
      WeightedMonicFormOverRing a N poly4 → WeightedCurveData a N (mapToField poly4) (α₁ : F) (β₁ : F) (cofactor.map (algebraMap
          (𝓞 F) F)) →
      MvPolynomial.eval ![0, 1] (normInAdjoinRoot (mapToField poly4) (derivative (mapToField poly4))) ≠ 0 →
      (∀ i m, Real.log (max 1 (house (((poly4.coeff i).coeff m : 𝓞 F) : F))) ≤ Λ) →
      ∃ E : ℤ, E ≠ 0 ∧ ArithmeticCore.integerLogHeight E ≤ combinedHeightConstant2 a N d * (1 + Λ) ∧
        ∀ (p : ℕ) [Fact p.Prime] (σ : 𝓞 F →+* WittVector p (PrimeFieldClosure p)), ¬ (p : ℤ) ∣ E →
            curveSelectionDegreeBound a N d < p →
          Irreducible (reduceModP σ poly4) := by
  intro a N d F _ _ hd poly4 α₁ β₁ cofactor Λ hΛ hPoly5 hData5 _ hCoeffHeight6
  have hN1 : 1 ≤ N := by have := hData5.N2; omega
  have hC : 1 ≤ degreeConstant2 a N := Nat.succ_le_of_lt (by unfold degreeConstant2; positivity)
  have hl : 0 ≤ 2 * Λ + Real.log (degreeConstant2 a N) := by
    have := Real.log_nonneg (by exact_mod_cast hC : (1 : ℝ) ≤ degreeConstant2 a N); linarith
  obtain ⟨hFamilyExists, hFamilySpec⟩ := specialized_log_house_bounds a N F poly4 Λ hΛ hPoly5 hCoeffHeight6
  obtain ⟨hUnit, hCNonneg, hFirstRankSize, leftRestriction⟩ := exists_rank_preserver_height_bound d F hd _ _
    (differentialRelationMatrix a N (dehomogenizeOverRing poly4)) _ hl hFamilyExists
  obtain ⟨hSecondUnit, hSecondWithin, hSecondRankSize, rightRestriction⟩ := exists_rank_preserver_height_bound d F hd _ _
    (derivativeSyzygyMatrix a N (dehomogenizeOverRing poly4)) _ hl hFamilySpec
  have hCoordDual : WeightedMonicForm a N (mapToField poly4) := admissible_map_to_field hPoly5 (algebraMap (𝓞 F) F)
  have hMapEq : (dehomogenizeOverRing poly4).map (mapRingHom (algebraMap (𝓞 F) F)) =
      Curves2.dehomogenize (mapToField poly4) := (dehomogenize_map _ poly4).symm
  obtain ⟨hPolyIrred, hNormBound, hbF, -⟩ := dehomogenize_properties hCoordDual
  have hirr := irreducible_dehomogenize (map_ringHom (algebraMap F (AlgebraicClosure F)) hCoordDual)
      hData5.geometricallyIrreducible
  rw [show Curves2.dehomogenize _ = _ from dehomogenize_map _ _] at hirr
  obtain ⟨hMonicAux, hIrredSpec⟩ := char_zero_irreducible_relations F N _ hPolyIrred hNormBound hN1 hirr
  obtain ⟨hFieldData, -, hFieldSpec, -⟩ := specialized_relation_rank_bounds a N (𝓞 F) (dehomogenizeOverRing poly4) F
    (algebraMap (𝓞 F) F) hN1 (by rw [hMapEq]; exact hbF)
  rw [hMapEq] at hFieldData hFieldSpec
  have hFieldResult := hFieldData fun u w hu _ hR => hMonicAux u w hu.1 hR
  have hIrredResult := hFieldSpec fun x y _ hy hxy => hIrredSpec x y (lt_of_le_of_lt hy.1 (by omega)) hxy
  refine ⟨hUnit * hSecondUnit, mul_ne_zero hCNonneg hSecondWithin, ?_, fun p _ σ hNotDvd9 hkp => ?_⟩
  · calc ArithmeticCore.integerLogHeight (hUnit * hSecondUnit) ≤ ArithmeticCore.integerLogHeight hUnit +
      ArithmeticCore.integerLogHeight hSecondUnit := integerLogHeight_mul_le _ _
      _ ≤ _ := add_le_add (hFirstRankSize.trans (log_bound_le_cast _ _ _ _ Λ hΛ))
          (hSecondRankSize.trans (log_bound_le_cast _ _ _ _ Λ hΛ))
      _ = (combinedHeightConstant2 a N d : ℝ) * (1 + Λ) := by unfold combinedHeightConstant2; push_cast; ring
  have hCastNeZero (E : ℤ) (hE : ¬ (p : ℤ) ∣ E) : (E : PrimeFieldClosure p) ≠ 0 := fun h =>
    hE ((CharP.intCast_eq_zero_iff (PrimeFieldClosure p) p E).mp h)
  have rR := leftRestriction (PrimeFieldClosure p) (wittReduction.comp σ) (hCastNeZero hUnit fun h =>
      hNotDvd9 (dvd_mul_of_dvd_left h hSecondUnit))
  have hRightApplied := rightRestriction (PrimeFieldClosure p) (wittReduction.comp σ) (hCastNeZero hSecondUnit fun h =>
      hNotDvd9 (dvd_mul_of_dvd_right h hUnit))
  have hCoordDualMod : WeightedMonicForm a N (reduceModP σ poly4) := by rw [reduce_eq_map_comp]; exact admissible_map_to_field hPoly5 _
  have hMapResidueEq : (dehomogenizeOverRing poly4).map (mapRingHom (wittReduction.comp σ)) = Curves2.dehomogenize
      (reduceModP σ poly4) := by
    rw [reduce_eq_map_comp]; exact (dehomogenize_map _ poly4).symm
  obtain ⟨-, hnp, hResidueIrred, hwp⟩ := dehomogenize_properties hCoordDualMod
  obtain ⟨-, hResidueData, -, hResidueSpec⟩ := specialized_relation_rank_bounds a N (𝓞 F) (dehomogenizeOverRing poly4)
      (PrimeFieldClosure p)
    (wittReduction.comp σ) hN1 (by rw [hMapResidueEq]; exact hResidueIrred)
  rw [hMapResidueEq] at hResidueData hResidueSpec
  have hNLtP : N < p := (le_constant hData5.a1).trans_lt hkp
  by_contra hni
  rw [hCoordDualMod.monic.irreducible_iff_natDegree] at hni
  push Not at hni
  obtain ⟨f, g, hf, hg, hfg, hf0, hg0⟩ := hni fun h1 => by
    have := hCoordDualMod.deg; rw [h1, natDegree_one] at this; omega
  obtain ⟨hFactorData, hCases⟩ := factorization_has_bounded_witness (PrimeFieldClosure p) p a N _ (Curves2.dehomogenize f)
      (Curves2.dehomogenize g)
    (by rw [← hfg]; exact Polynomial.map_mul _) (hf.map _) (hg.map _)
    (by unfold Curves2.dehomogenize; rw [hf.natDegree_map]; omega)
    (by unfold Curves2.dehomogenize; rw [hg.natDegree_map]; omega)
    hnp hNLtP hwp
  rcases hCases with ⟨u, w, hu, hw, hR, hCaseEq⟩ | ⟨x, y, hx, hy, hxy, hCaseEq⟩
  · have := hResidueData hFactorData u w hu hw hR hCaseEq; omega
  · have := hResidueSpec x y hx hy hxy hCaseEq; omega

def sumConstants (cg ci : ℕ → ℕ → ℕ → ℕ) (a N d : ℕ) : ℕ := cg a N d + ci a N d

theorem exists_curve_data_reduction_exception :
    ∀ (a N d : ℕ) (F : Type) [Field F] [NumberField F], Module.finrank ℚ F = d →
    ∀ (poly4 : (MvPolynomial (Fin 2) (𝓞 F))[X]) (α₁ β₁ : 𝓞 F) (cofactor : MvPolynomial (Fin 2) (𝓞 F))
      (Λ : ℝ), 0 ≤ Λ →
      WeightedMonicFormOverRing a N poly4 → WeightedCurveData a N (mapToField poly4) (α₁ : F) (β₁ : F) (cofactor.map (algebraMap
          (𝓞 F) F)) →
      MvPolynomial.eval ![0, 1] (normInAdjoinRoot (mapToField poly4) (derivative (mapToField poly4))) ≠ 0 →
      (∀ i m, Real.log (max 1 (house (((poly4.coeff i).coeff m : 𝓞 F) : F))) ≤ Λ) →
      Real.log (max 1 (house ((α₁ : 𝓞 F) : F))) ≤ Λ →
      Real.log (max 1 (house ((β₁ : 𝓞 F) : F))) ≤ Λ →
      (∀ m, Real.log (max 1 (house ((cofactor.coeff m : 𝓞 F) : F))) ≤ Λ) →
      ∃ E : ℤ, E ≠ 0 ∧ ArithmeticCore.integerLogHeight E ≤ (sumConstants (curveHeightBound heightConstant3)
          combinedHeightConstant2) a N d * (1 +
          Λ) ∧
        ∀ (p : ℕ) [Fact p.Prime] (σ : 𝓞 F →+* WittVector p (PrimeFieldClosure p)), ¬ (p : ℤ) ∣ E →
            curveSelectionDegreeBound a N d < p →
          ReducedCurveData a N (reduceModP σ poly4) (wittReduction (σ α₁)) (wittReduction (σ β₁)) (cofactor.map
              (wittReduction.comp σ)) := by
  intro a N d F _ _ hd poly4 α₁ β₁ cofactor Λ hΛ hPoly5 hData5 hDataAux hCoeffHeight6 hAlphaAux hBetaStep hLamStep
  obtain ⟨hTower, hTowerLe, hTowerAux, hTowerSpec⟩ :=
    exists_common_divisor_exception a N d F hd poly4 α₁ β₁ cofactor Λ hΛ hPoly5 hData5 hDataAux hCoeffHeight6 hAlphaAux hBetaStep hLamStep
  obtain ⟨Ei, hEIndep, hEiAux, hEiSpec⟩ :=
    exists_irreducibility_exception a N d F hd poly4 α₁ β₁ cofactor Λ hΛ hPoly5 hData5 hDataAux hCoeffHeight6
  refine ⟨hTower * Ei, mul_ne_zero hTowerLe hEIndep, ?_, fun p _ σ hNotDvd9 hkp => ?_⟩
  · calc ArithmeticCore.integerLogHeight (hTower * Ei) ≤ ArithmeticCore.integerLogHeight hTower +
      ArithmeticCore.integerLogHeight Ei := integerLogHeight_mul_le _ _
      _ ≤ _ := add_le_add hTowerAux hEiAux
      _ = _ := by simp only [sumConstants, Nat.cast_add]; ring
  have lambdaHomogeneous : cofactor.IsHomogeneous (a - 1) :=
    is_homogeneous_of_map_injective (IsFractionRing.injective (𝓞 F) F) hData5.lambdaHomogeneous
  refine ⟨hData5.a1, hData5.N2, ?_, lambdaHomogeneous.map _, hEiSpec p σ (fun h => hNotDvd9 (dvd_mul_of_dvd_right h hTower)) hkp,
    hTowerSpec p σ (fun h => hNotDvd9 (dvd_mul_of_dvd_left h Ei)) hkp⟩
  rw [reduce_eq_map_comp]
  exact admissible_map_to_field hPoly5 _

end ArithBounds.Curves2
