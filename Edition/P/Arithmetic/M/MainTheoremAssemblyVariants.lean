/- Reading edition
Derives the main positively homogeneous statement from progressively finer collections of
component hypotheses, from a kernel specification down to individual homogenization,
substitution, Witt weight and descent laws.
-/

import P.Arithmetic.W.WittHomogenizationTransferConditions

open scoped NNReal BigOperators
noncomputable section
namespace ArithmeticCore.E.PositivelyHomogeneous
open AuxiliaryTheory MvPolynomial

theorem homogeneous_bound_of_auxiliary_estimates (hS : CardinalityBounds) (hP : HeightTransferBounds) (extended_coordinate_height_bounds : extendedCoordHeightBounds) (hRelSpec : relationPolysSpec) (hK : WittVanishingDescent) (AdjointCharts : ℕ → ℕ)
    (hQ : uniformCoordinateVanishing AdjointCharts) : uniformIntegerVanishing (constantH2 AdjointCharts) := by
  intro ι κ φ _ _ _ n s k hι hκ hφ hn hnk hs J z ρ u g τ γ M hJLowerBound hz hρ hu hM hLeJ
  obtain ⟨hι', hκ', hφ', hn', hs', hSAuxLeft, hSAuxRight⟩ := hS ι κ φ n s k hι hκ hφ hn hnk hs
  have hH : ConstantTuple2.arithmeticHypotheses s k (constantH2 AdjointCharts k) J z ρ u g τ γ := ⟨hz, hρ, hu⟩
  have hA : 1 ≤ 10 ^ 4 * k ^ 8 := Nat.one_le_iff_ne_zero.2 (by positivity)
  have hCardSuccLe : AdjointCharts (hSecondCoord k) + 1 ≤ constantH2 AdjointCharts k := by
    unfold constantH2 hSecondCoord
    calc AdjointCharts (1000 * k ^ 8) + 1 ≤ 10 ^ 4 * k ^ 8 * (AdjointCharts (1000 * k ^ 8) + 1) := Nat.le_mul_of_pos_left _ hA
      _ ≤ (10 ^ 4 * k ^ 8 * (AdjointCharts (1000 * k ^ 8) + 1)) ^ 2 := Nat.le_self_pow (by norm_num) _
  have hJ' : (((10 ^ 4 * k ^ 8 * (AdjointCharts (hSecondCoord k) + 1)) ^ 2 : ℕ) : ℝ) ≤ J := hJLowerBound
  have hJPos : (0 : ℝ) < J := lt_of_lt_of_le (by exact_mod_cast (Nat.succ_pos _).trans_le hCardSuccLe) hJLowerBound
  have hCardLeMulJ : ((AdjointCharts (hSecondCoord k) : ℕ) : ℝ) ≤ weightDenominator k * J := by
    have h1 : ((AdjointCharts (hSecondCoord k) : ℕ) : ℝ) ≤ (constantH2 AdjointCharts k : ℝ) := by exact_mod_cast (Nat.le_succ _).trans hCardSuccLe
    have h2 : (1 : ℝ) ≤ weightDenominator k := by exact_mod_cast (show 1 ≤ weightDenominator k by unfold weightDenominator; omega)
    exact h1.trans (hJLowerBound.trans (le_mul_of_one_le_left hJPos.le h2))
  obtain ⟨hτ', hPRel, hPBound, hPSpec2⟩ := hP ι κ φ n s k hι hκ hφ hn hnk hs (constantH2 AdjointCharts k) J z ρ u g τ γ M hJPos hH hM hLeJ
  obtain ⟨q, hq, hQFirst, hTwoLe, hImportedBound⟩ := hQ (ExtendedIndex2 ι φ s) (RelationIndex κ φ s) φ n s (hSecondCoord k) hι' hκ' hφ' hn hn' hs'
    (weightDenominator k * J) (stageChoice s) (fun j f => eval z (u j f)) g (variableWeights n k τ u) (levelWeight3 k γ) (M' s z u M) hCardLeMulJ hτ' hPRel hPBound hPSpec2
  obtain ⟨hrel, hRelBound⟩ := hRelSpec ι κ φ n s k hι hκ hφ hn hnk hs (constantH2 AdjointCharts k) (AdjointCharts (hSecondCoord k)) J z ρ u g τ γ q hJ' hCardSuccLe hH hq hTwoLe
  obtain ⟨p, hp, hPSpec, hkp, hVanish⟩ := hImportedBound (y' n k q J z u) (e' n k q J τ z u) (relationPolys n k τ ρ u)
    (extended_coordinate_height_bounds ι κ φ n s k hι hκ hφ hn hnk hs (constantH2 AdjointCharts k) (AdjointCharts (hSecondCoord k)) J z ρ u g τ γ q hJ' hCardSuccLe hH hq hTwoLe) hrel hRelBound
  refine ⟨p, hp, fun hd => hPSpec (Dvd.dvd.mul_left (by unfold M'; exact Dvd.dvd.mul_right hd _) _), lt_trans hSAuxLeft hkp, ?_⟩
  exact hK ι κ φ n s k hι hκ hφ hn hnk hs (constantH2 AdjointCharts k) J z ρ u g τ γ q hJPos hH p
    (fun h => hPSpec (Dvd.dvd.mul_right h _)) hVanish

theorem main_of_kernel_spec (hS : CardinalityBounds) (hP : HeightTransferBounds) (extended_coordinate_height_bounds : extendedCoordHeightBounds) (hRelSpec : relationPolysSpec) (hK : WittVanishingDescent) : ArithmeticCore.E.PositivelyHomogeneous :=
  fun AdjointCharts hQ => homogeneous_bound_of_auxiliary_estimates hS hP extended_coordinate_height_bounds hRelSpec hK AdjointCharts hQ

theorem main_of_stage_transfer_and_descent (hS : CardinalityBounds) (hP : HeightTransferBounds) (extended_coordinate_height_bounds : extendedCoordHeightBounds) (hRelSpec : relationPolysSpec) (hKc : stageHomogenizationTransfer) (hHeightPos3 : homogenizedVanishingDescent) (hKs : deriveFromStageTransferAndDescent) :
    ArithmeticCore.E.PositivelyHomogeneous :=
  main_of_kernel_spec hS hP extended_coordinate_height_bounds hRelSpec (hKs hKc hHeightPos3)

theorem main_of_stage_components (hS : CardinalityBounds) (hP : HeightTransferBounds) (extended_coordinate_height_bounds : extendedCoordHeightBounds) (hRelSpec : relationPolysSpec) (h1 : HomogenizationLaws) (h2 : SubstitutionLaws2)
    (h3 : relationProductTransfer) (h4 : BoundedConstraintReduction) (h5 : SlotBezoutIdentity) (hBC : RelationLiftMembership) (hStageBounds : stageHomogenizationParameterBounds) (hC : deriveStageHomogenizationTransfer)
    (hHeightPos3 : homogenizedVanishingDescent) (hKs : deriveFromStageTransferAndDescent) : ArithmeticCore.E.PositivelyHomogeneous :=
  main_of_stage_transfer_and_descent hS hP extended_coordinate_height_bounds hRelSpec (hC h1 h2 h3 h4 h5 hBC hStageBounds) hHeightPos3 hKs

theorem main_of_all_component_laws (hS : CardinalityBounds) (hP : HeightTransferBounds) (extended_coordinate_height_bounds : extendedCoordHeightBounds) (hRelSpec : relationPolysSpec) (h1 : HomogenizationLaws) (h2 : SubstitutionLaws2) (hB : InversePowCoeffBounds)
    (hW : WittMulSupportWeights) (hWittCoeffIds : wittRelationCoefficientIdentities) (hHomogCoeffs : homogeneousWittRelationCoefficients) (hRT : deriveRelationProductTransfer) (hBC : RelationLiftMembership) (hConstraintAsm : ConstraintReductionAssembly)
    (h5 : SlotBezoutIdentity) (hStageBounds : stageHomogenizationParameterBounds) (hC : deriveStageHomogenizationTransfer) (hHeightPos3 : homogenizedVanishingDescent) (hKs : deriveFromStageTransferAndDescent) : ArithmeticCore.E.PositivelyHomogeneous :=
  main_of_stage_transfer_and_descent hS hP extended_coordinate_height_bounds hRelSpec
    (hC h1 h2 (hRT h1 h2 hB hW hWittCoeffIds hHomogCoeffs) (hConstraintAsm h1 h2 hBC) h5 hBC hStageBounds) hHeightPos3 hKs

end ArithmeticCore.E.PositivelyHomogeneous
