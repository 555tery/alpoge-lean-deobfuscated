/- Reading edition
Assembles bounds for auxiliary assignments, existence of relation data and the reduction
to bounded inputs into a conditional proof of the height elimination factorization
statement.
-/

import P.Arithmetic.A.AuxiliaryRelationDataAndBounds
import P.Arithmetic.R.RelationDegreeAndHouseBounds

namespace ArithmeticCore.F
open NumberField Module ArithmeticCore.HeightElimination

theorem discr_log_at_least_one : DiscrLogAtLeastOne := fun F _ _ => ArithmeticCore.HeightElimination.one_le_lD2 F

theorem five_le_aux_param_threshold (d r : ℕ) : (5 : ℝ) ≤ auxParamThreshold d r := by
  have h1 : 1 ≤ (d + 1) ^ 3 := Nat.one_le_pow _ _ (Nat.succ_pos d)
  have h : 5 ≤ auxParamThreshold d r := by
    simp only [auxParamThreshold, cubicDegreeBound2]
    nlinarith [h1, Nat.zero_le ((d + 1) * r ^ 4)]
  exact_mod_cast h

theorem factorization_of_bounded_construction (hOneLe40 : DiscrLogAtLeastOne) (hIntermediate8 : Bounded2) (hBoundAux9 : Construction3) : IntegralTupleConstruction auxParamThreshold := by
  intro F _ _ d r hd hr δ x hDeltaPos hδ1 _ _ hGapLe hEventually17
  subst hd
  have hl : 1 ≤ onePlusLogAbsDiscriminant F := hOneLe40 F
  have h5 : (5 : ℝ) ≤ auxParamThreshold (finrank ℚ F) r * onePlusLogAbsDiscriminant F :=
    le_trans (five_le_aux_param_threshold _ r) (le_mul_of_one_le_right (by positivity) hl)
  obtain ⟨X, hXMem11, hX1, hXBound19, hXBound, hXProp⟩ := hIntermediate8 F x δ hDeltaPos.le hδ1 hGapLe (le_trans h5 hEventually17)
  obtain ⟨z, hz⟩ := hBoundAux9 F r hr (δ / 2 ^ (finrank ℚ F + 2)) X hXMem11 hX1 hXBound19 hXProp (le_trans hEventually17 hXBound)
  exact ⟨StatementData.ht X, z, hXBound, hz⟩

theorem assignment_bounds_of_components (hHeightEstimates : RelationAssignmentVanishes) (hU : AssignmentHouseBounds) (hL : AssignmentNormBounds) : RelationAssignmentBounds := by
  intro F _ _ r hr δ X R hRSpec15 hg hEventually17
  obtain ⟨uWitness, hImportedAux, hunit, hUSpec⟩ := hU F r hr X R hRSpec15 hEventually17
  obtain ⟨hc, hm, hnc, hlo, hhi⟩ := hL F r hr δ X R hRSpec15 hg hEventually17
  exact ⟨hHeightEstimates F r R, ⟨hc, hm⟩, uWitness, hImportedAux, hunit, hUSpec, hnc, hlo, hhi⟩

theorem construction_of_relation_data (hR : BoundedRelationDataExistence) (hS : RelationAssignmentBounds) : Construction3 := by
  intro F _ _ r hr δ X hXMem11 hX1 hXBound19 hg hEventually17
  obtain ⟨R, hRSpec15⟩ := hR F r hr X hXMem11 hX1 hXBound19
  exact ⟨auxVarValues R, hS F r hr δ X R hRSpec15 hg hEventually17⟩

theorem factorization_of_arithmetic_inputs (hIntegralSize : LogHouseNormProperties) (hMk : MinkowskiIdealElement) (hHeightNorm : HeightNormFormula) (hRadicalHeight : RadicalHeightBound)
    (hSo : PowerFactorizationLogBound) (hAuxBase2 : BezoutRelationBound) (hHL : DegreeEstimates) (hPN : QuadMapRadicalBound) (hAuxBound25 : IterateReturnBound) (hHeightEstimates : RelationAssignmentVanishes)
    (hQuadHeight : QuadHeightReduction) (hIntermediate8 : LargeDefectReduction) (hFractionRep : FractionRepresentationReduction) (hSp : SplitReduction) (hPowerTwist : PowerTwistReduction)
    (hCombine9 : RelationDataExistenceReduction) (hSU : AssignmentHouseBoundsReduction) (hSLLe : AssignmentNormBoundsReduction) : IntegralTupleConstruction auxParamThreshold :=
  factorization_of_bounded_construction discr_log_at_least_one (hIntermediate8 (hQuadHeight hHL) hPN hAuxBound25)
    (construction_of_relation_data (hCombine9 (hFractionRep hMk hHeightNorm hIntegralSize) hRadicalHeight (hSp hSo hMk hIntegralSize) (hPowerTwist hMk hIntegralSize) hAuxBase2) (assignment_bounds_of_components hHeightEstimates (hSU hIntegralSize) (hSLLe hIntegralSize)))

end ArithmeticCore.F
