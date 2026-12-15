/- Reading edition
Shows successive iterates of the jump operator on the imported Vojta constant are
step-bounded, satisfy retraction properties beyond the third iterate, and are computable
with a coset list at the sixth.
-/

import P.Arithmetic.L.LogCotangentExcessComplexityBounds
import P.Consequences.C.ClosedSubgroupStructure
import P.Consequences.S.SpecialisationDifferencesInStabilizer
import P.Consequences.D.DerivationExtensionAndCompatibleSteps
import P.Consequences.V.VojtaConstantJumpLifts
import P.Consequences.G.GenericLiftsViaFormalPowerSeries
import P.Consequences.A.AlgebraicSizeOfPolynomialRoots
import P.Consequences.S.SpecializationOfBoundedAlgebraicTuples
import P.Consequences.A.AlgebraicConstantsAndSizeTransport
import P.Consequences.L.LogFormRangeAndDerivationBases
import P.Consequences.I.IteratedGrowthLiftBounds
import P.Consequences.G.GrowthLiftForTwoPointData
import P.Consequences.B.BoundedTranslatesAvoidingZeros
import P.Consequences.G.GenericCoordinateEstimateAssembly
import P.Consequences.V.ValuativeBoundsForProjectiveChartRatios
import P.Consequences.E.ExceptionalElementSizeTransfer
import P.Consequences.A.AssemblyOfBoundedCosetLists
import P.Consequences.F.FinitePrimesOverCoordinateRelations

namespace ArithmeticCore.Effective.LogCotangent2

open ArithmeticCore ArithmeticCore.V ArithmeticCore.V.Vojta ArithmeticCore.EffectiveDiophantineBounds2 ArithmeticResults.LogCotangent2

theorem jump_iterate_step_bounded (i j : ℕ) (h : i < j := by norm_num) :
    IteratedLift 1 (ArithmeticCore.V.Vojta.jump2^[i] importedVojtaConst) (ArithmeticCore.V.Vojta.jump2^[j] importedVojtaConst) :=
  jump_iterate_lift_of_lt h

theorem base_step_bounded (j : ℕ) (h : 0 < j := by norm_num) : IteratedLift 1 importedVojtaConst
    (ArithmeticCore.V.Vojta.jump2^[j] importedVojtaConst) := by
  have := jump_iterate_step_bounded 0 j h
  rwa [Function.iterate_zero_apply] at this

theorem jump_iterate_property (i : ℕ) (h : 0 < i := by norm_num) : QuantitativeInputs
    (ArithmeticCore.V.Vojta.jump2^[i] importedVojtaConst) :=
  jump_vojta_holdsAbove _ fun b => by
    have := (base_step_bounded i h).2 b
    rwa [Function.iterate_one] at this

theorem jump_iterate_retraction (j : ℕ) (h : 3 < j) : BoundedIntegralApproximation
    (ArithmeticCore.V.Vojta.jump2^[j] importedVojtaConst) :=
  have exists_bounded_coeffs_det_ne_zero := bounded_specialisation_holds _ _ (jump_iterate_step_bounded 1 2)
  generic_coordinate_estimate_of_aux uses_steps_of_subgroup_condition integral_difference_transfer _ _
      (jump_iterate_step_bounded 3 j h) (jump_iterate_property 3) (algebraic_root_size_bound _ _
      (jump_iterate_step_bounded 1 3) (jump_iterate_property 1))
    (lift_growth_stabilizer_bound specialisation_diff_stabilizer uses_steps_of_subgroup_condition _ _
        (jump_iterate_step_bounded 2 3) (jump_iterate_property 2) exists_bounded_coeffs_det_ne_zero)
    (lift_bound_for_two_point_data _ _ (jump_iterate_step_bounded 2 3)
        (jump_iterate_property 2) exists_bounded_coeffs_det_ne_zero) (bounded_translates_of_specialisation _ _
        (jump_iterate_step_bounded 2 3) (jump_iterate_property 2) exists_bounded_coeffs_det_ne_zero)

theorem importedExplicitCosetListBound :
    importedCosetListWith (ArithmeticCore.V.Vojta.jump2^[6] importedVojtaConst) (growthValue
        (ArithmeticCore.V.Vojta.jump2^[6] importedVojtaConst)) :=
  bounded_coset_list_reduction _ _ _ (jump_iterate_step_bounded 4 5) (jump_iterate_step_bounded 5 6)
      (jump_iterate_property 4) (bounded_generic_lift_reduction _ _ (jump_iterate_step_bounded 4 5)
      (jump_iterate_property 4))
    (derive_generic_point_size_bound closed_subgroup_structure _ _ (jump_iterate_step_bounded 1 4).1
        (bounded_generic_lift_reduction _ _ (jump_iterate_step_bounded 1 4) (jump_iterate_property 1)))
    (bounded_data_of_derivation_field (derivation_field_of_no_exact_forms exact_log_form_combination_vanishes) _ _
        (jump_iterate_step_bounded 1 4) (jump_iterate_property 1))
    (lift_growth_stabilizer_bound specialisation_diff_stabilizer uses_steps_of_subgroup_condition _ _
        (jump_iterate_step_bounded 2 4) (jump_iterate_property 2) (bounded_specialisation_holds _ _
        (jump_iterate_step_bounded 1 2)))
    (jump_iterate_retraction 4 (by norm_num)) (valuative_chart_bound_holds _ _ (jump_iterate_step_bounded 1 4)
        (jump_iterate_property 1)) (exceptional_size_transfer_holds _ _ (jump_iterate_step_bounded 1 4)
        (jump_iterate_property 1))

theorem importedIteratedJumpProperties (i : ℕ) : Computable (ArithmeticCore.V.Vojta.jump2^[i] importedVojtaConst) ∧
    Computable₂ (growthValue (ArithmeticCore.V.Vojta.jump2^[i] importedVojtaConst)) :=
  open ArithmeticResults.GeneratedCotangent2 in
  ⟨computable_iterate_jump5 computable_amplify_growth ArithmeticCore.EffectiveDiophantineBounds2.vojta_bound_computable_and_effective.1 i,
    computable_degreeAdjustedGrowth (computable_iterate_jump5 computable_amplify_growth
        ArithmeticCore.EffectiveDiophantineBounds2.vojta_bound_computable_and_effective.1 i)⟩

end ArithmeticCore.Effective.LogCotangent2
