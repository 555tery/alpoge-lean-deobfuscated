/- Reading edition
Combines Taylor jet, trace dual frame, reduced basis, weighted presentation and bounded
slope hypotheses to establish the uniform projective bound.
-/

import P.Auxiliary.C.ContinuousPlaceAndConeConstruction
import P.Arithmetic.G.GaussianModelAndFrameSpreadReduction
import P.NumberFields.W.WittReductionKernelAndUniquenessPart2
import P.NumberFields.W.WittLiftOfUnramifiedResidueMapPart2
import P.NumberFields.W.WittHomomorphismCountsFromLiftingPart2
import P.NumberFields.C.CompatibleFrobeniusConeReductionsPart2
import P.NumberFields.B.BoxEstimateAssemblyPart2
import P.NumberFields.C.CoreAuxiliaryEstimatesAndCombinationsPart2
import P.NumberFields.F.FrobeniusEstimatesFromCombinationSystemsPart2
import P.NumberFields.A.AllDegreesFinalAssemblyPart2
import P.NumberFields.A.AlmostSuperadditivityAssemblyVariant
import P.Arithmetic.P.ProjectiveBoundFromSlopeGrowth

namespace ArithmeticCore.Flat
open AuxiliaryTheory ArithmeticCore.NumberFields ArithmeticCore.NumberFields.SlopeEstimates

theorem projective_bound_of_inputs (ring : ConstantTaylorJetClosure) (hPowerJet : DifferentPowerGivesConstantJet) (frame : divisibleTraceDualFrameExistence) (basis : LatticeBasisAndCoordinateBounds)
    (hWeighted9 : weightedPresentationStatement) (bounded_slope_input : Bounded2.SlopeInputs) (slope_one_ingredients : Bounded2.AuxiliaryParameterEstimates) : UniformProjectiveBound :=
  projective_bound_of_closure_and_slope ring fun F _ _ T s m J hyp one hIndexJ =>
    Bounded2.main_of_inputs2 (exists_compatible_cone_input (G.bounded_plane_model_exists2.elim cone_input_of_imported_model)) Bounded2.bounded_slope_component BoxEstimates.combined_bound_of_box_estimate
      (witt_hom_counting_bounds witt_reduction_properties exists_witt_lift_of_unramified) ring hPowerJet frame basis hWeighted9 (combination_to_frobenius_reduction AuxiliaryEstimates.combination_system_existence)
      bounded_slope_input slope_one_ingredients F T s m J hyp one (ExplicitAbc.imported_projective_level_bound_le_iff.1 hIndexJ)

end ArithmeticCore.Flat
