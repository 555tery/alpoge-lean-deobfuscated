/- Reading edition
Applies an explicit prime selection result to establish the prescribed quantitative bound
for nonzero Witt vanishing.
-/

import P.Auxiliary.C.ContinuousPlaceAndConeConstruction
import P.Arithmetic.G.GaussianModelAndFrameSpreadReduction
import P.NumberFields.W.WittReductionKernelAndUniqueness
import P.NumberFields.W.WittLiftOfUnramifiedResidueMap
import P.NumberFields.W.WittHomomorphismCountsFromLifting
import P.NumberFields.C.CompatibleFrobeniusConeReductions
import P.NumberFields.B.BoxEstimateAssembly
import P.NumberFields.C.CoreAuxiliaryEstimatesAndCombinations
import P.NumberFields.F.FrobeniusEstimatesFromCombinationSystems
import P.NumberFields.I.IntegralBasisHouseBounds
import P.NumberFields.A.AllDegreesFinalAssembly
import P.NumberFields.W.WeightedPresentationFromExtendedInputs
import P.NumberFields.B.BoundedSlopeAndAuxiliaryEstimateAssembly
import P.NumberFields.E.ExplicitAbcFromCubicRadicalBounds
import P.Arithmetic.P.ProjectiveHeightEstimateAssembly

namespace ArithmeticCore.UniformExplicitBoundsForm
open AuxiliaryTheory ArithmeticCore.NumberFields

theorem explicit_prime_selection_bound_holds : explicitPrimeSelectionBound := fun _ _ hn hb => ExplicitAbc.projective_estimate_of_slope (fun F _ _ T s m J hyp one hAux =>
  SlopeEstimates.Bounded2.almost_superadditive_of_inputs (exists_compatible_cone_input (G.bounded_plane_model_exists2.elim cone_input_of_imported_model)) SlopeEstimates.Bounded2.bounded_slope_component
    BoxEstimates.combined_bound_of_box_estimate
    (witt_hom_counting_bounds witt_reduction_properties exists_witt_lift_of_unramified) number_field_house_bound bound_of_encoding_properties (combination_to_frobenius_reduction AuxiliaryEstimates.combination_system_existence)
    SlopeEstimates.Bounded2.reductionAxioms_holds SlopeEstimates.Bounded2.slope_one_ingredients F T s m J hyp one (by rwa [SlopeEstimates.Bounded2.numberFieldHeightThreshold, add_comm])) hn hb

end ArithmeticCore.UniformExplicitBoundsForm
