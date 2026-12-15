/- Reading edition
Combines growth, forward step inputs, elimination, lifting and size hypotheses to obtain a
bound involving the seventh imported projective level.
-/

import P.Vojta.P.ProjectiveEstimateAssemblyPart2
import P.Vojta.W.WittRootExpansionFromForwardStep
import P.Vojta.G.GenericWittVanishingSpecialization
import P.Vojta.G.GenericRootFactorFields
import P.Vojta.W.WittWeightBoundsForLaurentModels
import P.Vojta.S.StandardModelGrowthAssembly
import P.Vojta.W.WittTaylorExpansionForLaurentFrames
import P.Vojta.W.WeightedWittSectionsAndFrobeniusLifts
import P.Vojta.B.BoundedLaurentFramePresentation
import P.Vojta.H.HeightRelationFromModelDecomposition

namespace ArithmeticCore.V.FourPointHypotheses
open ArithmeticCore.V.Vojta ArithmeticCore.V.Vojta.TransferCertificate

theorem laurent_frame_height_relation_holds_above2 (additionLawsExistIff : GrowthIterationProperties) (card_weightLevel_sqrt_growth : IteratedBaseGrowthAddBound) (preliminary_hypotheses : ArithmeticBoundInputs)
    (discriminant3 : PrimeSelectionFromUniformBounds) (wide : UniformAuxiliaryVanishingReduction) (slope_one_ingredients : WeightedHomogeneousRelationReduction) (decomposition2 : DenominatorProductBound)
    (independence : DegreeOnePeriodReduction) (root : WeightedRootBoundOfForwardStep) (trace : WeightedSumFromRootBound)
    (three_step_transfer : LevelDescentFromWeightedSum) (cover : PeriodDegreeReduction) (elimination_bounds_of_lift : FrobeniusRepresentationFromElimination)
    (hBase47 : AbcCriteria.IsUniformBound PrimeSelectionBound (PrimeBounds.enlargeGrowth PrimeBounds.explicitGrowth)) (pass : numberFieldVanishingReduction importedBlockSize)
    (clear : WittConstruction.HomogeneousClearing) (elim : PolynomialElimination.Elimination) (lifts : PeriodTransferOfLevelDownwardClosure)
    (sizes : AuxiliaryTower.selectedPlaceHeightBound) (a : ℕ) : HoldsAbove (importedProjectiveLevelBound a 7) (LaurentFrameAuxiliaryBound a) :=
  laurent_frame_auxiliary_bound_of_inputs ⟨additionLawsExistIff, card_weightLevel_sqrt_growth, preliminary_hypotheses, discriminant3, wide, slope_one_ingredients, decomposition2, independence, root, trace, three_step_transfer,
    cover, elimination_bounds_of_lift, root_expansion_from_forward_step, generic_vanishing_transfer, finite_generic_realizations, generic_section_from_components,
    base_multiple_from_root_expansion, operators_from_witt_perturbations, section_expansion_step, bounded_monic_equation_step, height_relation_from_decomposition⟩
    hBase47 pass clear elim lifts sizes a

end ArithmeticCore.V.FourPointHypotheses
