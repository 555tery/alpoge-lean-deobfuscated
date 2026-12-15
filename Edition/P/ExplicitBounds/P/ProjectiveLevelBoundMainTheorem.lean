/- Reading edition
Combines growth, prime selection, elimination and transfer hypotheses to obtain a
small-height relation for Laurent frames whenever the growth function dominates the
level-seven iterate pointwise.
-/

import P.ExplicitBounds.P.ProjectiveEstimateLevelAssembly
import P.ExplicitBounds.W.WittWeightForwardStep
import P.ExplicitBounds.G.GenericWittFrameVanishing
import P.ExplicitBounds.G.GenericWittFamiliesFromRootExtensions
import P.ExplicitBounds.U.UniformWittAuxiliaryPolynomialConstruction
import P.ExplicitBounds.S.StandardModelForwardGrowth
import P.ExplicitBounds.T.TranslatedWittCoefficientBounds
import P.ExplicitBounds.W.WittSectionFrobeniusLiftStep
import P.ExplicitBounds.L.LaurentCoordinateMonicPresentation
import P.ExplicitBounds.F.FamilyCoverProductForwardStep

namespace ArithBounds.ProjectiveEstimates.OrderedLevels
open ArithmeticCore ArithmeticCore.V ArithmeticCore.V.Vojta

theorem projective_level_bound_holds_above (additionLawsExistIff : GrowthProperties) (card_weightLevel_sqrt_growth :
    iterateShiftPowerBound)
    (hIngredients : ForwardStepInputs)
    (hAuxiliaryInput2 : PrimeSelectionReduction) (wide : primeSelectionToWittVanishing) (slope_one_ingredients :
        vanishingToExplicitIndependence)
    (hProductBound23 : LevelPropagation)
    (hDenomBound2 : independenceToDegreeOneHeight) (root : simpleRootWeightStep) (trace : simpleRootToWeightedRootSum)
    (hProjective2 : weightedRootSumToChartTransfer) (cover : degreeOneToGeneralHeight) (hReduction23 : EliminationReduction)
    (hPrimeBound7 : ArithmeticCore.AbcCriteria.UniformBound PrimeSelectionBound (PrimeBounds.enlargeGrowth
        PrimeBounds.explicitGrowth))
    (pass : numberFieldVanishingReduction IntegralCoordinateTransfer.transferBound)
    (clear : WittPerturbations.WittHomogenization) (elim : PolynomialElimination.Elimination) (lifts :
        EffectiveChain.auxiliaryHeightTransfer)
    (a : ℕ) : HoldsAbove (importedProjectiveLevelBound a 7) (laurentFrameHeightRelation a) :=
  holds_above_level_seven ⟨additionLawsExistIff, card_weightLevel_sqrt_growth, hIngredients, hAuxiliaryInput2,
      wide, slope_one_ingredients, hProductBound23, hDenomBound2, root,
    trace, hProjective2, cover, hReduction23, witt_weight_forward_step, frame_vanishing_of_generic_vanishing,
    exists_finite_generic_witt_cover, uniform_auxiliary_of_generic_models, standard_model_forward_bound, translated_witt_forward_bound,
    witt_section_family_step, bounded_laurent_presentation_exists, family_cover_product_step⟩
    hPrimeBound7 pass clear elim lifts a

end ArithBounds.ProjectiveEstimates.OrderedLevels
