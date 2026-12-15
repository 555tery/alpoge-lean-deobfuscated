/- Reading edition
Defines a reduction to submodule iteration and combines it with frame reductions, a
Wronskian criterion, and a selection reduction to establish the local statement.
-/

import P.Arithmetic.O.OcticFourTermFinitenessAssembly

namespace ArithmeticCore.ExistsOcticWithUniqueSingularRoot
open ArithmeticCore.PadicCubicGrowth

def SubmoduleIterationReduction : Prop := Choice → BoundaryValuationNonneg → BoxIntegrality → EquivalentValuationsAgree →
    CoreAttainsTopLevel → FlatApproximationBounds → FlatNormalizationSwapInvariant → ContractedFlatCase →
    SubmoduleIterationData

theorem local_of_frame_and_iteration_reductions (r : DyadicOcticApproximationBounds) (c : TranslationGivesChoice)
    (t : TranslationGivesSelection) (h1 : Hypotheses2 UniformTopDimension) (h2 : Hypotheses2 TopDominanceRigidity)
    (h3 : BoundaryValuationNonneg)
    (h4 : BoxIntegrality) (h5 : EquivalentValuationsAgree) (h6 : Hypotheses2 SegmentOutputsTransfer) (h7 :
        Hypotheses2 FullTransfersToFlat) (hMulLe33 : Hypotheses2 NonFullDichotomy) (hGrowth :
        Hypotheses2 CrossPairApproximationBound)
    (hAux2 : Hypotheses2 FlatApproximationBounds) (hPowLe2 : FlatNormalizationSwapInvariant) (hEleven :
        Hypotheses2 ContractedFlatCase) (hFour : Hypotheses2 SpecialPlaceSegmentExclusionAndFullBound) (g1 :
        TopLevelReduction) (g2 : SegmentOrFlatReduction)
    (reduce_last_normalized_ratio_eq_one : SubmoduleIterationReduction) (hComp11 :
        OcticMinorNonvanishingAndPlaceRegularity) (hGLe4 : SpecialPlaceExclusionReduction) : NoOcticSpecialPlace2 :=
  have c := c r
  have t := t r c
  have e := g1 t (h1 r c t) (h2 r c t) h3 h4 h5
  hGLe4 hComp11 (g2 c t h3 h4 h5 e (h6 r c t) (h7 r c t) (hMulLe33 r c t) (hGrowth r c t))
    (reduce_last_normalized_ratio_eq_one c h3 h4 h5 e (hAux2 r c t) hPowLe2 (hEleven r c t)) (hFour r c t)

end ArithmeticCore.ExistsOcticWithUniqueSingularRoot
