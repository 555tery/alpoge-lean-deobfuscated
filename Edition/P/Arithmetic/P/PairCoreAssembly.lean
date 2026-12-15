/- Reading edition
Combines all step propositions of the pair argument with curve, degree and positivity
hypotheses to derive the core statement.
-/

import P.Arithmetic.P.PairArgumentStepStatements

namespace ArithmeticCore.ValuedFunctionFields.Pair

theorem core_of_inputs2 (h1 : RatiosGenerateFieldOfCurveFacts) (h2 : GermUniquenessOfRatioGeneration) (h3 : DegreeReductionOfGermUniqueness) (h4 : DivisorFromSubspaceReduction) (h5 : RelativeHeightBoundsOfCurveFacts) (h6 : VanishingSubspaceReduction)
    (h7 : PencilPowerRankBoundOfCurveFacts) (hAuxBound : MixedPowerRankBoundOfPencilBound) (hGrowth : PowerGrowthReduction) (hAux2 : LocalPointDataOfCurveFacts) (g : AsymptoticRestrictionStatement) (h12 : MovingMomentBoundOfFieldFacts) (h13 : SubspaceDegreeEstimatesOfValuationFacts)
    (hFour : GradedTranslationSpaceOfValuationFacts) (hPowLe2 : PairNormReduction) (hSixteenLe : PairCovolumeReduction) (hNumericalBound : SignedSumReduction) (hPow18 : DualOfPairing) (hPow19 : ConjugateTransportReduction)
    (hPow20 : CoreOfAuxiliaryResults) (c : FunctionFieldInputs) (a : NormMeanDegreeAxioms) (b : MainResults) (p : DerivationLiftProperty) (s : HeightGrowthBounds) (n : Count2) : Core :=
  have pl := hPowLe2 a g (hFour a)
  have hgProfile := hSixteenLe a (h12 c a) (h13 a) (hFour a) pl
  hPow20 c a b s n (hGrowth c (h3 c (h2 c (h1 c))) (h4 c) (hAuxBound c (h5 c) (h6 c) (h7 c))) (hAux2 c) (h12 c a) (h13 a) (hFour a) hgProfile
    (hNumericalBound a g (h12 c a) (h13 a) (hFour a) pl hgProfile) (hPow18 c p) (hPow19 c a b g (h13 a) (hFour a) pl hgProfile)

end ArithmeticCore.ValuedFunctionFields.Pair
