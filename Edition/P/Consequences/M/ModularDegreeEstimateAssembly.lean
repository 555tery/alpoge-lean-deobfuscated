/- Reading edition
Combines cusp form integrals, modular translate counts, period multipliers and covolume
estimates to derive modular bounds under Szpiro or abc hypotheses.
-/

module
public import P.Consequences.C.CuspFormMassAndPeriodBounds
public import P.Consequences.M.ModularTranslateAndPeriodClassBounds

@[expose] public section

namespace ArithmeticResults

open StatementData

theorem strip_estimate_of_divisor_bound (hPeriodBound4 : StripParsevalFormula) (hDiv : DivisorCountPowerBound)
    (hRelation24 : StripInterpolationOfParseval) : CuspFormStripIntegralPowerBound :=
  hRelation24 hPeriodBound4 hDiv

theorem cusp_integral_of_strip_and_slash (hPeriodBound4 : StripParsevalFormula) (hDivisibility :
    SlashIntegralChangeOfVariables) (hTailContraction : TailContractionOfStripFormula) :
    CuspFormNormCosetDecompositionAndBound :=
  hTailContraction hPeriodBound4 hDivisibility

theorem cover_estimate_of_congruence_count (hDivisibility : SlashIntegralChangeOfVariables) (hDerivedCondition :
    ShortLatticeVectorsInResidueClass) (hEichler : StripBoundOfChangeOfVariables)
    (hUnfoldBound : ShortVectorBoundImpliesIntegralEstimate) : TruncatedMassStripBound :=
  hUnfoldBound hDerivedCondition (hEichler hDivisibility)

theorem cusp_size_level_power_bound (hDivisibility : SlashIntegralChangeOfVariables) (hPeriodBound4 :
    StripParsevalFormula) (hDiv : DivisorCountPowerBound)
    (hRelation24 : StripInterpolationOfParseval) (hTailContraction : TailContractionOfStripFormula) (hDerivedCondition :
        ShortLatticeVectorsInResidueClass) (hEichler : StripBoundOfChangeOfVariables)
    (hUnfoldBound : ShortVectorBoundImpliesIntegralEstimate) (hCuspFormSize : MassBoundOfStripEstimates) :
        peterssonNormBoundOfCoefficients :=
  hCuspFormSize (strip_estimate_of_divisor_bound hPeriodBound4 hDiv hRelation24)
      (cusp_integral_of_strip_and_slash hPeriodBound4 hDivisibility hTailContraction)
    (cover_estimate_of_congruence_count hDivisibility hDerivedCondition hEichler hUnfoldBound) hDiv

theorem fibre_degree_covolume_bound (hEichlerPeriod : EichlerPeriodStatement) (hDivisibility : SlashIntegralChangeOfVariables)
    (hPeriodBound4 : StripParsevalFormula) (hTailContraction : TailContractionOfStripFormula) (hAuxInput9 :
        MultiplicityOpennessOfEichler) (hEvalConv : MultiplicityBoundaryOfEichler)
    (hCases4 : HolomorphicFiberAreaFormula) (hCombined14 : LatticePeriodizationIntegralBounds) (hAnalyticRank :
        PeriodDegreeBoundOfAreaFormula) :
    fiberDegreeCovolumeBound :=
  hAnalyticRank hEichlerPeriod (hAuxInput9 hEichlerPeriod) (hEvalConv hEichlerPeriod) hCases4 hCombined14
      (cusp_integral_of_strip_and_slash hPeriodBound4 hDivisibility hTailContraction)

theorem fibre_bound_of_area_estimates (hEichlerPeriod : EichlerPeriodStatement) (hDivisibility : SlashIntegralChangeOfVariables)
    (hPeriodBound4 : StripParsevalFormula) (hTailContraction : TailContractionOfStripFormula) (hAuxInput9 :
        MultiplicityOpennessOfEichler) (hEvalConv : MultiplicityBoundaryOfEichler)
    (hCases4 : HolomorphicFiberAreaFormula) (hCombined14 : LatticePeriodizationIntegralBounds) (hAnalyticRank :
        PeriodDegreeBoundOfAreaFormula)
    (hModelEstimate2 : PeriodEstimateOfDegreeBound) : fiberDegreeCovolumeIdentity :=
  hModelEstimate2 hEichlerPeriod hCases4 hCombined14 (cusp_integral_of_strip_and_slash hPeriodBound4 hDivisibility hTailContraction)
    (fibre_degree_covolume_bound hEichlerPeriod hDivisibility hPeriodBound4 hTailContraction hAuxInput9 hEvalConv
        hCases4 hCombined14 hAnalyticRank)

theorem weighted_radical_dvd_level (hIter5 : primeTraceReductionBounds) (hDegree13 : PrimeLevelTraceInvariance)
    (hPrime2 : LevelDivisibilityOfTrace) (hRecInput : SquareDivisibilityOfTrace) (hConductorBound2 : LevelCriterionOfPrimeBounds) :
    weightedRadicalDividesLevel :=
  hConductorBound2 hIter5 (hPrime2 hDegree13) (hRecInput hDegree13 (hPrime2 hDegree13))

theorem gamma1_period_multiplier_le_sixty (hEichlerPeriod : EichlerPeriodStatement) (hIterPre :
    PrimePowerCosetPermutation) (hIter5 : primeTraceReductionBounds)
    (hMultiplier3 : PeriodReductionOfCosetPermutation) : boundedGammaZeroPeriodTransfer :=
  hMultiplier3 hEichlerPeriod hIterPre hIter5

theorem modular_translate_count_of_aux (hCircleBound : CircleBoundOfModularDomination) (hSeriesBound : IntegralSeriesRelationBound)
    (hPairing2 : EisensteinCountableZeros) (hBlockData : MeromorphicDiskEstimate) (hIndep27 : TranslateBoundOfPolynomialRelation)
    (hClassCount : ModularPowerSeriesIndependence) : ModularTranslateCountBound2 :=
  hClassCount hCircleBound hSeriesBound hPairing2 hBlockData hIndep27

theorem translate_estimate_of_count_bound (hClassCount : ModularTranslateCountBound2) (hOrbitBound2 : PairedModularOrbitBound) :
    PairedModularTranslateCountBound :=
  hOrbitBound2 hClassCount

theorem gamma1_estimate_of_eisenstein_data (hComp9 : RestrictedEisensteinIntegralQExp) (hSubdatum : GammaOneEisensteinCharacterization)
    (hLevel4 : EisensteinQuotientCriterion) : GammaOneSeparatingFunctionExists :=
  hLevel4 hComp9 hSubdatum

theorem period_class_count_of_modular_data (hClassCount : ModularTranslateCountBound2) (hOrbitBound2 : PairedModularOrbitBound)
    (hComp9 : RestrictedEisensteinIntegralQExp) (hSubdatum : GammaOneEisensteinCharacterization) (hLevel4 : EisensteinQuotientCriterion)
    (hErrorCard : GammaOneCosetLowerBound) (hWeighted6 : ReciprocalYTranslationProperties) (hPeriodInput4 :
        eichlerNegInverseYIntegralExpansion) (hEichlerPeriod : EichlerPeriodStatement)
    (hClassBound2 : PeriodClassCountOfTranslateBounds) : PeriodClassCountBound :=
  hClassBound2 (translate_estimate_of_count_bound hClassCount hOrbitBound2) (gamma1_estimate_of_eisenstein_data hComp9 hSubdatum hLevel4)
    hErrorCard hWeighted6 hPeriodInput4 hEichlerPeriod

theorem period_multiplier_of_class_count (hClassBound2 : PeriodClassCountBound) (hMultiplier3 : boundedGammaZeroPeriodTransfer)
    (hEichlerPeriod : EichlerPeriodStatement) (hPeriodMultiplier : PeriodModularSymbolBound) : logarithmicPeriodMultiplierBound :=
  hPeriodMultiplier hClassBound2 hMultiplier3 hEichlerPeriod

theorem modular_bound_of_szpiro_invariants (hIntegralScale : WeierstrassLFunction) (hConsequence3 : WeierstrassCoefficientBound)
    (hConductorBound2 : weightedRadicalDividesLevel) (hPeriodMultiplier : logarithmicPeriodMultiplierBound)
        (hAnalyticRank : fiberDegreeCovolumeBound)
    (hCuspFormSize : peterssonNormBoundOfCoefficients) (hCases4 : PeriodCovolumeLowerBound) (hSzpiroConsequence : SzpiroInvariantBound)
    (hNorm7 : InvariantSizeBoundOfJointEstimates) : modularDegreeUpperBound :=
  hNorm7 hIntegralScale hConsequence3 hConductorBound2 hPeriodMultiplier hAnalyticRank hCuspFormSize hCases4 hSzpiroConsequence

theorem modular_bound_of_abc_invariants (hIntegralScale : WeierstrassLFunction) (hConsequence3 : WeierstrassCoefficientBound)
    (hConductorBound2 : weightedRadicalDividesLevel) (hPeriodMultiplier : logarithmicPeriodMultiplierBound)
        (hAnalyticRank : fiberDegreeCovolumeBound)
    (hCuspFormSize : peterssonNormBoundOfCoefficients) (hCases4 : PeriodCovolumeLowerBound) (hSzpiroConsequence :
        AbcImpliesInvariantBound)
    (hNorm7 : InvariantSizeBoundOfJointEstimates) : modularDegreeBoundOfAbc :=
  fun habc ↦
    modular_bound_of_szpiro_invariants hIntegralScale hConsequence3 hConductorBound2 hPeriodMultiplier
        hAnalyticRank hCuspFormSize hCases4 (hSzpiroConsequence habc) hNorm7

end ArithmeticResults
