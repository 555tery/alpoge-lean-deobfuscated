/- Reading edition
Combines analytic growth estimates, period bounds, canonical height inequalities and basis
reduction to derive conditional elliptic L-series bounds and small spanning families.
-/

module
public import P.Consequences.E.EllipticLSeriesPeriodBoundStatements

@[expose] public section

namespace ArithmeticResults

open StatementData

theorem uniform_slash_cusp_decay_of_estimates (hReductionInput6 : StripParsevalFormula) (hTailContraction : CuspFormNormCosetDecompositionAndBound) (hDivisibility : SlashIntegralChangeOfVariables)
    (hCuspFormSize : peterssonNormBoundOfCoefficients) (hProj7 : AuxiliaryBoundsImplySlashCuspDecay) : UniformSlashCuspDecay :=
  hProj7 hReductionInput6 hTailContraction hDivisibility hCuspFormSize

theorem strip_bound_of_mellin_and_estimates (hModularInput : CuspFormMellinContinuation) (hReductionInput6 : StripParsevalFormula)
    (hTailContraction : CuspFormNormCosetDecompositionAndBound) (hDivisibility : SlashIntegralChangeOfVariables) (hCuspFormSize : peterssonNormBoundOfCoefficients) (hProj7 : AuxiliaryBoundsImplySlashCuspDecay)
    (hInv : ReciprocalGammaStripBound) (hHeight6 : MellinAndDecayImplyStripBound) : LSeriesVerticalStripBound :=
  hHeight6 hModularInput (uniform_slash_cusp_decay_of_estimates hReductionInput6 hTailContraction hDivisibility hCuspFormSize hProj7) hInv

theorem fricke_growth_of_mellin_and_divisors (hModularInput : CuspFormMellinContinuation) (hDiv : DivisorCountPowerBound)
    (hFricke : MellinDivisorBoundsImplyFrickeGrowth) : FrickeNearOneGrowthBound :=
  hFricke hModularInput hDiv

theorem derivative_bound_of_analytic_inputs (hModularInput : CuspFormMellinContinuation) (hReductionInput6 : StripParsevalFormula) (hTailContraction : CuspFormNormCosetDecompositionAndBound)
    (hDivisibility : SlashIntegralChangeOfVariables) (hCuspFormSize : peterssonNormBoundOfCoefficients) (hProj7 : AuxiliaryBoundsImplySlashCuspDecay) (hInv : ReciprocalGammaStripBound)
    (hHeight6 : MellinAndDecayImplyStripBound) (hCountInput5 : ZeroFreeNearOneGrowthBound) (hDiv : DivisorCountPowerBound)
    (hFricke : MellinDivisorBoundsImplyFrickeGrowth) (hCover21 : GrowthBoundsImplyDerivativeBound) : LSeriesDerivativeAtOneBound :=
  hCover21 (strip_bound_of_mellin_and_estimates hModularInput hReductionInput6 hTailContraction hDivisibility hCuspFormSize hProj7 hInv hHeight6) hCountInput5
    (fricke_growth_of_mellin_and_divisors hModularInput hDiv hFricke)

theorem central_identity_of_mellin_and_eichler (hModularInput : CuspFormMellinContinuation) (hEichlerPeriod : EichlerPeriodStatement)
    (hCurveAux : MellinEichlerImplyCentralIdentity) : CentralValueEichlerPeriodIdentity :=
  hCurveAux hModularInput hEichlerPeriod

theorem short_model_of_scale_and_convergence (hMin : MinimalModelCommonScaleBound) (hRank : CanonicalHeightConvergence) (hMinimal : ShortModelReductionOfScaleBound) :
    HeightPreservingShortModelReduction :=
  hMinimal hMin hRank

theorem regulator_bound_of_height_and_basis (hMin : MinimalModelCommonScaleBound) (hRank : CanonicalHeightConvergence)
    (hMinimal : ShortModelReductionOfScaleBound) (hLatticeInput : CanonicalHeightParallelogram) (hHeightLower : CanonicalHeightLowerBound2)
    (hMatrixScale2 : ReducedBasisProductBound) (hWeight3 : RegulatorLowerBoundOfBasisReduction) : RegulatorInvariantSizeLowerBound :=
  hWeight3 (short_model_of_scale_and_convergence hMin hRank hMinimal) hLatticeInput hHeightLower hMatrixScale2

theorem central_period_ratio_of_inputs (hIntegralScale : WeierstrassLFunction) (hConsequence3 : WeierstrassCoefficientBound)
    (hIter5 : primeTraceReductionBounds) (hConductorBound2 : weightedRadicalDividesLevel) (hPeriodMultiplier : logarithmicPeriodMultiplierBound) (hModularInput : CuspFormMellinContinuation)
    (hEichlerPeriod : EichlerPeriodStatement) (hPeriodAux3 : MellinEichlerImplyCentralIdentity) (hPrime2 : SmallPrimeNotDividingLevel)
    (hReductionInput6 : StripParsevalFormula) (hTailContraction : CuspFormNormCosetDecompositionAndBound) (hDivisibility : SlashIntegralChangeOfVariables) (hCuspFormSize : peterssonNormBoundOfCoefficients)
    (hProj7 : AuxiliaryBoundsImplySlashCuspDecay) (hInv : ReciprocalGammaStripBound) (hHeight6 : MellinAndDecayImplyStripBound)
    (hCountInput5 : ZeroFreeNearOneGrowthBound) (hDiv : DivisorCountPowerBound) (hFricke : MellinDivisorBoundsImplyFrickeGrowth)
    (hCover21 : GrowthBoundsImplyDerivativeBound) (hPeriodOfAbc : PeriodConductorLowerBounds) (hSumMul : CentralPeriodRatioBoundAssembly) :
    CentralPeriodRatioDivisorBound :=
  hSumMul hIntegralScale hConsequence3 hIter5 hConductorBound2 hPeriodMultiplier (central_identity_of_mellin_and_eichler hModularInput hEichlerPeriod hPeriodAux3) hPrime2
    (derivative_bound_of_analytic_inputs hModularInput hReductionInput6 hTailContraction hDivisibility hCuspFormSize hProj7 hInv hHeight6 hCountInput5 hDiv hFricke hCover21) hPeriodOfAbc

theorem derivative_regulator_bound_of_inputs (hIntegralScale : WeierstrassLFunction) (hConsequence3 : WeierstrassCoefficientBound)
    (hConductorBound2 : weightedRadicalDividesLevel) (hModularInput : CuspFormMellinContinuation) (hReductionInput6 : StripParsevalFormula) (hTailContraction : CuspFormNormCosetDecompositionAndBound)
    (hDivisibility : SlashIntegralChangeOfVariables) (hCuspFormSize : peterssonNormBoundOfCoefficients) (hProj7 : AuxiliaryBoundsImplySlashCuspDecay) (hInv : ReciprocalGammaStripBound)
    (hHeight6 : MellinAndDecayImplyStripBound) (hCountInput5 : ZeroFreeNearOneGrowthBound) (hDiv : DivisorCountPowerBound)
    (hFricke : MellinDivisorBoundsImplyFrickeGrowth) (hCover21 : GrowthBoundsImplyDerivativeBound) (hPeriodOfAbc : PeriodConductorLowerBounds)
    (hMin : MinimalModelCommonScaleBound) (hRank : CanonicalHeightConvergence) (hMinimal : ShortModelReductionOfScaleBound)
    (hTorsionCard : UniformTorsionCardBound) (hLatticeInput : CanonicalHeightParallelogram) (hHeightLower : CanonicalHeightLowerBound2)
    (hMatrixScale2 : ReducedBasisProductBound) (hWeight3 : RegulatorLowerBoundOfBasisReduction) (hGenHeight : DerivativeRegulatorBoundAssembly) : LDerivativePeriodRegulatorBound :=
  hGenHeight hIntegralScale hConsequence3 hConductorBound2
    (derivative_bound_of_analytic_inputs hModularInput hReductionInput6 hTailContraction hDivisibility hCuspFormSize hProj7 hInv hHeight6 hCountInput5 hDiv hFricke hCover21) hPeriodOfAbc
    (short_model_of_scale_and_convergence hMin hRank hMinimal) hTorsionCard
    (regulator_bound_of_height_and_basis hMin hRank hMinimal hLatticeInput hHeightLower hMatrixScale2 hWeight3)

theorem small_spanning_family_of_inputs (hIntegralScale : WeierstrassLFunction) (hConsequence3 : WeierstrassCoefficientBound)
    (hConductorBound2 : weightedRadicalDividesLevel) (hModularInput : CuspFormMellinContinuation) (hReductionInput6 : StripParsevalFormula) (hTailContraction : CuspFormNormCosetDecompositionAndBound)
    (hDivisibility : SlashIntegralChangeOfVariables) (hCuspFormSize : peterssonNormBoundOfCoefficients) (hProj7 : AuxiliaryBoundsImplySlashCuspDecay) (hInv : ReciprocalGammaStripBound)
    (hHeight6 : MellinAndDecayImplyStripBound) (hCountInput5 : ZeroFreeNearOneGrowthBound) (hDiv : DivisorCountPowerBound)
    (hFricke : MellinDivisorBoundsImplyFrickeGrowth) (hCover21 : GrowthBoundsImplyDerivativeBound) (hPeriodOfAbc : PeriodConductorLowerBounds)
    (hMin : MinimalModelCommonScaleBound) (hRank : CanonicalHeightConvergence) (hMinimal : ShortModelReductionOfScaleBound)
    (hTorsionCard : UniformTorsionCardBound) (hLatticeInput : CanonicalHeightParallelogram) (hHeightLower : CanonicalHeightLowerBound2)
    (hMatrixScale2 : ReducedBasisProductBound) (hWeight3 : RegulatorLowerBoundOfBasisReduction) (hGenHeight : DerivativeRegulatorBoundAssembly)
    (hRealization2 : RealPeriodLowerBound) (hRepr2 : SmallGeneratorsOfRegulatorBound) : SmallHeightSpanningFamilyBound :=
  hRepr2
    (derivative_regulator_bound_of_inputs hIntegralScale hConsequence3 hConductorBound2 hModularInput hReductionInput6 hTailContraction hDivisibility hCuspFormSize hProj7 hInv hHeight6 hCountInput5 hDiv
      hFricke hCover21 hPeriodOfAbc hMin hRank hMinimal hTorsionCard hLatticeInput hHeightLower hMatrixScale2 hWeight3 hGenHeight)
    hRealization2 (short_model_of_scale_and_convergence hMin hRank hMinimal) hLatticeInput hHeightLower hMatrixScale2

theorem abc_implies_elliptic_lseries_bounds2 (hIntegralScale : WeierstrassLFunction) (hConsequence3 : WeierstrassCoefficientBound)
    (hIter5 : primeTraceReductionBounds) (hConductorBound2 : weightedRadicalDividesLevel) (hPeriodMultiplier : logarithmicPeriodMultiplierBound) (hModularInput : CuspFormMellinContinuation)
    (hEichlerPeriod : EichlerPeriodStatement) (hPeriodAux3 : MellinEichlerImplyCentralIdentity) (hPrime2 : SmallPrimeNotDividingLevel)
    (hReductionInput6 : StripParsevalFormula) (hTailContraction : CuspFormNormCosetDecompositionAndBound) (hDivisibility : SlashIntegralChangeOfVariables) (hCuspFormSize : peterssonNormBoundOfCoefficients)
    (hProj7 : AuxiliaryBoundsImplySlashCuspDecay) (hInv : ReciprocalGammaStripBound) (hHeight6 : MellinAndDecayImplyStripBound)
    (hCountInput5 : ZeroFreeNearOneGrowthBound) (hDiv : DivisorCountPowerBound) (hFricke : MellinDivisorBoundsImplyFrickeGrowth)
    (hCover21 : GrowthBoundsImplyDerivativeBound) (hSumMul : CentralPeriodRatioBoundAssembly) (hMin : MinimalModelCommonScaleBound)
    (hRank : CanonicalHeightConvergence) (hMinimal : ShortModelReductionOfScaleBound) (hLatticeInput : CanonicalHeightParallelogram) (hMatrixScale2 : ReducedBasisProductBound)
    (hWeight3 : RegulatorLowerBoundOfBasisReduction) (hGenHeight : DerivativeRegulatorBoundAssembly) (hRealization2 : RealPeriodLowerBound)
    (hRepr2 : SmallGeneratorsOfRegulatorBound) (hPeriodOfAbc : ExplicitEstimateStatements → PeriodConductorLowerBounds) (hHeightLower : ExplicitEstimateStatements → CanonicalHeightLowerBound2)
    (hTorsionCard : ExplicitEstimateStatements → UniformTorsionCardBound) : AbcImpliesEllipticLSeriesBounds := fun habc ↦
  ⟨derivative_regulator_bound_of_inputs hIntegralScale hConsequence3 hConductorBound2 hModularInput hReductionInput6 hTailContraction hDivisibility hCuspFormSize hProj7 hInv hHeight6 hCountInput5 hDiv
      hFricke hCover21 (hPeriodOfAbc habc) hMin hRank hMinimal (hTorsionCard habc) hLatticeInput (hHeightLower habc) hMatrixScale2 hWeight3 hGenHeight,
    central_period_ratio_of_inputs hIntegralScale hConsequence3 hIter5 hConductorBound2 hPeriodMultiplier hModularInput hEichlerPeriod hPeriodAux3 hPrime2 hReductionInput6 hTailContraction
      hDivisibility hCuspFormSize hProj7 hInv hHeight6 hCountInput5 hDiv hFricke hCover21 (hPeriodOfAbc habc) hSumMul,
    small_spanning_family_of_inputs hIntegralScale hConsequence3 hConductorBound2 hModularInput hReductionInput6 hTailContraction hDivisibility hCuspFormSize hProj7 hInv hHeight6 hCountInput5
      hDiv hFricke hCover21 (hPeriodOfAbc habc) hMin hRank hMinimal (hTorsionCard habc) hLatticeInput (hHeightLower habc) hMatrixScale2 hWeight3 hGenHeight
      hRealization2 hRepr2,
    regulator_bound_of_height_and_basis hMin hRank hMinimal hLatticeInput (hHeightLower habc) hMatrixScale2 hWeight3⟩

theorem derivative_period_bound_of_inputs (hIntegralScale : WeierstrassLFunction) (hConsequence3 : WeierstrassCoefficientBound)
    (hModularInput : CuspFormMellinContinuation) (hReductionInput6 : StripParsevalFormula) (hTailContraction : CuspFormNormCosetDecompositionAndBound) (hDivisibility : SlashIntegralChangeOfVariables)
    (hCuspFormSize : peterssonNormBoundOfCoefficients) (hProj7 : AuxiliaryBoundsImplySlashCuspDecay) (hInv : ReciprocalGammaStripBound)
    (hHeight6 : MellinAndDecayImplyStripBound) (hCountInput5 : ZeroFreeNearOneGrowthBound) (hDiv : DivisorCountPowerBound)
    (hFricke : MellinDivisorBoundsImplyFrickeGrowth) (hCover21 : GrowthBoundsImplyDerivativeBound) (hRealization2 : RealPeriodLowerBound)
    (hLatticePeriod : LatticePeriodLowerBound) (hSize2 : LSeriesDerivativePeriodReduction) : LSeriesDerivativePeriodBound :=
  hSize2 hIntegralScale hConsequence3
    (derivative_bound_of_analytic_inputs hModularInput hReductionInput6 hTailContraction hDivisibility hCuspFormSize hProj7 hInv hHeight6 hCountInput5 hDiv hFricke hCover21) hRealization2
    hLatticePeriod

theorem reduced_basis_of_height_inputs (hMin : MinimalModelCommonScaleBound) (hRank : CanonicalHeightConvergence)
    (hMinimal : ShortModelReductionOfScaleBound) (hLatticeInput : CanonicalHeightParallelogram) (hHeightLower : CanonicalHeightLowerBound2)
    (hMatrixScale2 : ReducedBasisProductBound) (hRepr2 : ReducedBasisReduction) : ReducedMordellWeilBasisExists :=
  hRepr2 (short_model_of_scale_and_convergence hMin hRank hMinimal) hLatticeInput hHeightLower hMatrixScale2

end ArithmeticResults
