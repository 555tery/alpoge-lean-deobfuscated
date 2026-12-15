/- Reading edition
Combines abc-type inequalities, cusp form coefficient and derivative bounds, period lower
bounds, and torsion height estimates into assembled curve size, height, and final main
statements.
-/

module
public import P.Consequences.E.ExplicitArithmeticCorollaryStatements

@[expose] public section

namespace ArithmeticResults

open StatementData Real

theorem one_le_of_natural_inequality_at {ε : ℝ} {K : ℕ} (h : AbcInequalityAt ε K) : (1 : ℝ) ≤ K := by
  rcases Nat.eq_zero_or_pos K with hK | hK
  · have h2 := h 1 1 2 one_pos one_pos (Nat.coprime_one_left 1) rfl
    rw [hK] at h2
    norm_num at h2
  · exact_mod_cast hK

theorem primitive_radical_power_bound_one_fiftieth (hInt : AbcBoundImpliesGcdScaledBound) (hApproxOf : GcdScaledAbcImpliesRadicalPowerBound) {K : ℕ → ℕ}
    (hK : ∀ n : ℕ, AbcInequalityAt (1 / ((n : ℝ) + 1)) (K n)) : PrimitiveRadicalPowerBound (1 / 50) (K 49) := by
  have hPowLe28 : AbcInequalityAt (1 / 50) (K 49) := by
    have := hK 49
    norm_num at this ⊢
    exact this
  exact hApproxOf _ _ (by norm_num) (by norm_num) (one_le_of_natural_inequality_at hPowLe28) (hInt _ _ hPowLe28)

theorem cusp_form_coefficient_bound_assembly (hDiv : ExplicitDivisorCountBound3) (hRelation24 : StripBoundOfDivisorCount)
    (hCuspFormSize : PeterssonBoundOfStripAndTail) (hPeriodBound4 : StripParsevalFormula) (hTailContraction : CuspFormNormCosetDecompositionAndBound)
    (hUnfoldBound : TruncatedMassStripBound) : PeterssonBoundWithConstant explicitPeterssonConstant :=
  hCuspFormSize _ _ (hRelation24 _ hPeriodBound4 hDiv) hTailContraction hUnfoldBound hDiv

theorem modular_degree_period_bound_assembly (hLP : ExplicitWeightTwelvePair) (hSumMul : TranslateCountOfLogInequalities)
    (hAuxiliary6 : SingleTranslateBoundOfDiskEstimates) (hPairing2 : PairedTranslateBoundOfSingle) (hSt : PeriodClassBoundOfPairedTranslates)
    (hMobAnalytic : PeriodMultiplierOfPeriodClassBound) (hSLeG : CircleBoundOfModularDomination) (hTop2 : IntegralSeriesRelationBound) (hCP : MeromorphicDiskEstimate)
    (hIntegrable2 : TranslateBoundOfPolynomialRelation) (hLevel4 : GammaOneSeparatingFunctionExists) (hErrorCard : GammaOneCosetLowerBound)
    (hWeighted6 : ReciprocalYTranslationProperties) (hPeriodInput4 : eichlerNegInverseYIntegralExpansion) (hE : EichlerPeriodStatement) (hMultiplier3 : boundedGammaZeroPeriodTransfer) :
    GammaZeroPeriodMultiplierBound explicitPeriodMultiplierConstant :=
  hMobAnalytic _ (hSt _ (hPairing2 _ (hAuxiliary6 weightTwelvePairConstant (by unfold weightTwelvePairConstant; norm_num) hSLeG hTop2 hLP hCP hIntegrable2
    hSumMul)) hLevel4 hErrorCard hWeighted6 hPeriodInput4 hE) hMultiplier3 hE

theorem modular_height_bound_assembly (hDLe2 : DegreeBoundOfPeriodsAndPetersson) (hPeriodMultiplier : GammaZeroPeriodMultiplierBound explicitPeriodMultiplierConstant)
    (hCuspFormSize : PeterssonBoundWithConstant explicitPeterssonConstant) (hIntegralScale : WeierstrassLFunction)
    (hCoeff : WeierstrassCoefficientBound) (hScoreBound : fiberDegreeCovolumeBound) (hCases4 : PeriodCovolumeLowerBound) :
    InvariantWeightedDegreeBound explicitDegreeBoundConstant :=
  hDLe2 _ _ hIntegralScale hCoeff hPeriodMultiplier hScoreBound hCuspFormSize hCases4

theorem curve_size_radical_assembly (hNorm7 : LevelDegreeBoundOfAuxiliaryBounds)
    (hPeriodMultiplier : GammaZeroPeriodMultiplierBound explicitPeriodMultiplierConstant) (hCuspFormSize : PeterssonBoundWithConstant explicitPeterssonConstant)
    (hInput48 : ∀ K : ℕ → ℕ, (∀ n : ℕ, AbcInequalityAt (1 / ((n : ℝ) + 1)) (K n)) →
      CurveSizeRadicalBound (sizeConstant2 K))
    (hIntegralScale : WeierstrassLFunction) (hCoeff : WeierstrassCoefficientBound) (hFormulaAux : weightedRadicalDividesLevel)
    (hScoreBound : fiberDegreeCovolumeBound) (hCases4 : PeriodCovolumeLowerBound) : NaturalAbcImpliesLevelDegreeBound := fun K hK =>
  hNorm7 _ _ _ hIntegralScale hCoeff hFormulaAux hPeriodMultiplier hScoreBound hCuspFormSize hCases4 (hInput48 K hK)

theorem derivative_coefficient_bound_assembly (hSectionsEq : InvGammaGrowthStatement) (hProj7 : CuspDecayStatement)
    (hStripGrowth2 : LFunctionGrowthStatement) (relativeDegreeError : NearOneBoundStatement) (hFricke : NearOneLevelStatement)
    (hCB : DerivativeBoundStatement) (hDiv : ExplicitDivisorCountBound3) (hCuspFormSize : PeterssonBoundWithConstant explicitPeterssonConstant)
    (hGrowth25 : CuspFormMellinContinuation) (hPeriodBound4 : StripParsevalFormula) (hTailContraction : CuspFormNormCosetDecompositionAndBound) (hStripEstimate : SlashIntegralChangeOfVariables) :
    DerivativeAtOneBound derivativeConstValue :=
  hCB _ _ _ (hStripGrowth2 _ _ hGrowth25 (hProj7 _ hPeriodBound4 hTailContraction hStripEstimate hCuspFormSize) hSectionsEq) relativeDegreeError
    (hFricke _ hGrowth25 hDiv hSectionsEq)

theorem period_lower_bound_assembly (hCS : PeriodDerivativeStatement) (hCB : DerivativeAtOneBound derivativeConstValue)
    (hIntegralScale : WeierstrassLFunction) (hCoeff : WeierstrassCoefficientBound) (hRealization2 : RealPeriodLowerBound)
    (hMinimal : LatticePeriodLowerBound) : PeriodDerivativeBound periodDerivativeConst :=
  hCS _ hIntegralScale hCoeff hCB hRealization2 hMinimal

theorem main_height_torsion_assembly (hSM : ShortModelComparisonFromScaleBound) (hSizeAux : RegulatorBoundFromHeightInputs)
    (hAEstimate : LevelDerivativeBoundFromInputs) (hNB : CentralNumeratorBoundFromInputs) (hGEstimate3 : LevelBasisBoundFromDerivativeBound)
    (hInvariant : SmallPrimeStatement) (hCB : DerivativeAtOneBound derivativeConstValue)
    (hPeriodMultiplier : GammaZeroPeriodMultiplierBound explicitPeriodMultiplierConstant)
    (hCurveAux : ∀ K : ℕ → ℕ, (∀ n : ℕ, AbcInequalityAt (1 / ((n : ℝ) + 1)) (K n)) → PeriodLowerBound (periodConstant K))
    (hHeightLower : ∀ K : ℕ, PrimitiveRadicalPowerBound (1 / 50) K → CanonicalHeightLowerBound (heightConstant K))
    (hTorsionCard : ∀ K : ℕ, PrimitiveRadicalPowerBound (1 / 50) K → TorsionCardBound (torsionCardConstant K))
    (hInt : AbcBoundImpliesGcdScaledBound) (hApproxOf : GcdScaledAbcImpliesRadicalPowerBound) (hScale2 : MinimalModelCommonScaleBound)
    (hColumns : CanonicalHeightConvergence) (hReductionInput6 : CanonicalHeightParallelogram) (hMatrixScale2 : ReducedBasisProductBound)
    (hIntegralScale : WeierstrassLFunction) (hCoeff : WeierstrassCoefficientBound) (hIter5 : primeTraceReductionBounds)
    (hFormulaAux : weightedRadicalDividesLevel) (hRestrict : CentralValueEichlerPeriodIdentity) (hRealization2 : RealPeriodLowerBound) :
    AbcImpliesLevelAndRegulatorBounds := by
  intro K hK
  have hS := primitive_radical_power_bound_one_fiftieth hInt hApproxOf hK
  have hMinimal := hSM hScale2 hColumns
  have hL : CanonicalHeightLowerBound (1 / (heightDenominator (K 49) : ℝ)) := hHeightLower _ hS
  have hWeight3 : InvariantLogPowerRegulatorBound (explicitRegulatorConstant K) := hSizeAux _ _ hMinimal hReductionInput6 hL hMatrixScale2
  have hA : LevelDerivativeRegulatorBound (explicitLevelDerivativeConstant K) :=
    hAEstimate _ _ _ _ _ hIntegralScale hCoeff hFormulaAux hCB (hCurveAux K hK) hMinimal (hTorsionCard _ hS) hWeight3
  exact ⟨hA, hNB _ _ _ _ hIntegralScale hCoeff hIter5 hFormulaAux hPeriodMultiplier hRestrict hInvariant hCB (hCurveAux K hK),
    hGEstimate3 _ _ _ hA hRealization2 hMinimal hReductionInput6 hL hMatrixScale2, hWeight3⟩

theorem alternate_height_torsion_assembly (hSM : ShortModelComparisonFromScaleBound) (hSizeAux : RegulatorBoundFromHeightInputs)
    (hSB : MixedRadicalLevelBoundsFromInputs) (hGBound4 : RegulatorBasisBoundFromHeightInputs)
    (hInvariant : SmallPrimeStatement) (hCB : DerivativeAtOneBound derivativeConstValue)
    (hPeriodMultiplier : GammaZeroPeriodMultiplierBound explicitPeriodMultiplierConstant)
    (hCurveAux : ∀ K : ℕ → ℕ, (∀ n : ℕ, AbcInequalityAt (1 / ((n : ℝ) + 1)) (K n)) → PeriodLowerBound (periodConstant K))
    (hHeightLower : ∀ K : ℕ, PrimitiveRadicalPowerBound (1 / 50) K → CanonicalHeightLowerBound (heightConstant K))
    (hTorsionCard : ∀ K : ℕ, PrimitiveRadicalPowerBound (1 / 50) K → TorsionCardBound (torsionCardConstant K))
    (hInt : AbcBoundImpliesGcdScaledBound) (hApproxOf : GcdScaledAbcImpliesRadicalPowerBound) (hScale2 : MinimalModelCommonScaleBound)
    (hColumns : CanonicalHeightConvergence) (hReductionInput6 : CanonicalHeightParallelogram) (hMatrixScale2 : ReducedBasisProductBound)
    (hIntegralScale : WeierstrassLFunction) (hCoeff : WeierstrassCoefficientBound) (hIter5 : primeTraceReductionBounds)
    (hFormulaAux : weightedRadicalDividesLevel) (hRestrict : CentralValueEichlerPeriodIdentity) : AbcImpliesMixedAndBasisBounds := by
  intro K hK
  have hS := primitive_radical_power_bound_one_fiftieth hInt hApproxOf hK
  have hMinimal := hSM hScale2 hColumns
  have hL : CanonicalHeightLowerBound (1 / (heightDenominator (K 49) : ℝ)) := hHeightLower _ hS
  have hWeight3 : InvariantLogPowerRegulatorBound (explicitRegulatorConstant K) := hSizeAux _ _ hMinimal hReductionInput6 hL hMatrixScale2
  exact ⟨hSB _ _ _ _ _ _ _ hIntegralScale hCoeff hIter5 hFormulaAux hPeriodMultiplier hRestrict hInvariant hCB (hCurveAux K hK) hMinimal
    (hTorsionCard _ hS) hWeight3, hGBound4 _ _ hMinimal hReductionInput6 hL hMatrixScale2⟩

theorem final_main_theorem_assembly (hCA : RadicalBoundsFromLevelAndModularity)
    (hMainReduction2 : NaturalAbcImpliesLevelDegreeBound) (hGenHeight : AbcImpliesLevelAndRegulatorBounds) (hPairFamilyNondeg : CompatiblePeriodPairExists)
    (hIntegralScale : WeierstrassLFunction) (hCoeffBound33 : MinimalLevelOfFrickeEigenform) (hFormulaAux : weightedRadicalDividesLevel)
    (hLevel4 : MinimalLevelDividesWeightedRadicalMul) : AbcModularityImpliesRadicalBounds := fun K hK hMod =>
  hCA _ _ hPairFamilyNondeg hIntegralScale hCoeffBound33 hFormulaAux hLevel4 (hMainReduction2 K hK) (hGenHeight K hK).1 hMod

end ArithmeticResults
