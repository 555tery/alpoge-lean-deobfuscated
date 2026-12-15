/- Reading edition
Combines rational function degree identities, Frobenius kernel counts, bad reduction
formulas and formal point comparisons to derive a sequence of conditional results for
Weierstrass curves.
-/

module
public import P.Consequences.F.FormalWeierstrassLogsAndFrobeniusCriteria

@[expose] public section

namespace ArithmeticResults

open StatementData

theorem frobenius_growth_of_degree_identities (hReductionInput6 : RationalXDegreeParallelogram) (hSub : RationalMapDegreeComposition)
    (hRepr2 : FrobeniusActionRationalXRep) (hKW2 : SignedFrobeniusKernelCard) (hGrowth9 :
        DegreeCriteriaImplyGoodReduction) : GoodReductionTraceAndFrobenius :=
  hGrowth9 hReductionInput6 hSub hRepr2 hKW2

theorem frobenius_result_of_both_reductions (hReductionInput6 : RationalXDegreeParallelogram) (hSub : RationalMapDegreeComposition)
    (hRepr2 : FrobeniusActionRationalXRep) (hKW2 : SignedFrobeniusKernelCard) (hGrowth9 :
        DegreeCriteriaImplyGoodReduction) (hCountable : BadReductionTraceAndFrobenius)
    (hIter5 : ReductionCasesImplyTraceBounds) : primeTraceReductionBounds :=
  hIter5 (frobenius_growth_of_degree_identities hReductionInput6 hSub hRepr2 hKW2 hGrowth9) hCountable

theorem consequence_of_frobenius_result (hIter5 : primeTraceReductionBounds) (hConsequence3 : coefficientBoundOfPrimeTraceBounds) :
    WeierstrassCoefficientBound :=
  hConsequence3 hIter5

theorem formal_point_result_of_uniqueness (hUniqueness : FormalSecondCoordinateUnique) (hReduction9 :
    CoordinateUniquenessImpliesLogDiv) : FormalLogPrimeDivisibility :=
  hReduction9 hUniqueness

theorem formal_comparison_of_frobenius_data (hUniqueness : FormalSecondCoordinateUnique) (hFrobenius : FormalThirdIntersectionExists)
    (hAdd : FormalChordLogRelation) (hComparison2 : FormalPointEvaluationAndTranscendence) (hSumAux : EvaluatedChordTripleSumZero)
    (hReductionInput6 : RationalXDegreeParallelogram) (hSub : RationalMapDegreeComposition) (hRepr2 : FrobeniusActionRationalXRep)
    (hKW2 : SignedFrobeniusKernelCard) (hGrowth9 : DegreeCriteriaImplyGoodReduction) (hCountable :
        BadReductionTraceAndFrobenius) (hReduction9 : CoordinateUniquenessImpliesLogDiv)
    (hType : FrobeniusImpliesLogCongruences) : IntegralPointLogCongruences :=
  hType hFrobenius hAdd hComparison2 hSumAux (frobenius_growth_of_degree_identities hReductionInput6 hSub hRepr2 hKW2 hGrowth9) hCountable
    (formal_point_result_of_uniqueness hUniqueness hReduction9)

theorem formal_sum_result_of_comparison (hUniqueness : FormalSecondCoordinateUnique) (hFrobenius : FormalThirdIntersectionExists)
    (hAdd : FormalChordLogRelation) (hSpec9 : FormalLogUniquenessAndCoefficients) (hComparison2 : FormalPointEvaluationAndTranscendence)
    (hSumAux : EvaluatedChordTripleSumZero) (hReductionInput6 : RationalXDegreeParallelogram) (hSub : RationalMapDegreeComposition)
    (hRepr2 : FrobeniusActionRationalXRep) (hKW2 : SignedFrobeniusKernelCard) (hGrowth9 :
        DegreeCriteriaImplyGoodReduction) (hCountable : BadReductionTraceAndFrobenius)
    (hReduction9 : CoordinateUniquenessImpliesLogDiv) (hType : FrobeniusImpliesLogCongruences) (hPeriodInput4 :
        FormalLogReconstructionCriterion) : LogCongruencesGiveIntegralPoint :=
  hPeriodInput4 hUniqueness hSpec9
    (formal_comparison_of_frobenius_data hUniqueness hFrobenius hAdd hComparison2 hSumAux hReductionInput6
        hSub hRepr2 hKW2 hGrowth9 hCountable hReduction9
      hType)

theorem combine_formal_and_frobenius_results (hUniqueness : FormalSecondCoordinateUnique) (hFrobenius : FormalThirdIntersectionExists)
    (hAdd : FormalChordLogRelation) (hSpec9 : FormalLogUniquenessAndCoefficients) (hComparison2 : FormalPointEvaluationAndTranscendence)
    (hSumAux : EvaluatedChordTripleSumZero) (hReductionInput6 : RationalXDegreeParallelogram) (hSub : RationalMapDegreeComposition)
    (hRepr2 : FrobeniusActionRationalXRep) (hKW2 : SignedFrobeniusKernelCard) (hGrowth9 :
        DegreeCriteriaImplyGoodReduction) (hCountable : BadReductionTraceAndFrobenius)
    (hIter5 : ReductionCasesImplyTraceBounds) (hReduction9 : CoordinateUniquenessImpliesLogDiv) (hType :
        FrobeniusImpliesLogCongruences) (hPeriodInput4 : FormalLogReconstructionCriterion)
    (hIntegralScale : RecurrenceImpliesLogCongruences) (hAssume : AnalyticFormalPointRealization) (hConsequence3 :
        coefficientBoundOfPrimeTraceBounds)
    (hIntegral49 : FormalLogAndAnalyticAssembly) : eichlerNegInverseYIntegralExpansion :=
  hIntegral49
    (formal_sum_result_of_comparison hUniqueness hFrobenius hAdd hSpec9 hComparison2 hSumAux hReductionInput6
        hSub hRepr2 hKW2 hGrowth9 hCountable hReduction9
      hType hPeriodInput4)
    hIntegralScale hAssume hSpec9 hUniqueness
    (consequence_of_frobenius_result (frobenius_result_of_both_reductions hReductionInput6 hSub hRepr2 hKW2
        hGrowth9 hCountable hIter5) hConsequence3)

end ArithmeticResults
