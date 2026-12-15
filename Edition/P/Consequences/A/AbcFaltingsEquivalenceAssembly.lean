/- Reading edition
Assembles period integrability, lattice, radical and invariant estimates into conditional
implications, culminating in the equivalence between abc and an integral Faltings height
conductor bound.
-/

module
public import P.Consequences.E.EllipticPeriodsAndHeightConductorBounds

@[expose] public section

namespace ArithmeticResults

open StatementData

theorem complex_period_lower_bound2 (hInt : ComplexPeriodIntegrability) (hImplies : ComplexLowerBoundOfIntegrability) : ComplexPeriodLowerBound :=
  hImplies hInt

theorem real_period_lower_bound (hInt : RealPeriodIntegrability) (hImplies : RealLowerBoundOfIntegrability) :
    RealPeriodLowerBound :=
  hImplies hInt

theorem lattice_period_lower_bound2 (hEisenstein : EvenEisensteinRecurrence) (hPeriodBound5 : PeriodBoundOfEisensteinRecurrence) :
    LatticePeriodLowerBound :=
  hPeriodBound5 hEisenstein

theorem period_covolume_lower_bound2 (hEisenstein : EvenEisensteinRecurrence) (hPeriodBound5 : PeriodBoundOfEisensteinRecurrence)
    (hPeriod9 : CovolumeBoundOfPeriodBound) : PeriodCovolumeLowerBound :=
  hPeriod9 (hPeriodBound5 hEisenstein)

theorem abc_implies_integral_curve_bounds2 (hPeriodIntegrability : ComplexPeriodIntegrability) (hComplexLower : ComplexLowerBoundOfIntegrability)
    (hBoundInput2 : RealPeriodIntegrability) (hBoundOfInput : RealLowerBoundOfIntegrability) (hEisenstein : EvenEisensteinRecurrence)
    (hPeriodBound5 : PeriodBoundOfEisensteinRecurrence) (hDiv : DivisorCountPowerBound) (hThird12 : AbcImpliesInvariantBound)
    (hIntegralCurve : IntegralBoundsOfInvariantBound) : AbcImpliesIntegralCurveBounds :=
  fun habc ↦ hIntegralCurve (hComplexLower hPeriodIntegrability) (hBoundOfInput hBoundInput2) (hPeriodBound5 hEisenstein) hDiv (hThird12 habc)

theorem faltings_height_upper_comparison (hPeriodIntegrability : ComplexPeriodIntegrability) (hComplexLower : ComplexLowerBoundOfIntegrability)
    (hComp : FaltingsComparisonOfPeriodLower) : FaltingsHeightUpperComparison :=
  hComp (hComplexLower hPeriodIntegrability)

theorem pointwise_abc_curve_height_bound (hLocalScale2 : LocalMinimalScaleBound) (hRadicalOrder : LocalScaleImpliesRadicalOrderBound)
    (hHeightComparisons3 : GlobalInvariantHeightComparisons) (hExceptionalJ2 : ExceptionalJDiscriminantBound) (codim_bound_aux : DiscriminantJLocalCorrectionBound)
    (hCurveHeight3 : CurveHeightBoundOfLocalEstimates) : PointwiseAbcCurveHeightBound :=
  hCurveHeight3 (hRadicalOrder hLocalScale2) hHeightComparisons3 hExceptionalJ2 codim_bound_aux

theorem uniform_abc_implies_curve_bounds (hPeriodIntegrability : ComplexPeriodIntegrability) (hComplexLower : ComplexLowerBoundOfIntegrability)
    (hComp : FaltingsComparisonOfPeriodLower) (hLocalScale2 : LocalMinimalScaleBound) (hRadicalOrder : LocalScaleImpliesRadicalOrderBound)
    (hHeightComparisons3 : GlobalInvariantHeightComparisons) (hExceptionalJ2 : ExceptionalJDiscriminantBound) (codim_bound_aux : DiscriminantJLocalCorrectionBound)
    (hCurveHeight3 : CurveHeightBoundOfLocalEstimates) (hIntegralCurve : UniformCurveBoundsOfComparisons) : UniformAbcImpliesCurveBounds :=
  (hIntegralCurve (pointwise_abc_curve_height_bound hLocalScale2 hRadicalOrder hHeightComparisons3 hExceptionalJ2 codim_bound_aux hCurveHeight3)
    (faltings_height_upper_comparison hPeriodIntegrability hComplexLower hComp)).1

theorem sharp_abc_implies_sharp_bounds (hPeriodIntegrability : ComplexPeriodIntegrability) (hComplexLower : ComplexLowerBoundOfIntegrability)
    (hComp : FaltingsComparisonOfPeriodLower) (hLocalScale2 : LocalMinimalScaleBound) (hRadicalOrder : LocalScaleImpliesRadicalOrderBound)
    (hHeightComparisons3 : GlobalInvariantHeightComparisons) (hExceptionalJ2 : ExceptionalJDiscriminantBound) (codim_bound_aux : DiscriminantJLocalCorrectionBound)
    (hCurveHeight3 : CurveHeightBoundOfLocalEstimates) (hIntegralCurve : UniformCurveBoundsOfComparisons) : SharpAbcImpliesSharpCurveBounds :=
  (hIntegralCurve (pointwise_abc_curve_height_bound hLocalScale2 hRadicalOrder hHeightComparisons3 hExceptionalJ2 codim_bound_aux hCurveHeight3)
    (faltings_height_upper_comparison hPeriodIntegrability hComplexLower hComp)).2

theorem explicit_abc_faltings_bound2 (hPeriodIntegrability : ComplexPeriodIntegrability) (hComplexLower : ComplexLowerBoundOfIntegrability)
    (hInt : AbcBoundImpliesGcdScaledBound) (hIntegralStep : GcdScaledAbcImpliesRadicalPowerBound) (hLocalScale2 : MinimalModelCommonScaleBound)
    (hRadicalPower : RadicalPowerImpliesInvariantPower) (hTop : ExplicitFaltingsOfInvariantEstimate) : ExplicitAbcFaltingsBound :=
  hTop (hComplexLower hPeriodIntegrability) fun ε K hε hε' hK h ↦
    hRadicalPower ε K hε hε' hK hLocalScale2 (hIntegralStep ε K hε hε' hK (hInt ε K h))

theorem integral_faltings_implies_abc (hPeriodIntegrability : ComplexPeriodIntegrability) (hComplexLower : ComplexLowerBoundOfIntegrability)
    (hComparisonInput2 : ComplexPeriodUpperBound) (hThird12 : InvariantBoundOfFaltingsBound) (hEstimate32 : AbcTripleMinimalCurveExists)
    (hConclude2 : AbcOfTripleCurveAndInvariantBound) : IntegralFaltingsBoundImpliesAbc :=
  fun h ↦ hConclude2 hEstimate32 (hThird12 (hComplexLower hPeriodIntegrability) hComparisonInput2 h)

theorem abc_iff_integral_faltings (hAbcToCurve : AbcImpliesIntegralCurveBounds) (hFricke : IntegralFaltingsBoundImpliesAbc) :
    ExplicitEstimateStatements ↔ IntegralFaltingsConductorBound :=
  ⟨fun h ↦ (hAbcToCurve h).1, hFricke⟩

theorem complex_period_eq_covolume (hBase69 : WeierstrassPFiberDescription) (hPeriod9 : PeriodCovolumeOfPFibers) :
    ComplexPeriodEqualsCovolume :=
  hPeriod9 hBase69

theorem disc_j_height_upper_comparison (hPeriodIntegrability : ComplexPeriodIntegrability) (hComplexLower : ComplexLowerBoundOfIntegrability)
    (hComparisonInput2 : ComplexPeriodUpperBound) (hComp : JHeightComparisonOfPeriodBounds) : DiscriminantJHeightUpperComparison :=
  hComp (hComplexLower hPeriodIntegrability) hComparisonInput2

end ArithmeticResults
