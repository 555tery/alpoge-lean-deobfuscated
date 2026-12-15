/- Reading edition
Chains many hypothesized descent, valuation, determinant and reduction statements about
short Weierstrass curves to derive successive conditional conclusions on heights, counts,
torsion, integral points and minimal models.
-/

module
public import P.Consequences.D.DuplicationDeterminantHeightReduction
public import P.Consequences.S.ShortCurveNonsingularReductionCriteria
public import P.Consequences.C.CanonicalHeightBoundViaShortModels

@[expose] public section

namespace ArithmeticResults

theorem height_descent_assembly (hH : CanonicalHeightProperties3) (hF : DuplicationXRepFormula) (hC : DuplicationGcdDivisibility)
    (hA : DuplicationLogNormBound) (hI : DuplicationProductsIndependent) (hBoundD : IndependenceToNonzeroDeterminant)
    (hDLower : BadPrimeDeterminantDivisibility) (hN : NonsingularDuplicationGcdUnit) (hU : DuplicationDetUpperBoundReduction)
    (hL : DuplicationDetLowerBoundReduction) (hP : DeterminantHeightFromLocalBounds) : DeterminantHeightInequality :=
  assemble_determinant_height_bound hH hF hC hA hI hBoundD hDLower hN (determinant_height_reduction hU hL hP)

theorem reduction_properties_of_local (h0 : ShortNonsingularSubClosed) (h1 : ShortFactorialOfSubClosure)
    (h2 : ShortTwelveOfSubClosure) (hB : ReductionCriteriaOfShortCurve) :
    NonsingularReductionClosedUnderSub ∧ FactorialMultipleNonsingular ∧ TwelveMultipleNonsingular :=
  hB h0 (h1 h0) (h2 h0)

theorem point_count_assembly (hH : CanonicalHeightProperties3) (hF : DuplicationXRepFormula) (hC : DuplicationGcdDivisibility)
    (hA : DuplicationLogNormBound) (hI : DuplicationProductsIndependent) (hBoundD : IndependenceToNonzeroDeterminant)
    (hDLower : BadPrimeDeterminantDivisibility) (hN : NonsingularDuplicationGcdUnit) (hU : DuplicationDetUpperBoundReduction)
    (hL : DuplicationDetLowerBoundReduction) (hP : DeterminantHeightFromLocalBounds) (hComparison13 : CanonicalNaiveComparisonReduction)
    (h0 : ShortNonsingularSubClosed) (h1 : ShortFactorialOfSubClosure) (h2 : ShortTwelveOfSubClosure)
    (hB : ReductionCriteriaOfShortCurve) (hS : RadicalToBadPrimeLogSum) (hE : LargeCurveHeightReduction)
    (hEPrime : ExtendLargeCurveHeightBound) : RadicalToCanonicalHeightBound :=
  have hLoc := reduction_properties_of_local h0 h1 h2 hB
  assemble_radical_to_canonical_height hH (hComparison13 hH.1 hF hC hA)
    (height_descent_assembly hH hF hC hA hI hBoundD hDLower hN hU hL hP) hLoc.1 hLoc.2.1 hLoc.2.2 hS
    hE hEPrime

theorem discriminant_bound_assembly (hH : CanonicalHeightProperties3) (hF : DuplicationXRepFormula) (hC : DuplicationGcdDivisibility)
    (hA : DuplicationLogNormBound) (hI : DuplicationProductsIndependent) (hBoundD : IndependenceToNonzeroDeterminant)
    (hDLower : BadPrimeDeterminantDivisibility) (hN : NonsingularDuplicationGcdUnit) (hU : DuplicationDetUpperBoundReduction)
    (hL : DuplicationDetLowerBoundReduction) (hP : DeterminantHeightFromLocalBounds) (hComparison13 : CanonicalNaiveComparisonReduction)
    (h0 : ShortNonsingularSubClosed) (h1 : ShortFactorialOfSubClosure) (h2 : ShortTwelveOfSubClosure)
    (hB : ReductionCriteriaOfShortCurve) (hS : RadicalToBadPrimeLogSum) (hE : LargeCurveHeightReduction)
    (hEPrime : ExtendLargeCurveHeightBound) (hD : CurveToDiscriminantHeightBound) : RadicalToDiscriminantHeightBound :=
  radical_to_discriminant_height
    (point_count_assembly hH hF hC hA hI hBoundD hDLower hN hU hL hP hComparison13 h0 h1 h2 hB hS hE hEPrime) hD

theorem scaled_torsion_assembly (hH : CanonicalHeightProperties3) (hF : DuplicationXRepFormula) (hC : DuplicationGcdDivisibility)
    (hA : DuplicationLogNormBound) (hI : DuplicationProductsIndependent) (hBoundD : IndependenceToNonzeroDeterminant)
    (hDLower : BadPrimeDeterminantDivisibility) (hN : NonsingularDuplicationGcdUnit) (hU : DuplicationDetUpperBoundReduction)
    (hL : DuplicationDetLowerBoundReduction) (hP : DeterminantHeightFromLocalBounds) (hComparison13 : CanonicalNaiveComparisonReduction)
    (h0 : ShortNonsingularSubClosed) (h1 : ShortFactorialOfSubClosure) (h2 : ShortTwelveOfSubClosure)
    (hB : ReductionCriteriaOfShortCurve) (hS : RadicalToBadPrimeLogSum) (hT : PrimitiveTorsionOrderReduction)
    (hScale2 : ScalingPointEquivalence) (hReduced : PrimitiveScalingDecomposition2) (projectiveStar : PrimitiveToGeneralTorsionOrder) :
    RadicalToTorsionOrderBound :=
  have hLoc := reduction_properties_of_local h0 h1 h2 hB
  assemble_radical_to_torsion_order hH (hComparison13 hH.1 hF hC hA)
    (height_descent_assembly hH hF hC hA hI hBoundD hDLower hN hU hL hP) hLoc.1 hLoc.2.1 hLoc.2.2 hS
    hT hScale2 hReduced projectiveStar

theorem counted_torsion_assembly (hH : CanonicalHeightProperties3) (hF : DuplicationXRepFormula)
    (hC : DuplicationGcdDivisibility) (hA : DuplicationLogNormBound) (hI : DuplicationProductsIndependent)
        (hBoundD : IndependenceToNonzeroDeterminant)
    (hDLower : BadPrimeDeterminantDivisibility) (hN : NonsingularDuplicationGcdUnit) (hU : DuplicationDetUpperBoundReduction)
    (hL : DuplicationDetLowerBoundReduction) (hP : DeterminantHeightFromLocalBounds) (hComparison13 : CanonicalNaiveComparisonReduction)
    (h0 : ShortNonsingularSubClosed) (h1 : ShortFactorialOfSubClosure) (h2 : ShortTwelveOfSubClosure)
    (hB : ReductionCriteriaOfShortCurve) (hS : RadicalToBadPrimeLogSum) (hT : PrimitiveTorsionOrderReduction)
    (hScale2 : ScalingPointEquivalence) (hReduced : PrimitiveScalingDecomposition2) (projectiveStar : PrimitiveToGeneralTorsionOrder)
    (hCount4 : TorsionOrderToCardinality) : RadicalToTorsionCardBound :=
  radical_to_torsion_cardinality
    (scaled_torsion_assembly hH hF hC hA hI hBoundD hDLower hN hU hL hP hComparison13 h0 h1 h2 hB hS
      hT hScale2 hReduced projectiveStar) hF hCount4

theorem integral_point_assembly (hH : CanonicalHeightProperties3) (hF : DuplicationXRepFormula)
    (hC : DuplicationGcdDivisibility) (hA : DuplicationLogNormBound) (hI : DuplicationProductsIndependent)
        (hBoundD : IndependenceToNonzeroDeterminant)
    (hDLower : BadPrimeDeterminantDivisibility) (hN : NonsingularDuplicationGcdUnit) (hU : DuplicationDetUpperBoundReduction)
    (hL : DuplicationDetLowerBoundReduction) (hP : DeterminantHeightFromLocalBounds) (hComparison13 : CanonicalNaiveComparisonReduction)
    (h0 : ShortNonsingularSubClosed) (h1 : ShortFactorialOfSubClosure) (h2 : ShortTwelveOfSubClosure)
    (hB : ReductionCriteriaOfShortCurve) (hS : RadicalToBadPrimeLogSum) (hE : LargeCurveHeightReduction)
    (hEPrime : ExtendLargeCurveHeightBound) (hT : PrimitiveTorsionOrderReduction)
    (hScale2 : ScalingPointEquivalence) (hReduced : PrimitiveScalingDecomposition2) (projectiveStar : PrimitiveToGeneralTorsionOrder)
    (hCount4 : TorsionOrderToCardinality) (hInt : IntegralPointRankReduction) : RadicalAndHeightToIntegralCount :=
  assemble_integral_point_rank_bound hH (hComparison13 hH.1 hF hC hA)
    (point_count_assembly hH hF hC hA hI hBoundD hDLower hN hU hL hP hComparison13 h0 h1 h2 hB hS hE hEPrime)
    (counted_torsion_assembly hH hF hC hA hI hBoundD hDLower hN hU hL hP hComparison13 h0 h1 h2 hB hS
      hT hScale2 hReduced projectiveStar hCount4) hInt

theorem minimal_model_assembly (hH : CanonicalHeightProperties3) (hF : DuplicationXRepFormula)
    (hC : DuplicationGcdDivisibility) (hA : DuplicationLogNormBound) (hI : DuplicationProductsIndependent)
        (hBoundD : IndependenceToNonzeroDeterminant)
    (hDLower : BadPrimeDeterminantDivisibility) (hN : NonsingularDuplicationGcdUnit) (hU : DuplicationDetUpperBoundReduction)
    (hL : DuplicationDetLowerBoundReduction) (hP : DeterminantHeightFromLocalBounds) (hComparison13 : CanonicalNaiveComparisonReduction)
    (h0 : ShortNonsingularSubClosed) (h1 : ShortFactorialOfSubClosure) (h2 : ShortTwelveOfSubClosure)
    (hB : ReductionCriteriaOfShortCurve) (hS : RadicalToBadPrimeLogSum) (hE : LargeCurveHeightReduction)
    (hEPrime : ExtendLargeCurveHeightBound) (hSM : ShortModelComparisonFromInputs) (hM : MinimalModelCommonScaleBound)
    (hV : VariableChangeAffinePointEquivalence) (hCover3 : AffineLogHeightDifferenceBound)
    (hMin : CanonicalHeightBoundTransfer) : RadicalToMinimalCurveHeightBound :=
  radical_to_minimal_curve_height_bound
    (point_count_assembly hH hF hC hA hI hBoundD hDLower hN hU hL hP hComparison13 h0 h1 h2 hB hS hE hEPrime)
    hSM hM hV hH hCover3 hMin

end ArithmeticResults
