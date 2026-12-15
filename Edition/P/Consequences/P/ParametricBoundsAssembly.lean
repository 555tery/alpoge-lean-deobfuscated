/- Reading edition
Combines product, factor, elimination, prime counting, and base-case hypotheses to obtain
bounds in every dimension. It then chains these with discriminant, height, and separation
estimates into the main parametric statements.
-/

module
public import P.Consequences.E.EffectivePolynomialSieveStatements

@[expose] public section

namespace ArithmeticResults.PolynomialSieveBounds

theorem reduction_holds_all_dimensions (hProductSqBound : PolynomialProductSizeBound) (hHeightTransfer2 : PolynomialFactorSizeBound)
    (hNondeg : PairEliminationFromProductBound) (helim : FamilyEliminationFromPairBounds)
    (hPointSet : EffectivePolynomialZeroCounts) (hprimes : FiberSieveFromZeroCounts)
    (hbase : CommonPrimeSieveBase) (hStep17 : CommonPrimeStepFromElimination) :
    EffectiveCommonPrimeSieve := by
  intro n
  induction n with
  | zero => exact hbase
  | succ n ih => exact hStep17 (helim hProductSqBound hHeightTransfer2 (hNondeg hProductSqBound)) (hprimes hPointSet) n ih

theorem combine_reductions_to_main (heAux4 : EffectiveCommonPrimeSieve) (hProductSqBound : PolynomialProductSizeBound)
    (hHeightTransfer2 : PolynomialFactorSizeBound) (hUniformBound16 : ShiftValuationBoundFromIndex) (hRoot5 : EffectiveRootHeightBound2)
    (hdisc : EffectiveFieldDiscriminantBound) (hLatticeNorm : ShiftBoundFromValuationsAndHeights)
    (hCombine7 : GoodPrimeTailFromShiftBound) (hmid : MediumPrimeSquareCountBound) (hUniform2 : ArithmeticProgressionCountingBound)
    (hGrowthLin : RootValuationBoundOfPrimeSquareDvd) (hLiesOver : IrreducibleFactorWithRootAbovePrime)
        (hSeparable7 : ContentSplitFromFactorBound)
    (hsep : DerivativeBezoutFromProductBound) (hbase : LargeSquareTailBase) (hStep17 : SquareTailStepFromSieveBounds) :
    EffectiveSquareTailFromIndex := by
  intro C hC n
  induction n with
  | zero => exact hbase C
  | succ n ih =>
    exact hStep17 C heAux4
      (hCombine7 C hmid hUniform2 (hLatticeNorm C hGrowthLin hLiesOver (hUniformBound16 C hC) hRoot5 hdisc))
      (hSeparable7 hHeightTransfer2) (hsep hProductSqBound) n ih

theorem main_theorem_of_components2 (hProductSqBound : PolynomialProductSizeBound) (hHeightTransfer2 : PolynomialFactorSizeBound)
    (hNondeg : PairEliminationFromProductBound) (helim : FamilyEliminationFromPairBounds)
    (hPointSet : EffectivePolynomialZeroCounts) (hprimes : FiberSieveFromZeroCounts)
    (hbase : CommonPrimeSieveBase) (hStep17 : CommonPrimeStepFromElimination)
    (hUniformBound16 : ShiftValuationBoundFromIndex) (hRoot5 : EffectiveRootHeightBound2)
    (hdisc : EffectiveFieldDiscriminantBound) (hLatticeNorm : ShiftBoundFromValuationsAndHeights)
    (hCombine7 : GoodPrimeTailFromShiftBound) (hmid : MediumPrimeSquareCountBound) (hUniform2 : ArithmeticProgressionCountingBound)
    (hGrowthLin : RootValuationBoundOfPrimeSquareDvd) (hLiesOver : IrreducibleFactorWithRootAbovePrime)
        (hSeparable7 : ContentSplitFromFactorBound)
    (hsep : DerivativeBezoutFromProductBound) (hSepAux4 : LargeSquareTailBase)
    (hAux34 : SquareTailStepFromSieveBounds) (hAtOne : EulerProductErrorFromSquareTail)
    (hres : SiftedResidueBoxCardinality) (hper : PeriodicBoxCountingBound) (htop : EffectiveDensityFromSieveBounds) :
    BoxDensityFromEffectiveIndex :=
  htop hres hper hAtOne
    (combine_reductions_to_main
      (reduction_holds_all_dimensions hProductSqBound hHeightTransfer2 hNondeg helim hPointSet hprimes hbase hStep17)
      hProductSqBound hHeightTransfer2 hUniformBound16 hRoot5 hdisc hLatticeNorm hCombine7 hmid hUniform2
          hGrowthLin hLiesOver hSeparable7 hsep
      hSepAux4 hAux34)

end ArithmeticResults.PolynomialSieveBounds
