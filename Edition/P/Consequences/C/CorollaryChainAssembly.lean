/- Reading edition
Combines Bézout, root counting, middle-range, uniformity, and tail estimates into the
parametric bounds. Then derives the separable-polynomial count, the local-condition bound,
the density statement, and the final corollary in sequence.
-/

module
public import P.Consequences.P.ParametricPowerFreeCountingStatements

@[expose] public section

namespace ArithmeticResults.PolynomialSieveBounds

theorem assemble_parametric_bounds (hBezout : BoundedDerivativeBezout)
    (hroots : GoodPrimePowerRootCountBound) (hmid : MediumPrimeSquareCountBound) (hUniform2 : ArithmeticProgressionCountingBound)
    (hbounds : ShiftedProductSizeBound) (hsep : ShiftedProductSeparability)
    (hEstimate4 : ShiftedSquareBoundFromProductBounds) (hIntermediate11 : EulerTailFromBezoutAndRoots)
    (hErrorBound19 : FinitePrimeSieveCountBound) (htail : LargeSquareBoundFromShiftEstimates)
    (htop : PowerFreeCountFromSieveEstimates) : PowerFreeCountFromRadical :=
  htop (hIntermediate11 hBezout hroots) hErrorBound19 (htail hBezout hmid hUniform2 (hEstimate4 hbounds hsep))

theorem separable_count_of_bezout (hBezout : BoundedDerivativeBezout)
    (hroots : GoodPrimePowerRootCountBound) (hLow4 : DensityLowerBoundFromBezoutAndRoots) :
    PowerFreeDensityLowerBound :=
  hLow4 hBezout hroots

theorem local_bound_of_parametric (hLatticeNorm : PowerFreeCountFromRadical)
    (hLow4 : PowerFreeDensityLowerBound) (hGapLe : DyadicExistenceFromCountAndDensity) :
    DyadicExistenceFromRadical :=
  hGapLe hLatticeNorm hLow4

theorem squarefree_density_of_parametric (hLatticeNorm : PowerFreeCountFromRadical)
    (hVal2 : SquarefreeDensityOfX2) (hsq : SquarefreeCountFromPowerFreeCount) :
    SquarefreeCountFromRadical :=
  hsq hLatticeNorm hVal2

theorem final_corollary_of_density (hsq : SquarefreeCountFromRadical)
    (hBase4 : SquarefreeExistenceFromCount) : SquarefreeExistenceFromRadical :=
  hBase4 hsq

end ArithmeticResults.PolynomialSieveBounds
