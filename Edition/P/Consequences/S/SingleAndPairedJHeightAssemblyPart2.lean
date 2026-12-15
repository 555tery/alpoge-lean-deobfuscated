/- Reading edition
Combines auxiliary data and truncated prime sum estimates for a single j-height and
defines a further implication incorporating paired j-height bounds.
-/

module
public import P.Consequences.T.TruncatedJPrimeBoundsFromHundred
public import P.Consequences.E.ExtendedPeriodWeightsAndCoefficientBounds
public import P.Consequences.P.PeriodMultipliersAndScalarGaloisActionPart2

@[expose] public section

namespace ArithmeticResults

theorem single_j_height_of_auxiliary_data (hInput21 : AuxiliaryFunctionExists) (hLift2 : PeriodCopiesToGoodApprox)
    (hPowEq2 : AuxiliaryDataImpliesJointConclusions) (hInvariant : AuxiliaryDataImpliesJPrimeSumBound) (hBetaPowLe2 :
        JHeightFromTruncatedPrimeSum)
    (hTop : CombineSingleJHeightEstimates) : LargeGaloisImageOfHeightRadicalBound :=
  have hL : LiftStatement := fun p _ t hp ht => by
    obtain ⟨N₀, m₀, c, F, h⟩ := hInput21 p t hp ht
    exact hLift2 p t N₀ m₀ c F hp ht h
  hTop hBetaPowLe2 (hInvariant hL) (hPowEq2 hL).1

def CombineSingleAndPairedJHeightBounds : Prop :=
  LargeGaloisImageOfHeightRadicalBound → TorsionPrimeFourthRootBound → PairedJPrimeSumBound → PairJHeightFromTruncatedPrimeSum →
    LargePrimeGaloisImageReduction → IsogenyOfBaseFieldLatticeMap → IsogenyOfHeightRadicalAndTorsion

end ArithmeticResults
