/- Reading edition
Combines arithmetic estimates and field hypotheses with four growth lifts to derive
generated cotangent conclusions, including a uniform height and conductor bound.
-/

module
public import P.Consequences.E.EffectiveEstimatesToNumeratorSupport
public import P.Consequences.E.EffectiveEstimatesToRestrictedHeight
public import P.Consequences.R.ReductionToBoundedCotangentData
public import P.Consequences.C.ComputableGrowthTransformations

@[expose] public section

namespace ArithmeticResults.GeneratedCotangent2

theorem effective_cotangent_of_four_lifts {G G' : ℕ → ℕ} (hIndexJ : ArithmeticCore.V.Vojta.IteratedLift 4 G G')
    (hL : ArithmeticCore.V.Vojta.HoldsAbove G ArithmeticCore.V.Vojta.Size2.BoxEstimates) (hGEstimate : ArithmeticCore.V.Vojta.Field.charZeroPolynomialStatement)
    (hELe6 : ArithmeticCore.V.Vojta.Field.JacobianStatement) (hTB : ArithmeticCore.V.Vojta.Field.CharZeroFieldReduction)
    (hPBound2 : ArithmeticCore.V.Vojta.HoldsAbove G ArithmeticCore.V.Vojta.Field.finiteFamilyBounds)
    (hRLeB2 : ArithmeticCore.V.Vojta.HoldsAbove G ArithmeticCore.V.Vojta.Field.LabelHeightStatement)
    (hF : ArithmeticCore.V.Vojta.TangentMinorHeightBound G (ArithmeticCore.V.Vojta.growthValue G)) :
    UniformNumeratorSupportHeightBound G' (ArithmeticCore.V.Vojta.growthValue G') :=
  effective_estimates_to_support_bound G G' hIndexJ hL hGEstimate hELe6 hTB hPBound2 hRLeB2 hF

theorem height_conductor_of_four_lifts {G G' : ℕ → ℕ} (hIndexJ : ArithmeticCore.V.Vojta.IteratedLift 4 G G')
    (hL : ArithmeticCore.V.Vojta.HoldsAbove G ArithmeticCore.V.Vojta.Size2.BoxEstimates) (hELe6 : ArithmeticCore.V.Vojta.Field.JacobianStatement)
    (hF : ArithmeticCore.V.Vojta.TangentMinorHeightBound G (ArithmeticCore.V.Vojta.growthValue G)) :
    UniformHeightConductorBound (ArithmeticCore.V.Vojta.growthValue G') :=
  restricted_height_bound_of_estimates G G' hIndexJ hL hELe6 hF

theorem cotangent_corollary_of_four_lifts {G G' : ℕ → ℕ} (hIndexJ : ArithmeticCore.V.Vojta.IteratedLift 4 G G')
    (hL : ArithmeticCore.V.Vojta.HoldsAbove G ArithmeticCore.V.Vojta.Size2.BoxEstimates) (hGEstimate : ArithmeticCore.V.Vojta.Field.charZeroPolynomialStatement)
    (hELe6 : ArithmeticCore.V.Vojta.Field.JacobianStatement) (hTB : ArithmeticCore.V.Vojta.Field.CharZeroFieldReduction)
    (hPBound2 : ArithmeticCore.V.Vojta.HoldsAbove G ArithmeticCore.V.Vojta.Field.finiteFamilyBounds)
    (hRLeB2 : ArithmeticCore.V.Vojta.HoldsAbove G ArithmeticCore.V.Vojta.Field.LabelHeightStatement)
    (hF : ArithmeticCore.V.Vojta.TangentMinorHeightBound G (ArithmeticCore.V.Vojta.growthValue G)) : HeightBoundOffDivisor :=
  height_off_divisor_of_support_bound _ _ (effective_cotangent_of_four_lifts hIndexJ hL hGEstimate hELe6 hTB hPBound2 hRLeB2 hF)

theorem height_corollary_of_four_lifts {G G' : ℕ → ℕ} (hIndexJ : ArithmeticCore.V.Vojta.IteratedLift 4 G G')
    (hL : ArithmeticCore.V.Vojta.HoldsAbove G ArithmeticCore.V.Vojta.Size2.BoxEstimates) (hELe6 : ArithmeticCore.V.Vojta.Field.JacobianStatement)
    (hF : ArithmeticCore.V.Vojta.TangentMinorHeightBound G (ArithmeticCore.V.Vojta.growthValue G)) : HeightBoundOutsideLocus :=
  height_outside_locus_of_conductor _ (height_conductor_of_four_lifts hIndexJ hL hELe6 hF)

end ArithmeticResults.GeneratedCotangent2
