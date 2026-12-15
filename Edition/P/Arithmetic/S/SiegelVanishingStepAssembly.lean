/- Reading edition
Combines coordinate certificate extraction, common-zero height bounds from certificates,
and specialized root height estimates to prove the Siegel vanishing step for the effective
Nullstellensatz.
-/

module
public import P.Arithmetic.D.DistinguishedCoordinateAlternative
public import P.Arithmetic.C.CoordinateCertificatesByInduction
public import P.Arithmetic.S.SpecializedPolynomialRootHeight
public import P.Arithmetic.C.CommonZeroHeightBoundAssembly

@[expose] public section

namespace ArithmeticCore.ExtendedVars.PrimeDefects.MatchedGenerated.HeightGrowth

theorem siegel_vanishing_step : ArithmeticCore.HeightGrowth.ConstructibleImpliesSmallSolution :=
  fun hR => common_zero_height_of_certificates (coordinate_certificates_of_step (coordinate_alternative_of_certificate hR)) specialized_root_height_bound

end ArithmeticCore.ExtendedVars.PrimeDefects.MatchedGenerated.HeightGrowth
