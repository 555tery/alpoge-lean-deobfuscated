/- Reading edition
Combines integral bounds, lattice generators, minimal prime separation, transcendence
bases, pseudo-division and related algebraic inputs to show every integer polynomial
system has an accepted elimination certificate.
-/

module
public import P.AbelianHeights.P.PrimitiveElementChartCertificates

@[expose] public section

namespace ArithmeticCore.AbelianHeights2

theorem certificate_exists_of_algebra_inputs (hSetup24 : interpretationLemmas) (hEncoding4 : PolynomialEncodingCompleteness)
    (hsep : MinimalPrimePowerMultiplier) (hMinPrime : CharZeroMinimalPrimeExistence)
    (hPrimitive5 : IntegralLinearPrimitiveElement) (hdom : AlgebraicGeneratorPolynomialData)
    (hPrimeChart : PrimeChartFromGeneratorData) (hLinearCoeff2 : substitutionEliminationBound)
    (hInput10 : pseudoDivisionBound2) (hSaturation6 : ChartSaturationFromDivision)
    (hValidChart2 : ValidChartFromMinimalPrime) (hCertificate3 : CheckedCertificateFromValidChart)
    (hcomplete : ReductionFromCheckedCertificates) : checkCover_complete :=
  hcomplete hSetup24 hEncoding4
    (hCertificate3 hSetup24 hEncoding4 (hValidChart2 hsep hMinPrime (hPrimeChart hPrimitive5 hdom) (hSaturation6 hLinearCoeff2 hInput10)))

end ArithmeticCore.AbelianHeights2
