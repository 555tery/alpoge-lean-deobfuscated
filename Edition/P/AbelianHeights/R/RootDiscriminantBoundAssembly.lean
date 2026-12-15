/- Reading edition
Combines local trace congruences, ideal contraction, exact prime orders, and bounds for
the different to establish a root discriminant estimate for Galois extensions.
-/

module
public import P.AbelianHeights.R.RootDiscriminantFromDifferentEstimates
public import P.AbelianHeights.L.LocalTraceCongruenceByPrimeStabilizer
public import P.AbelianHeights.T.TraceDivisibilityFromTheDifferent
public import P.AbelianHeights.C.ContractionOfExactPrimePowers
public import P.AbelianHeights.B.BaseElementsWithExactPrimeOrder
public import P.AbelianHeights.D.DifferentExponentViaLocalTrace
public import P.AbelianHeights.D.DifferentDivisibilityFromLocalExponents
public import P.AbelianHeights.L.LogDifferentBoundFromIdealNorms

@[expose] public section

namespace ArithmeticCore.AbelianHeights2

theorem root_discriminant_bound : rootDiscriminantBound :=
  root_discr_bound_of_local_estimates trace_congruence_local trace_divisible_of_different
    comap_pow_le_under_pow exists_local_uniformizer_elem different_exponent_bound different_dvd_of_exponent_bound
    log_different_bound_of_dvd

end ArithmeticCore.AbelianHeights2
