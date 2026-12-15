/- Reading edition
Combines isotropic family independence and vanishing of fibre coefficients to derive
quadratic sum nonvanishing from sparse quadratic character independence.
-/

module
public import P.Consequences.T.ThetaSeriesAndCyclotomicHeightEstimates
public import P.Arithmetic.F.FibrewiseCharacterSumVanishing
public import P.Arithmetic.C.CartanPhaseSumNonvanishing
public import P.Arithmetic.A.AnisotropicSl2SumNonvanishing
public import P.Arithmetic.I.IsotropicConeFamilyIndependence
public import P.Arithmetic.I.IsotropicTripleNonCoplanarity
public import P.Arithmetic.I.IsotropicVectorFamilyConstruction
public import P.Arithmetic.C.CartanNormalizerColumnInjectivity
public import P.Arithmetic.C.CartanNormalizerLineFiber
public import P.Arithmetic.S.ScaledVectorInjectivity

@[expose] public section

namespace ArithmeticResults

open ArithmeticCore.ExtendedVars.RationalPlaces

theorem sum_nonvanishing_of_independence2 : SumNonvanishingOfIndependence := fun hIndependence2 =>
  quadratic_sum_nonvanishing_of_sl2_sums <| phase_sum_nonvanishing_assembly cartan_normalizer_line_fiber_bound
    (isotropic_family_independence exists_isotropic_family isotropic_triple_not_coplanar)
    (scaled_vector_injective_from_first_column cartan_normalizer_first_column_injective)
        (fibre_coeff_vanish_of_independence hIndependence2)

end ArithmeticResults
