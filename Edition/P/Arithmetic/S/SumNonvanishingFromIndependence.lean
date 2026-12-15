/- Reading edition
Combines isotropic triple results and fibrewise coefficient vanishing to turn sparse
quadratic character independence into SL2 sum nonvanishing, and hence into quadratic
character sum nonvanishing.
-/

module
public import P.Arithmetic.A.AnisotropicSl2SumNonvanishing
public import P.Arithmetic.C.CartanNormalizerColumnInjectivity
public import P.Arithmetic.C.CartanNormalizerLineFiber
public import P.Arithmetic.I.IsotropicVectorFamilyConstruction
public import P.Arithmetic.I.IsotropicTripleNonCoplanarity
public import P.Arithmetic.I.IsotropicConeFamilyIndependence
public import P.Arithmetic.S.ScaledVectorInjectivity
public import P.Arithmetic.F.FibrewiseCharacterSumVanishing
public import P.Arithmetic.C.CartanPhaseSumNonvanishing

@[expose] public section

namespace ArithmeticCore.ExtendedVars.RationalPlaces

open ArithmeticResults

theorem sl2_sum_nonvanishing_of_independence (h : SparseQuadraticCharacterIndependence) : ExistsNonvanishingPhaseSum :=
  phase_sum_nonvanishing_assembly cartan_normalizer_line_fiber_bound
    (isotropic_family_independence exists_isotropic_family isotropic_triple_not_coplanar)
    (scaled_vector_injective_from_first_column cartan_normalizer_first_column_injective) (fibre_coeff_vanish_of_independence h)

theorem sum_nonvanishing_of_independence : SumNonvanishingOfIndependence :=
  fun h => quadratic_sum_nonvanishing_of_sl2_sums (sl2_sum_nonvanishing_of_independence h)

end ArithmeticCore.ExtendedVars.RationalPlaces
