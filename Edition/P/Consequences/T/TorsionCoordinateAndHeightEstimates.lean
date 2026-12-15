/- Reading edition
Combines local denominator and point separation estimates to control torsion
x-coordinates, then uses complex uniformization and period bounds to derive a torsion
height estimate.
-/

module
public import P.Consequences.T.TorsionValuationsAndInertiaReduction
public import P.Consequences.L.LocalDenominatorBoundEllipticPoints
public import P.Consequences.D.DiscriminantNormalizedPointSeparation
public import P.Consequences.T.TameInertiaCharacterOnUniformizers
public import P.Consequences.Q.QuotientCurveInvariantHeightBounds
public import P.Consequences.C.CyclicQuotientDiscriminantIdentity
public import P.Consequences.P.PeriodBoundsForTorsionCoordinates
public import P.Consequences.F.FinitePlaceTorsionCoordinateBound
public import P.Consequences.T.TorsionProductsAndLargeImage
public import P.Consequences.E.EllipticCurveArithmeticCorollaries
public import P.Consequences.W.WeierstrassPSurjectiveEvenFibers
public import P.Consequences.C.ComplexWeierstrassPeriodExistence

@[expose] public section

namespace ArithmeticResults

theorem torsion_x_fixed_of_local_bounds : InertiaActionOfDiscriminantOrder :=
  torsion_valuation_inertia_reduction local_denominator_bound local_affine_point_separation
    exists_tame_inertia_uniformizer_action

theorem torsion_height_le_j_height_add_log : TorsionInvariantHeightBound :=
  quotient_j_height_of_local_bounds
    (quotient_identity_of_lattice_product exists_complex_weierstrass_periods (uniformization_of_wp_fibers
        weierstrassP_surjective_and_fibers)
      (discriminant_product_of_wp_fibers weierstrassP_surjective_and_fibers))
    (infinite_x_bound_of_period_lower_bound exists_complex_weierstrass_periods
      (uniformization_of_wp_fibers weierstrassP_surjective_and_fibers) EllipticArithmetic.lattice_period_lower_bound)
    finite_place_torsion_x_bound

end ArithmeticResults
