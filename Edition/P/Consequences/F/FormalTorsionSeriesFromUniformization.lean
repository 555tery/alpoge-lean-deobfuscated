/- Reading edition
Combines complex uniformization, analytic specialization of torsion coordinates and local
modular identities to establish the formal series condition over characteristic-zero
fields.
-/

module
public import P.Consequences.S.SpecialJPrimeNormSeriesReduction
public import P.Consequences.L.LocalJRelationDifferentialEquation
public import P.Consequences.L.LocalModularSeriesAndAnalyticDescent
public import P.Consequences.C.CountableFieldComplexEmbedding
public import P.Consequences.S.SpecialJLiftsUnderFieldEmbeddings
public import P.Consequences.E.EllipticFixedPointJDescent
public import P.Consequences.A.AnalyticTorsionCoordinates
public import P.Consequences.P.PolynomialCompositionSeriesUniqueness
public import P.Consequences.S.SpecialJTorsionAndModularReduction
public import P.Consequences.C.ContinuityOfTorsionWeierstrassValues
public import P.Consequences.S.ScaledPeriodEisensteinInvariants
public import P.Consequences.A.AnalyticSpecializationOfPrimeTorsion
public import P.Consequences.T.TorsionProductsAndLatticeDiscriminants
public import P.Consequences.T.TorsionProductsAndLargeImage
public import P.Consequences.W.WeierstrassPSurjectiveEvenFibers

@[expose] public section

namespace ArithmeticResults

private theorem torsion_series_of_analytic_inputs (hE : CountableCharZeroEmbedsInComplex)
    (hT : AdaptedLiftFromEmbedding) (hC : TorsionMultiplesAnalyticX)
    (hS : AnalyticTorsionFamilyExists) (hM : IsogenyUniformizationAtEllipticPoint) (hF : ModularJLocalExpansionAtFixedPoint)
    (hB : SeriesCompositionUniqueness) :
    TorsionExpansionIsAdaptedLift :=
  hT hE (special_j_prime_norm_series_reduction hC hS hM hF hB local_j_relation_gives_differential_eq_proof
      series_condition_of_analytic_solution)

private theorem torsion_series_of_uniformization (hS : AnalyticTorsionFamilyExists)
    (hG : ComplexUniformization3) (hL : normalizedTorsionCubicProduct) : TorsionExpansionIsAdaptedLift :=
  torsion_series_of_analytic_inputs countable_char_zero_embeds_complex
    special_j_lift_of_embedding analytic_torsion_multiple_x hS
    (special_j_prime_norm_reduction hG scaled_period_eisenstein_invariants hL continuousAt_torsion_weierstrassP)
    elliptic_fixed_point_j_descent inversion_series_unique

theorem formal_torsion_series_condition : TorsionExpansionIsAdaptedLift :=
  torsion_series_of_uniformization specialize_analytic_prime_torsion
    (uniformization_of_wp_fibers weierstrassP_surjective_and_fibers)
    (torsion_product (discriminant_product_of_wp_fibers weierstrassP_surjective_and_fibers)
      scaled_period_eisenstein_invariants)

end ArithmeticResults
