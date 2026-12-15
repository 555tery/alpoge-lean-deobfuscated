/- Reading edition
Combines nonarchimedean addition estimates, duplication and base change results to derive
the truncated x addition law, a local torsion product dichotomy, and global valuation
bounds for p-torsion products.
-/

module
public import P.Consequences.T.TruncatedXAdditionLawAssembly
public import P.Consequences.M.MixedTruncatedXAdditionCase
public import P.Consequences.L.LocalBInvariantValuationEstimates
public import P.Consequences.N.NonarchimedeanPointEstimates
public import P.Consequences.N.NonarchimedeanSym2XValuationLaws
public import P.Consequences.L.LocalDuplicationAndTruncatedXProducts
public import P.Consequences.N.NegLogMinMaxIdentities
public import P.Consequences.P.PrimePeriodCircleNormRecurrence
public import P.Consequences.G.GeometricTorsionValuationDescent
public import P.Consequences.A.AdicAbsoluteValueOnAlgebraicClosure
public import P.Consequences.O.OddPrimeTorsionDuplicationProduct
public import P.Consequences.L.LocalModelsForTorsionProductBounds
public import P.Consequences.C.CyclicProductsUnderVariableChange
public import P.Consequences.W.WeierstrassVariableChangeEquivalence
public import P.Consequences.E.EllipticPointBaseChangeToAlgebraicClosure
public import P.Consequences.B.BaseChangeEquivariance

@[expose] public section

namespace ArithmeticResults



theorem nonarchimedean_truncatedX_addition_law : TruncatedXAdditionLaw :=
  truncatedX_addition_law (mixed_addition_of_x_root_bounds nonarchimedean_sym2x_valuation_law)
    (local_estimate_of_b_invariant_bounds nonarchimedean_sym2x_valuation_law) (nonarch_point_estimate nonarchimedean_sym2x_valuation_law)

theorem local_torsion_product_dichotomy2 : LocalTorsionProductDichotomy :=
  local_torsion_product_of_duplication nonarchimedean_truncatedX_addition_law (boundary_distance_log_bound
      prime_circle_recurrence_dichotomy)

theorem torsion_product_valuation_bounds2 : TorsionProductValuationBounds :=
  point_result_of_algebraic_base_change point_op_comm_baseChange_map
    (geometric_bounds_of_closed_field adic_absolute_value_extension discriminant_pow_le_torsion_product
      (torsion_product_bounds_of_local_models (cyclic_product_of_variable_change exists_variable_change_add_equiv)
        local_torsion_product_dichotomy2 discriminant_pow_le_torsion_product))

end ArithmeticResults
