/- Reading edition
Combines auxiliary estimates, including a bound for sums and products of monic roots, to
establish the lifted algebraic arithmetic bound.
-/

module
public import P.Vojta.A.AlgebraicSizeClosedUnderSumProduct
public import P.Vojta.E.ElementaryAlgebraicSizeOperations
public import P.Vojta.S.ScaledMonicRelationFromAlgebraicSize
public import P.Vojta.C.CharacteristicPolynomialSizeBound
public import P.Vojta.C.CompanionMatricesForRootArithmetic
public import P.Vojta.A.AlgebraicSizeFromScaledMonicRelation

@[expose] public section

namespace ArithmeticCore.V.Vojta.Size2

theorem algebraic_arithmetic_bound_of_lift : ArithmeticBoundsOfLift :=
  algebraic_size_arithmetic_holds elementary_algebraic_size_bounds scaled_monic_relation_bound_holds
      characteristic_polynomial_bound_holds monic_root_add_mul_bound alg_of_size_from_scaled_monic_holds

end ArithmeticCore.V.Vojta.Size2
