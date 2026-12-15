/- Reading edition
Combines previously established results to extract a bounded algebraic relation for a
polynomial value at a regular point over the retained coordinates.
-/

module
public import P.Arithmetic.C.ComplementJacobianNonvanishing
public import P.Arithmetic.A.AdjugateJacobianDerivations
public import P.Arithmetic.V.VanishingOfLowestDegreeCoefficients
public import P.Arithmetic.B.BoundedMinimalSplitCoefficient
public import P.Arithmetic.S.SplitPolynomialEvaluation
public import P.Arithmetic.R.RootInverseBoundAssembly

public section

namespace ArithmeticCore.V.Vojta.Size2

theorem base_homogeneous_lift_extraction : AlgebraicSizeOfRegularRelation :=
  ArithmeticCore.ExtendedVars.CombinedExplicitBoundsForm.Size2.bounded_inverse_of_components ArithmeticCore.ExtendedVars.CombinedExplicitBoundsForm.Size2.complement_jacobian_det_ne_zero2
    ArithmeticCore.ExtendedVars.CombinedExplicitBoundsForm.Size2.scaled_jacobian_derivations ArithmeticCore.ExtendedVars.CombinedExplicitBoundsForm.Size2.differential_specialization_bound
    ArithmeticCore.ExtendedVars.CombinedExplicitBoundsForm.Size2.bounded_minimal_split_coefficient ArithmeticCore.ExtendedVars.CombinedExplicitBoundsForm.Size2.eval_split_polynomial

end ArithmeticCore.V.Vojta.Size2
