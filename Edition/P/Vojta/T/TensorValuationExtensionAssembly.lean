/- Reading edition
Combines auxiliary results to establish two valuation extension statements, including size
conditions on logarithmic derivative determinants associated with algebraically
independent tuples.
-/

module
public import P.Vojta.D.DualDerivationsForTranscendenceBases
public import P.Vojta.D.DerivationsDeterminedByTranscendenceBases
public import P.Vojta.S.SimpleRootLogDerivativeEstimate
public import P.Vojta.S.SeparatedRootCoefficientEstimates
public import P.Vojta.C.CriticalPointAtNearestRootDistance
public import P.Vojta.A.AlgebraicLogDerivativeControl
public import P.Vojta.S.SimpleExtensionLogDerivativeBounds
public import P.Vojta.A.AmbientTensorValuationExtension
public import P.Vojta.U.UltrafilterValuationConstruction
public import P.Vojta.D.DerivationLiftToAlgebraicClosure
public import P.Vojta.V.ValuationAdaptedLogJacobian
public import P.Vojta.J.JacobianLowerBoundFromValuations
public import P.Vojta.L.LogarithmicDeterminantExtension

@[expose] public section

namespace ArithmeticCore.V.TensorValuationExtension

theorem tensor_valuation_extension_results : UniformLogJacobianLowerBound ∧ UniformLogJacobianRatioBound :=
  uniform_log_jacobian_bounds LogJacobianBounds.dual_derivations_exist LogJacobianBounds.derivation_eq_zero_of_basis
      simple_root_log_derivative_bound separated_root_coeff_bound nearest_root_critical_point
    ultrafilter_valuation_limit derivation_lift_to_algebraic_closure derivationExtension_holds
        algebraic_control_from_root_bounds simple_extension_of_dual_derivations ambient_extension_of_local_steps
        jacobian_lower_bound_of_extension valuation_extension_of_lift_and_limit

end ArithmeticCore.V.TensorValuationExtension
