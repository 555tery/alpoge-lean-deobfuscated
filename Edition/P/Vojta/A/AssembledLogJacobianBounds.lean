/- Reading edition
Combines the valuation, derivation and determinant results to establish logarithmic
Jacobian specialization bounds, their pointwise formulation and finite dual derivation
existence.
-/

module
public import P.Vojta.L.LogJacobianBoundsForPoints
public import P.Vojta.D.DualDerivationsForTranscendenceBases
public import P.Vojta.D.DerivationsDeterminedByTranscendenceBases
public import P.Vojta.L.LocalLogarithmicDerivativeBounds
public import P.Vojta.N.NormalizationPreservingNonintegrality
public import P.Vojta.P.PrimeLocalizationDetectsNonintegrality
public import P.Vojta.S.SeparatingValuationsForLogDerivatives
public import P.Vojta.L.LogJacobianMinorRatioIntegrality
public import P.Vojta.N.NonvanishingLogJacobianMinors
public import P.Vojta.L.LogJacobianChangeOfDerivations
public import P.Vojta.A.AbsoluteValueBoundsForIntegralElements
public import P.Vojta.S.SpecializedLogJacobianMinorEstimates

@[expose] public section

namespace ArithmeticCore.V.LogJacobianBounds

theorem log_jacobian_specialization_bound : LogJacobianSpecializationBound :=
  assemble_log_jacobian_bounds dual_derivations_exist derivation_eq_zero_of_basis local_log_derivative_bound
      reduceSubspacePreservingImage exists_pole_valuation exists_nonzero_log_jacobian_minor integral_specialization_bound
    separating_log_valuation_of_local ratio_integral_of_separating_valuation log_jacobian_contraction specialization_bounds_of_minors

theorem finite_dual_derivations_exist : DualDerivationsExist := finite_dual_of_dual_derivations dual_derivations_exist

theorem log_jacobian_point_bound : ArithmeticCore.V.JacobianContractionBound :=
    point_bounds_of_specialization_bounds log_jacobian_specialization_bound

end ArithmeticCore.V.LogJacobianBounds
