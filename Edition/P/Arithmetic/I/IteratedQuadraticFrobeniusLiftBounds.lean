/- Reading edition
Proves monotonicity of the iterated quadratic bound and uses it to instantiate Frobenius
lift estimates and quantitative integer point transfers.
-/

import P.Arithmetic.T.ThetaHeightAuxiliaryInputs
import P.Arithmetic.Q.QuantitativeIntegerPointTransfers
import P.Arithmetic.W.WittDepthDescentAndFrobeniusLifts

namespace ArithmeticCore.UniformSelection.Height4
open ArithmeticCore.E.LocalCertificateExistence

theorem iterated_quadratic_step_mono {S N S' N' : ℕ} (hS : S ≤ S') (hN : N ≤ N') : iteratedQuadraticStep S N ≤ iteratedQuadraticStep S' N' :=
  (Function.monotone_iterate_of_id_le le_quadraticStep hS N).trans
    (Monotone.iterate (f := quadraticStep) (fun _ _ h => Nat.mul_le_mul (Nat.succ_le_succ h) h) S' hN)

theorem bounded_frobenius_lift_of_le (S N S' N' : ℕ) (hS : S ≤ S') (hN : N ≤ N') : IsSplitGadget.BoundedFrobeniusLiftInDerivativeIdeal S N (iteratedQuadraticStep S' N') := by
  intro p _ hp K _ _ _ ι _ _ dep Q γ h1 h2 h3 h4 h5
  obtain ⟨h, δ, a, b, c, d⟩ := ArithmeticCore.E.LocalCertificateExistence.Induction2.iterated_quadratic_frobenius_lift_bound S N p ((iterated_quadratic_step_mono hS hN).trans_lt hp) K ι dep Q γ h1 h2 h3 h4 h5
  exact ⟨h, δ, a, b, c.trans (iterated_quadratic_step_mono hS hN), d⟩

theorem vanishing_implies_uniform_bound : VanishingImpliesUniformBound (frobeniusLiftExponent iteratedQuadraticStep) (integerTransferSize iteratedQuadraticStep) :=
  integer_transfer_of_frobenius_lifts IsSplitGadget.relation_witt_polynomial_degree_bound IsSplitGadget.power_operator_weight_bound IsSplitGadget.split_gadget_statement IsSplitGadget.derivative_power_membership IsSplitGadget.homogeneous_multiplier_membership
    HasSmallRelation3.field_point_ext_of_base_change jump_iterate_property (Assembly4.modular_approx_of_independence bounded_lattice_basis) HasSmallRelation3.null_level_three_membership HasSmallRelation3.frobenius_lift_properties
    HasSmallRelation3.integral_coefficient_power_bound HasSmallRelation3.height_eval_bound2 bounded_frobenius_lift_of_le

theorem integer_to_rational_transfer_explicit : integerToRationalTransfer rationalTransferSize :=
  integer_to_rational_transfer jump_iterate_property HasSmallRelation3.degree_one_assembly HasSmallRelation3.homogenization_properties HasSmallRelation3.polynomialBound_rename_mul_monomial HasSmallRelation3.common_denominator_bound2 HasSmallRelation3.rounding_balance_identity HasSmallRelation3.prime_valuation_sum_scaling
    HasSmallRelation3.height_eval_bound2

end ArithmeticCore.UniformSelection.Height4
