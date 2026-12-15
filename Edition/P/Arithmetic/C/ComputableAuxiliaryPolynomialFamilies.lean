/- Reading edition
Assembles auxiliary polynomial families with explicit computable certificate depths and
elimination bounds for every q and records the specialization to q = 3.
-/

import P.Arithmetic.A.AuxiliaryFamilyFromMatrixAndElimination
import P.Arithmetic.M.MovingCoordinatesAsMatrixActionPart2
import P.Arithmetic.M.MovingDerivativeParameterExponentPart2
import P.Arithmetic.W.WittIndexWeightConversionPart2
import P.Arithmetic.R.RootConstraintsFromMatrixAuxiliariesPart2
import P.Arithmetic.D.DerivativeStabilityOfRootConstraintsPart2
import P.Arithmetic.E.ExactWeightRootConstraintExtractionPart2
import P.Arithmetic.B.BoundedRootAuxiliaryReduction
import P.Arithmetic.A.AuxiliaryParameterPowerInequalitiesPart2
import P.Arithmetic.P.PrimitiveRecursiveCertificateBounds
import P.Arithmetic.U.UniformPowerFourMassEstimate
import P.Arithmetic.W.WittMatrixAuxiliarySpecialization
import P.Arithmetic.W.WittDepthDescentAndFrobeniusLifts

namespace ArithmeticCore.Gadget.LocalCertificateExistence

theorem auxiliary_polynomial_family_exists (q : ℕ) : auxiliaryPolynomialFamilyExists q (rootAuxiliaryOffset q) (certificateDepth q) (certificateSizeBound q) :=
  auxiliary_family_exists_of_components2 (matrix_to_root_auxiliary_existence (exponent_bound_of_action_formula moving_coordinates_action_formula) index_weight_eq_slot_weight_div) (bounded_conclusion_of_root_stability root_constraint_derivative_stability exists_exact_weight_root_component)
    (fun q l => ArithmeticCore.E.LocalCertificateExistence.Induction2.matrix_auxiliary_of_mass_gap 2 q _ _ l
      (ArithmeticCore.E.LocalCertificateExistence.Induction2.uniform_power_four_mass_gap 2 (q + 1) (firstPowerExponent q) (secondPowerExponent q) (auxiliary_power_bounds2 q).1 (auxiliary_power_bounds2 q).2 l))
    (fun S N => ArithmeticCore.E.LocalCertificateExistence.Induction2.iterated_quadratic_frobenius_lift_bound S N) q

theorem computable_certificate_depth (q : ℕ) : Computable (certificateDepth q) := (computable_auxiliary_bounds q).1

theorem computable_parameter_elimination_bound (q : ℕ) : Computable (certificateSizeBound q) := (computable_auxiliary_bounds q).2

theorem computable_root_auxiliary_family_three :
    Computable (certificateDepth 3) ∧ Computable (certificateSizeBound 3) ∧ auxiliaryPolynomialFamilyExists 3 (rootAuxiliaryOffset 3) (certificateDepth 3) (certificateSizeBound 3) :=
  ⟨computable_certificate_depth 3, computable_parameter_elimination_bound 3, auxiliary_polynomial_family_exists 3⟩

end ArithmeticCore.Gadget.LocalCertificateExistence
