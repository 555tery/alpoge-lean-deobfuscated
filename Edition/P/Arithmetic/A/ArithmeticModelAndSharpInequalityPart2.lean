/- Reading edition
Assembles arithmetic model ingredients and a relation height bound, then derives the sharp
inequality for all degrees from a forward step and notes its definitional equivalence with
an alternative statement.
-/

import P.Vojta.P.ProjectiveLevelHypothesesAssemblyPart2
import P.Arithmetic.E.ExplicitTowerHeightBounds
import P.Arithmetic.L.LocalArithmeticUnitAssembly
import P.Arithmetic.R.RationalPlaceModelSelection
import P.Arithmetic.A.ArithmeticModelGateAssembly
import P.Arithmetic.S.SmallPolynomialClosure
import P.Arithmetic.I.IntegralSizeClosureProperties
import P.Arithmetic.C.ComplexSpecializationOfIntegralClosure
import P.Arithmetic.I.IntegralSizeOfMonicPolynomialRoots
import P.Arithmetic.L.LiftingSpecializedMonicRoots
import P.Arithmetic.C.CauchyCoefficientExtraction
import P.Arithmetic.M.MinimalPolynomialBoundsFromConjugates
import P.Arithmetic.D.DescentStateBoundMonotonicity
import P.AdditionalResults.E.ExplicitSharpHeightInequality

namespace ArithmeticCore.One
open ArithmeticCore.V ArithmeticCore.V.FourPointHypotheses ArithmeticCore.V.Vojta

theorem tangent_height_inputs_of_model (model : ColumnExchangeModelReduction) : TangentHeightInputs :=
  ⟨leading_minor_pivot_bounds, bordered_minor_linear_combination, gaussian_ray_approximation, generic_auxiliary_existence_of_inputs, model, tangent_height_auxiliary_reduction⟩

open ArithmeticCore.UniformSelection.PolyNorms in
theorem quantitative_matrix_descent_bound : BoundedRelationDescent QuantitativeMatrixDescent.relationHeightExponent := fun _ _ _ _ _ _ S hd hX hdb hrel =>
  QuantitativeMatrixDescent.height_bound_of_relation small_poly_closure log_house_properties2 specialization_exists root_size_bound polynomial_root_lifting
    (height_bound_of_comparison_and_height_laws log_house_properties2 (polynomial_bounds_of_complex_specialization specialization_exists)) (fun _ => le_rfl) S hd hX hdb hrel

theorem sharp_inequality_of_forward_step (step : ForwardStep) : StatementData.SharpInequalityAllDegrees2 := fun d n F _ _ hF x h0 h1 =>
  (tower_height_bound2 quantitative_matrix_descent_bound UniformSelection.PolyNorms.height_specialization_le UniformSelection.PolyNorms.sumProductMonotone
    step d n F hF x h0 h1).trans (add_le_add le_rfl (Nat.cast_le.2 (scaled_power_bound d n)))

theorem sharp_inequality_iff_restatement : StatementData.SharpInequalityAllDegrees2 ↔ StatementData.explicitTowerBound := Iff.rfl

end ArithmeticCore.One
