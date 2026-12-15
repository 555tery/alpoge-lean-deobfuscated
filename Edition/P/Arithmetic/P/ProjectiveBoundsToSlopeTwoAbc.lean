/- Reading edition
Derives the uniform projective bound from Taylor jet and trace dual frame hypotheses, then
obtains both parameterized and explicit slope two abc inequalities.
-/

import P.Arithmetic.P.ProjectiveBoundInputAssembly
import P.Arithmetic.E.ExplicitSlopeTwoGrowthBound
import P.NumberFields.W.WeightedPresentationInputVerification
import P.NumberFields.B.BoundedSlopeAndAuxiliaryEstimateAssemblyPart2
import P.NumberFields.T.TwoSidedFractionalIdealPlaceBounds
import P.NumberFields.W.WeightedFractionalIdealApproximation
import P.NumberFields.P.PrincipalIdealRemainderBound

namespace ArithmeticCore.Flat
open ArithmeticCore.NumberFields ArithmeticCore.NumberFields.SlopeEstimates

theorem projective_bound_of_taylor_and_frame (ring : ConstantTaylorJetClosure) (hPowerJet : DifferentPowerGivesConstantJet) (frame : divisibleTraceDualFrameExistence) : UniformProjectiveBound :=
  projective_bound_of_inputs ring hPowerJet frame
    (reduced_basis_of_gram_schmidt exists_projection_reduced_basis gram_schmidt_le_of_dual_minimum gramSchmidt_ratio_bound unitriangular_reduction_bound) bound_of_encoding_properties
    Bounded2.bounded_slope_input Bounded2.slope_one_ingredients

theorem slope_two_abc_of_projective_bound (prime_selection_bound_holds : UniformProjectiveBound) (h : ExplicitAbcInputs) (s : ExplicitAbc.AuxiliaryParameterEstimates) :
    sourceSlopeTwoWith ExplicitAbc.slopeTwoGrowth (NumberFields.ExplicitAbc.projectiveExponent 2) ∧ sourceSlopeTwoExplicit :=
  have named := ExplicitAbc.slope_two_of_inputs h s fractional_ideal_approximation small_ideal_element_of_approximation principal_ideal_approximation (B := projectiveBound 2) (by decide)
    fun a ha => prime_selection_bound_holds 2 a two_pos ha
  ⟨named, ExplicitAbc.source_slope_two_explicit_of_growth named⟩

end ArithmeticCore.Flat
