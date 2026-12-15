/- Reading edition
Instantiates the sharpness assembly structure by supplying each proven family property and
implication step as a concrete field value.
-/

import P.GeometricBounds.S.StageFamilyBasicFacts
import P.GeometricBounds.S.StageFamilyDiscriminantStep
import P.GeometricBounds.R.RootSeparationAndHeightLowerBounds
import P.GeometricBounds.P.PrimeSelectionBounds
import P.GeometricBounds.S.StageFamilyRootGaps
import P.GeometricBounds.S.SharpRootHeightFieldTransfer
import P.GeometricBounds.D.DegreeReindexingForPrimeSelection
import P.GeometricBounds.O.OddPolynomialDiscriminantGrowth
import P.GeometricBounds.S.ScaledIntegralRootDiscriminantBounds
import P.GeometricBounds.T.TwistedFamilyIntegralModel
import P.GeometricBounds.T.TwistedFamilyLargeRoot
import P.GeometricBounds.F.FirstSharpnessFromStageFamily
import P.GeometricBounds.R.RadicalFieldDiscriminantBound
import P.GeometricBounds.A.ApproximationViaReversedPolynomials

namespace ArithmeticCore.MilnorWood2.AbcCriteria

theorem slope_one_ingredients : AuxiliaryParameterEstimates where
  initialData7 := radical_field_discriminant_bound
  inputLeft := odd_polynomial_discriminant_growth
  inputMiddle := twisted_family_large_root
  inputRight := twisted_family_integral_model
  hBaseStep5 := discriminant_step
  hNextStep2 := root_gap_step
  hStepResult3 := root_height_bound_of_finite_places
  hOtherStep := prime_selection
  hCombinedStep3 := roots_height_sharp_of_prime_selection_bounds
  hFinalStep6 := assemble_sharp_root_height_over_field
  hIntermediate10 := assemble_scaled_integral_root_bounds
  hFirstConclusion := prime_selection_of_parametric_bounds
  hSecondConclusion := approximation_step

end ArithmeticCore.MilnorWood2.AbcCriteria
