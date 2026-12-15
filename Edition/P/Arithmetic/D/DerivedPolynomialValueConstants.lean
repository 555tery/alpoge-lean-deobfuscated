/- Reading edition
Combines uniform, sharp and polynomial value constants to derive several parameter bounds,
including specializations to degrees two and three and to the rational field.
-/

import P.Arithmetic.E.ExplicitPolynomialValueApplications
import P.Consequences.C.ComputableDerivedBoundCorollaries

namespace ArithmeticCore.Effective.DerivedPolynomialBounds

open ArithmeticResults ArithmeticResults.HomogeneousMap NumberField Module PolynomialValueApplications

def derivedConstant : ℕ → ℕ → ℕ → ℕ → ℕ := composedConstUniform polynomialTransferDenominator polynomialTransferConstant
    ExplicitConstantsForm2.abcVariantConstant

def sharpLevelConstant : ℕ → ℕ → ℕ → ℕ → ℕ := composedConstSharp polynomialTransferDenominator polynomialTransferConstant
    ExplicitConstantsForm2.importedSharpConstant

def combinedLevelConstant (e H d n : ℕ) : ℕ := derivedConstant e H d n + polynomialValueBound e H n

theorem uniform_second_derived_bound : UniformOrbitPrimeBounds (orbitPrimeThreshold derivedConstant) :=
  uniform_field_bounds_of_linear_discr joinedRays

theorem rational_second_derived_bound :
    IntegerOrbitPrimitivePrimeBound (orbitPrimeThreshold fun e H _ n => fieldPolynomialValueConstant 1 1 e H n) :=
  primitive_divisors_of_rat_height (by simpa only [finrank_self, Rat.numberField_discr,
      Int.natAbs_one] using field_polynomial_value_bound ℚ)

theorem sharp_quadratic_derived_bound : EventualConsecutiveSquares (polynomialRigidityBound sharpLevelConstant 2) :=
  square_rigidity_of_normalized_bound sharp_composed_bound

theorem sharp_first_derived_bound : MonicPowerfulValueObstruction (polynomialRigidityBound sharpLevelConstant) :=
  powerful_values_of_normalized_bound sharp_composed_bound

theorem sharp_first_derived_companion : MonicPowerValueRigidity (polynomialRigidityBound sharpLevelConstant) :=
  power_rigidity_of_normalized_bound sharp_composed_bound

theorem sharp_first_derived_consequence : SeparableSquareValueObstruction (polynomialRigidityBound sharpLevelConstant) :=
  separable_squares_of_normalized_bound sharp_composed_bound

theorem sharp_cubic_derived_bound : CubicSquareProgressionObstruction (polynomialRigidityBound sharpLevelConstant 3) :=
  cubic_progression_of_normalized_bound sharp_composed_bound

theorem polynomial_third_derived_bounds :
    LineDistancePropagation (twelveTermAbsSum fun e H _ n => polynomialValueBound e H n) ∧
      CircleDistancePropagation (twelveTermAbsSum fun e H _ n => polynomialValueBound e H n) :=
  line_circle_bounds_of_radical explicit_polynomial_value_bound

theorem uniform_third_derived_bound : DistancesBoundedOffLineOrCircle (twelveTermAbsSum derivedConstant) :=
  off_curve_distances_of_linear_discr joinedRays

theorem combined_third_derived_bounds :
    FewOutliersOrBoundedDistances (twelveTermAbsSum combinedLevelConstant) ∧ FewOutliersOrBoundedCardinality
        (twelveTermAbsSum combinedLevelConstant) ∧
      BoundedDegreeVanishingPolynomial (twelveTermAbsSum combinedLevelConstant) ∧
          UniformPorosityBound (twelveTermAbsSum combinedLevelConstant) :=
  plane_bounds_of_discr_and_radical joinedRays explicit_polynomial_value_bound

theorem scaled_sharp_parameter_bound : NonsquareValueObstruction fun r => (r + 1) * (polynomialRigidityBound sharpLevelConstant r + 1) :=
  nonsquare_values_of_normalized_bound sharp_composed_bound

theorem combined_level_bound_consequence : BoundedOutliersOrBoundedDistances (twelveTermAbsSum combinedLevelConstant) :=
  strong_plane_bound_of_discr_radical joinedRays explicit_polynomial_value_bound

end ArithmeticCore.Effective.DerivedPolynomialBounds
