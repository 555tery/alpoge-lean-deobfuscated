/- Reading edition
Derives explicit number field and polynomial value bounds from imported inequalities and
applies them to powerful values, factorial products and powers in arithmetic progressions.
-/

import P.Arithmetic.E.ExplicitTowerConstantsPrimitiveRecursive
import P.Arithmetic.T.TowerRadicalAndPowerFreeBounds
import P.Consequences.C.ComputableAbcConstantsForPolynomials
import P.Consequences.M.MultiplicityPowerfulValueHeightBound
import P.Consequences.E.EffectiveDiophantineApproximation
import P.Consequences.E.EffectiveBoundsForPowerfulValues
import P.Consequences.F.FivePowerfulTermsInArithmeticProgression
import P.Consequences.E.EqualGeometricSumsSolutionBounds
import P.Consequences.L.LargestPrimeFactorOfPolynomialValues
import P.Consequences.F.FactorialProductFinitenessBound
import P.Consequences.U.UniformProgressionPowerBounds
import P.Consequences.P.ParametricPowerFreeCorollaryAssembly

namespace ArithmeticCore.Effective.PolynomialValueApplications

open StatementData ArithmeticResults ArithmeticResults.PolynomialSieveBounds NumberField Module

def polynomialValueExponent : ℕ → ℕ → ℕ := PolynomialValues2.ExplicitInequalities2.uniformRadicalExponent
    ExplicitTowerInstances.ExplicitInequalities2.paramTowerBound

def polynomialValueBound (e H n : ℕ) : ℕ := (H + 2) ^ polynomialValueExponent e n

def polynomialValueBoundSucc (e H n : ℕ) : ℕ := polynomialValueBound e H n + 1

def fieldPolynomialValueConstant (d D : ℕ) : ℕ → ℕ → ℕ → ℕ :=
  composedConstField polynomialTransferDenominator polynomialTransferConstant fun n => ExplicitConstantsForm2.abcVariantConstant d n * D

theorem abc_bound_with_discriminant (F : Type) [Field F] [NumberField F] :
    NumberFieldHeightRadicalBound F fun n => ExplicitConstantsForm2.abcVariantConstant (finrank ℚ F) n * (discr F).natAbs := by
  intro n x hx0 hx1
  have hD : (0 : ℝ) < |(discr F : ℝ)| := abs_pos.2 (Int.cast_ne_zero.2 (discr_ne_zero F))
  have hlog : 1 + Real.log |(discr F : ℝ)| ≤ ((discr F).natAbs : ℝ) := by
    rw [Nat.cast_natAbs, Int.cast_abs]
    linarith [Real.log_le_sub_one_of_pos hD]
  refine (ExplicitConstantsForm2.abc_variant_holds _ n F rfl x hx0 hx1).trans ?_
  rw [Nat.cast_mul]
  gcongr

theorem joinedRays : LinearDiscriminantPolynomialBound (composedConstUniform polynomialTransferDenominator
    polynomialTransferConstant ExplicitConstantsForm2.abcVariantConstant) :=
  linear_disc_poly_bound_of_abc ExplicitConstantsForm2.abc_variant_holds

theorem sharp_composed_bound :
    NormalizedDiscriminantPolyBound (composedConstSharp polynomialTransferDenominator polynomialTransferConstant
        ExplicitConstantsForm2.importedSharpConstant) :=
  normalized_disc_poly_bound_of_sharp ExplicitConstantsForm2.sharp_inequality_holds

theorem field_polynomial_value_bound (F : Type) [Field F] [NumberField F] :
    FixedFieldPolynomialHeightBound F (fieldPolynomialValueConstant (finrank ℚ F) (discr F).natAbs) :=
  field_poly_height_bound F (abc_bound_with_discriminant F)

theorem field_degree_adjusted_bound (F : Type) [Field F] [NumberField F] :
    multiplicityHeightBound F (heightBoundConst (fieldPolynomialValueConstant (finrank ℚ F) (discr F).natAbs) (finrank ℚ F)) :=
  multiplicity_height_bound F (field_polynomial_value_bound F)

theorem explicit_polynomial_value_bound : HomogeneousRadicalWithDenominator polynomialValueBound :=
  fun f hf H n hH a b hab hNonzero => by
    rw [polynomialValueBound, Nat.cast_pow]
    exact PolynomialValues2.ExplicitInequalities2.tower_binary_form_radical_bound _ n f hf rfl (H + 2) (Nat.le_add_left 2 H)
      (fun i => (hH i).trans (Int.ofNat_le.2 (Nat.le_add_right H 2))) a b hab hNonzero

theorem polynomial_value_bound_succ : HomogeneousRadicalBound polynomialValueBoundSucc :=
  homogeneous_bound_of_den_radical explicit_polynomial_value_bound

theorem polynomial_value_bound_consequence : IntegerEvaluationRadicalBound polynomialValueBound :=
  integer_bound_of_den_radical explicit_polynomial_value_bound

theorem largestPrimeFactor :
    LogLargestPrimeFactorBound (largePrimeThreshold polynomialValueBound) :=
  logLargestPrime_bound_of_radical polynomial_value_bound_consequence

theorem explicit_powerful_value_bound : PowerfulValueArgumentBound (powerfulValueBound polynomialValueBound) :=
  powerful_value_bound_of_aux polynomial_value_bound_consequence

theorem derived_polynomial_value_estimate :
    PowerfulProgressionBound (powerfulProgressionConst polynomialValueBound) :=
  powerful_progression_bound_of_radical explicit_polynomial_value_bound

theorem companion_polynomial_value_estimate : EffectiveIrrationalityMeasure (approxConst polynomialValueBound) :=
  effective_measure_of_aux explicit_polynomial_value_bound

theorem natural_and_powerful_value_bound :
    GeometricSumSolutionBound (geometricSumBoundConst ExplicitConstantsForm2.importedIntegerConstant
        (powerfulValueBound polynomialValueBound)) :=
  geometric_sum_solution_bound ExplicitConstantsForm2.natural_inequality_holds explicit_powerful_value_bound

theorem factorial_product_index_bound {n : ℕ} {l : List ℕ} (hl : ∀ a ∈ l, 2 ≤ a ∧ a + 2 ≤ n)
    (hProductSqBound : (l.map Nat.factorial).prod = n.factorial) :
    n < factorialProductBound (polynomialValueBound 2 2 1) (polynomialValueBound 100 (Nat.factorial 100) 1) :=
  lt_factorial_product_bound polynomial_value_bound_consequence hl hProductSqBound

theorem progression_power_parameters_bound {n d k y l : ℕ} (h : IsPerfectPowerProgression n d k y l) (hkLeLam : 5 ≤ k ∨ (k = 4 ∧ 3 ≤ l)) :
    n ≤ progressionPowerBound polynomialValueBoundSucc ∧ d ≤ progressionPowerBound polynomialValueBoundSucc ∧
        k ≤ progressionPowerBound polynomialValueBoundSucc ∧
      y ≤ progressionPowerBound polynomialValueBoundSucc ∧ l ≤ progressionPowerBound polynomialValueBoundSucc :=
  progression_power_parameters_le polynomial_value_bound_succ h hkLeLam

theorem polynomial_value_parameter_bound :
    PowerFreeIntervalCountBound (powerFreeIntervalThreshold polynomialValueBound) :=
  power_free_count_from_radical _ polynomial_value_bound_consequence

theorem companion_parameter_bound :
    PowerFreeDyadicExistence (powerFreeExistenceThreshold polynomialValueBound) :=
  dyadic_power_free_from_radical _ polynomial_value_bound_consequence

theorem fourth_parametric_bound :
    SquarefreeIntervalCountBound (squarefreeIntervalThreshold polynomialValueBound) :=
  squarefree_count_from_radical _ polynomial_value_bound_consequence

theorem fourth_parametric_bound_at_one :
    SquarefreeIntervalExistence fun a => squarefreeIntervalThreshold polynomialValueBound a 1 :=
  squarefree_existence_from_radical _ polynomial_value_bound_consequence

end ArithmeticCore.Effective.PolynomialValueApplications
