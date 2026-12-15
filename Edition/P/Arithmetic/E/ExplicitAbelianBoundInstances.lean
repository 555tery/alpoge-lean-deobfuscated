/- Reading edition
Instantiates abstract bound statements with explicit tower-type constants, first proving a
general explicit bound, specializing it at parameters 3 and 15, then deriving several
concrete corollaries from imported estimates.
-/

import P.Arithmetic.E.ExplicitRadicalHeightAndTorsionBounds
import P.Arithmetic.D.DerivedPolynomialValueConstants
import P.Consequences.E.ExplicitArithmeticCorollaryAssembly
import P.Arithmetic.E.ExplicitArithmeticBoundExports
import P.Consequences.P.PowerfulTriplesInShortIntervals
import P.Consequences.E.ExplicitBinaryFormValueBounds
import P.Consequences.E.EffectiveBinaryFormLowerBound

namespace ArithmeticCore.Effective.ExplicitInstances

open StatementData ArithmeticResults PolynomialValueApplications

theorem explicit_bound_holds : UniformBinaryFormRadicalBound polynomialValueExponent := fun f hf H n h2 hH =>
  PolynomialValues2.ExplicitInequalities2.tower_binary_form_radical_bound _ n f hf rfl H h2 hH

theorem specialized_bound_at_three_fifteen {M : ℕ → ℕ → ℕ} (hM : UniformBinaryFormRadicalBound M) : CubicFormRadicalBound (M 3 15) := by
  intro f hf h3 H h2 hH a b hab hNonzero
  have hHNonneg : 0 ≤ H := zero_le_two.trans h2
  have h := hM f hf ⌊H⌋₊ 15 (Nat.le_floor (by exact_mod_cast h2)) (fun i => by
    rw [Int.natCast_floor_eq_floor hHNonneg, Int.le_floor, Int.cast_abs]
    exact hH i) a b hab hNonzero
  rw [h3, show (((3 : ℕ) : ℝ) - 1 - 1 / (((15 : ℕ) : ℝ) + 1)) = 3 - 1 - 1 / 16 by norm_num] at h
  rw [Real.rpow_natCast]
  exact h.trans (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (Nat.cast_nonneg _) (Nat.floor_le hHNonneg) _)
    (Nat.cast_nonneg _))

theorem explicit_constants_first_form :
    IntegralMultipleIndexBound (integralMultipleConstant (ExplicitConstantsForm2.importedIntegerConstant 49)
      (ReciprocalBoundConsequences.specializedUnitBound ExplicitConstantsForm2.abcVariantConstant)) :=
  index_bound_of_sixth_bound _ _ RadicalHeightAndTorsion.primitive_radical_bound_one_fiftieth
      (ReciprocalBoundConsequences.specialized_unit_bound_valid ExplicitConstantsForm2.abc_variant_holds)

theorem explicit_constants_second_form :
    SIntegralMultipleBound (sIntegralMultipleConstant (ExplicitConstantsForm2.importedIntegerConstant 49)
      (ReciprocalBoundConsequences.iteratedUnitBound ExplicitConstantsForm2.abcVariantConstant 1 3)) :=
  s_index_bound_of_superelliptic_height _ _ RadicalHeightAndTorsion.primitive_radical_bound_one_fiftieth
    (ReciprocalBoundConsequences.iterated_unit_bound_valid ExplicitConstantsForm2.abc_variant_holds 1 3 le_rfl)

theorem explicit_constants_combined_form :
    PrimitiveDivisorThreshold (primitiveDivisorConstant (ExplicitConstantsForm2.importedIntegerConstant 49)
        (polynomialValueExponent 3 15)) :=
  primitive_prime_of_cubic_radical _ _ RadicalHeightAndTorsion.primitive_radical_bound_one_fiftieth
      (specialized_bound_at_three_fifteen explicit_bound_holds)

theorem max_bound_first_property :
    SquareDefinable (max (HomogeneousMap.polynomialRigidityBound DerivedPolynomialBounds.sharpLevelConstant 2) 2) :=
  square_characterization_of_rigidity _ DerivedPolynomialBounds.sharp_quadratic_derived_bound

theorem max_bound_second_property :
    ProductDefinable (max (HomogeneousMap.polynomialRigidityBound DerivedPolynomialBounds.sharpLevelConstant 2) 2) :=
  square_sequence_bound_of_rigidity _ DerivedPolynomialBounds.sharp_quadratic_derived_bound

theorem imported_first_estimate :
    GeneralizedFermatBound (fermatExponentConst ExplicitConstantsForm2.abcVariantConstant
        UniformDegreeBound2.ExplicitInequalities2.sexticDegreeBound
      (lehmerConst boundedHeightCount)) :=
  fermat_bound_of_height_estimates _ _ ExplicitConstantsForm2.abc_variant_holds
      UniformDegreeBound2.ExplicitInequalities2.log_discr_le_exportedConst_mul

theorem imported_second_estimate :
    FermatExponentBound (fermatExponentConst ExplicitConstantsForm2.abcVariantConstant
        UniformDegreeBound2.ExplicitInequalities2.sexticDegreeBound
      (lehmerConst boundedHeightCount)) :=
  fermat_corollary_of_height_estimates _ _ ExplicitConstantsForm2.abc_variant_holds
      UniformDegreeBound2.ExplicitInequalities2.log_discr_le_exportedConst_mul

theorem degree_weighted_bound :
    DistinctSquareClassCountBound (squarefreeValueThreshold polynomialValueBound) fun d H => d * squarefreeDensityDenominator d H :=
  square_class_bound_of_density_inputs _ polynomial_value_parameter_bound PolynomialSieveBounds.power_free_density_lower_bound

theorem explicit_pair_consequence :
    NoPowerfulTripleInShortInterval (powerfulGapExponentParam polynomialValueExponent) (powerfulGapThreshold polynomialValueExponent) :=
  no_powerful_triple_of_poly_bound explicit_bound_holds

theorem explicit_bound_consequence : ExplicitBinaryFormValueBound (binaryFormExponent polynomialValueExponent) :=
  binary_form_bound_of_radical_bound explicit_bound_holds

theorem explicit_bound_application : EffectiveBinaryFormBound (binaryFormExponent2 polynomialValueExponent) :=
  effective_binary_form_bound explicit_bound_holds

end ArithmeticCore.Effective.ExplicitInstances
