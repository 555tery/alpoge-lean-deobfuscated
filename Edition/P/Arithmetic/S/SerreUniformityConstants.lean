/- Reading edition
Defines a double exponential constant and the resulting uniformity bound, proves
monotonicity and polynomial domination, and assembles ingredients into a uniform
full-image bound for elliptic Galois representations.
-/

import P.Arithmetic.F.FullImageFromSlContainment
import P.Consequences.E.EllipticCurveArithmeticCorollaries
import P.Consequences.U.UniformizationAssembly
import P.Consequences.P.PrimeToPSubgroupsOfGLTwo
import P.Consequences.G.GoodApproximationAssembly

namespace ArithmeticCore.EllipticCurves.UniformityBounds

open StatementData ArithmeticResults ArithmeticResults.DegreeTheory ArithmeticResults.EllipticArithmetic
    ArithmeticResults.EllipticTorsionTheory Module NumberField

theorem mod_p_auxiliary_data_exists : goodApproxExistence :=
  good_approx_exists exists_auxiliary_data_large_prime matrix_fourier_identities j_invariant_core_facts.1
      j_invariant_core_facts.2.1 j_invariant_core_facts.2.2.2.2.2
    weighted_norm_product_bound bounded_lift_count_lower_bound hecke_orbit_height_sum_bound weighted_sigma_log_sum_le
    j_invariant_core_facts.2.2.1

theorem polynomial_prime_bound_explicit : primeBoundHypothesis (10 ^ 700) 120 :=
  (assemble_uniformization_consequence exists_complex_weierstrass_periods uniformization_group_hom geometric_torsion_product_identity
    EllipticArithmetic.lattice_period_lower_bound invariant_line_or_contains_sl_two prime_to_p_gl_two_subgroup_cases).2

def doubleExponentialConstant (d : ℕ) : ℕ := 2 ^ 2 ^ (17500 * 2 ^ d)

def importedDegreeBound (B : ℕ → ℕ) (d : ℕ) : ℕ := 1000 * B (60 * d ^ 2) + doubleExponentialConstant d ^ 600

theorem doubleExponentialConstant_mono : Monotone doubleExponentialConstant := fun _ _ h =>
  Nat.pow_le_pow_right two_pos (Nat.pow_le_pow_right two_pos
    (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right two_pos h)))

theorem poly_le_doubleExponentialConstant (d : ℕ) : 10 ^ 30 * d ^ 7 ≤ doubleExponentialConstant d := by
  have hd : d < 2 ^ d := Nat.lt_two_pow_self
  calc 10 ^ 30 * d ^ 7 = 10 ^ 30 * d ^ 6 * d := by ring
    _ ≤ 10 ^ 54 * d ^ 6 * 2 ^ d := Nat.mul_le_mul (Nat.mul_le_mul_right _ (by norm_num)) hd.le
    _ ≤ doubleExponentialConstant d := exponential_upper_bound (by omega)

theorem serre_uniformity_of_inputs (h0 : reductionToCartanImplication) (h1 : discriminantRadicalBound) (h2 : uniformityAssembly)
    (h3 : approxImpliesHeightBound) (h4 : anticommutingMatrixFamily) (h5 : frameExistence) (h6 : isogenyMatrixPowerScalar)
    (h7 : ramifiedInertiaWitness) (hMulLe33 : discriminantBoundAssembly) (B : ℕ → ℕ) (hB : stableCyclicTorsionBound B) :
    serreUniformityStatement (importedDegreeBound B) :=
  h2 (h0 geometric_torsion_product_identity exists_variable_change_add_equiv invariant_line_or_contains_sl_two
      prime_to_p_gl_two_subgroup_cases)
    h1 (hMulLe33 h5 h7 h6 h4 (h3 mod_p_auxiliary_data_exists)) single_curve_height_bound
    (jHeight_from_truncated_prime_sum j_height_bound_of_abc_field) polynomial_prime_bound_explicit
    (fun F _ _ W p hΔ hp h5 hN =>
      have hs := normalizer_case_excluded F W p hp h5 hN
      ⟨hs, by simpa [baseHeightConstant] using period_based_arithmetic_estimate F W p hΔ hp (by omega) hs⟩)
    doubleExponentialConstant B doubleExponentialConstant_mono (fun d => ⟨poly_le_doubleExponentialConstant d,
        height_conductor_bound_sixth d⟩) hB

theorem full_image_bound_of_uniformity {B : ℕ → ℕ} (h : serreUniformityStatement B) :
    NumberFieldFullImageBound fun d _ => B d + 20 := fun F _ _ W p hΔ hcSpec2 hp hB hD =>
  sl_containment_implies_full_image F W p hΔ hp (le_trans (Nat.le_add_left _ _) hB.le) hD
    (h F W p hΔ hcSpec2 hp (lt_of_le_of_lt (Nat.le_add_right _ _) hB))

end ArithmeticCore.EllipticCurves.UniformityBounds
