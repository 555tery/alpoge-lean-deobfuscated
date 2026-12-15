/- Reading edition
Specializes the uniformization consequence and height–conductor bound with ε = 1/50 to
give an explicit upper bound on exceptional primes for curves without complex
multiplication.
-/

import P.Arithmetic.S.SerreUniformityAuxiliaryResults
import P.Consequences.U.UniformizationAssembly
import P.Consequences.G.GaloisTorsionCoordinateReduction
import P.Consequences.P.PrimeToPSubgroupsOfGLTwo

namespace ArithmeticCore.EllipticCurves.SimplifiedThreshold

open StatementData ArithmeticResults ArithmeticResults.EllipticArithmetic ArithmeticResults.EllipticTorsionTheory
    ArithmeticCore.ExtendedVars.RationalPlaces NumberField Module Real

theorem uniformization_consequence : ExplicitPrimeBoundConjunction :=
  assemble_uniformization_consequence exists_complex_weierstrass_periods complex_uniformization_holds
      torsion_product_identity_holds lattice_period_lower_bound
    invariant_line_or_contains_sl_two prime_to_p_gl_two_subgroup_cases

theorem sl_containment_implies_full_image : SLContainmentImpliesFullImage :=
  galois_torsion_reduction theta_galois_realization_holds theta_weight_exists exists_weil_representation
      bounded_fundamental_domain_modulus

theorem height_conductor_bound_fiftieth (d : ℕ) : FieldInequalityAt d (1 / 50) (abcConstant d 49) := by
  have h := height_conductor_bound_abc_constant2 d 49
  norm_num at h ⊢
  exact h

theorem prime_le_explicit_bound (F : Type) [Field F] [NumberField F] (W : WeierstrassCurve F) (p : ℕ)
    (hΔ : W.Δ ≠ 0) (hcSpec2 : NoComplexMultiplication W) (hp : p.Prime) (hN : HasCartanNormalizerImage W p) (c γ d : ℕ) (A : ℝ)
    (hγ : γ = 120) (hc : c = 10 ^ 700) (hd : finrank ℚ F = d)
    (hA : A = abcConstant d 49) :
    (p : ℝ) ≤ hugePrimeThreshold + 2 * d + 1 + (c * 2 ^ γ * (42 * γ) ^ (21 * γ)) ^ 2 +
      c * (2 * (d + 50 * |A| * (1 + log |(discr F : ℝ)|))) ^ γ :=
  height_radical_prime_bounds_hold.2.2 c γ d A (hc ▸ hγ ▸ uniformization_consequence.2)
      (hA ▸ height_conductor_bound_fiftieth d) F hd W p hΔ hcSpec2 hp hN

end ArithmeticCore.EllipticCurves.SimplifiedThreshold
