/- Reading edition
Derives the complex uniformization and torsion product identity, proves a radical bound
when the Galois image misses SL2, fixes a doubly exponential abc constant, and assembles
explicit full-image thresholds.
-/

import P.Consequences.E.EllipticCurveArithmeticCorollaries
import P.Consequences.T.ThetaBoundsAndFullGaloisImage
import P.Arithmetic.E.ExplicitAbcAndPrimeSelectionBoundsPart2

namespace ArithmeticCore.EllipticCurves.SimplifiedThreshold

open StatementData ArithmeticResults ArithmeticResults.EllipticArithmetic ArithmeticResults.EllipticTorsionTheory

theorem complex_uniformization_holds : ComplexUniformization3 := uniformization_of_wp_fibers weierstrassP_surjective_and_fibers

theorem torsion_product_identity_holds : GeometricTorsionProductIdentity :=
  have hn := discriminant_product_of_wp_fibers weierstrassP_surjective_and_fibers
  torsion_bound_via_complex_embedding point_op_comm_baseChange_map
    (torsion_points_from_closure isAlgebraic_of_finite_aut_stable) pTorsion_basis_of_card_sq
    (torsion_product_bounds_combined
      (product_lower_bound_of_cyclic_identity exists_complex_weierstrass_periods
        (uniformization_to_cyclic_identity complex_uniformization_holds hn prime_cyclic_overlattice_exists)
        lattice_discriminant_norm_bound lattice_period_lower_bound)
      (torsion_structure_of_uniformization exists_complex_weierstrass_periods complex_uniformization_holds hn
          lattice_discriminant_scaling))

theorem radical_le_of_not_contains_SL (F : Type) [Field F] [NumberField F] (W : WeierstrassCurve F) (p : ℕ) (hΔ : W.Δ ≠ 0)
    (hp : p.Prime) (h3 : 3 ≤ p) (h : ¬ GaloisImageContainsSL W p) :
    logDenominatorRadical (jInv2 W) ≤ 2 / (p + 1) * ht (jInv2 W) + 80 := by
  simpa [baseHeightConstant] using period_based_arithmetic_estimate F W p hΔ hp h3 h

def abcConstant (d n : ℕ) : ℕ := 2 ^ 2 ^ (2500 * 2 ^ d * (n + 2))

theorem height_conductor_bound_abc_constant2 (d n : ℕ) : FieldInequalityAt d (1 / (n + 1)) (abcConstant d n) :=
    ArithmeticCore.explicit_number_field_abc d n

theorem abc_variant_hundredth (d : ℕ) : FieldInequalityAt d (1 / 100) (abcConstant d 99) := by
  have h := height_conductor_bound_abc_constant2 d 99
  norm_num at h ⊢
  exact h

def bound (d D : ℕ) : ℕ := fullImageThreshold (10 ^ 700) 120 d (abcConstant d 99) D

theorem full_image_bounds_of_hypotheses (hS : FullImageThresholdsOfJHeightOrRadical) (hI :
    SmallJHeightOrRadicalOfSmallImage) (hF : SLContainmentImpliesFullImage)
    (hE : ExplicitPrimeBoundConjunction) : NumberFieldFullImageBound bound ∧ RationalFullImageBound (bound 1 1) :=
  full_image_bounds_of_height_conductor hS hI hF hE _ abc_variant_hundredth

end ArithmeticCore.EllipticCurves.SimplifiedThreshold
