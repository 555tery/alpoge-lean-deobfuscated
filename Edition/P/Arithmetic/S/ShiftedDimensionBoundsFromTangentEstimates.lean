/- Reading edition
Combines arithmetic tower, quotient height and tangent place estimates to establish
rational tangent bounds and shifted dimension bounds for a growth jump.
-/

import P.Arithmetic.G.GrowthIterationBoundPredicates
import P.Vojta.E.ExplicitAtlasBoundConclusions
import P.Vojta.E.EulerIdentityForMissingBlocks
import P.Vojta.H.HeightBoundForQuotientRepresentations
import P.Vojta.F.FrameHeightErrorAbsorption
import P.Vojta.N.NonvanishingOfBlockHomogenization
import P.Vojta.T.TangentExtensionByQuotientEquations
import P.Arithmetic.F.FinalBoundStageAssembly
import P.Arithmetic.W.WeightedMatrixHeightMonotonicity

namespace ArithmeticCore.Effective.ShiftedDimensionEstimates
open ArithmeticCore.V.Vojta ArithmeticCore.V.Main7 ArithmeticCore.Effective.TranscendenceBasisAlgSize

theorem tangentPlaceSumBound_mono {e e' : ℕ → ℕ} (h : DegreeBoundStatement e e) (le : ∀ g, e g ≤ e' g) : DegreeBoundStatement e' e' :=
  fun g σ ν _ _ _ _ ρ h₁ h₂ F _ _ h₃ x v h₄ => (h g σ ν ρ h₁ h₂ F h₃ x v h₄).imp
    (fun ⟨H, h₀, hB, hH⟩ => ⟨H, h₀, ⟨hB.1.trans (le g), hB.2.trans (Nat.pow_le_pow_right two_pos (le g))⟩, hH⟩)
    fun k a b ha hb => (k a b ha hb).trans (add_le_add le_rfl (Nat.cast_le.2 (le g)))

theorem arithmeticTowerBound_le_iterate2 {K : ℕ → ℕ} (h : Good K) (g : ℕ) : V.AtlasAssembly.arithmeticTowerBound g ≤ K^[99 ^ 1] g :=
  have a : 10 ^ 8 * (g + 1) ^ 3 ≤ K^[5] g := h.val_prod_le_add (h.up ((by norm_num : 10 ^ 8 ≤ 10 ^ 9).trans (h.billion_le_growth_iterate_three g))
    (by omega)) (h.twice_pow_le (h.val_add_le (h.le_growth_iterate 2 g) (le_iterate_of_le_thousand h (by omega) le_rfl))
      (le_iterate_of_le_thousand h (by omega) (by omega)))
  h.up (h.two_pow_le_growth (h.two_pow_le_growth (h.two_pow_le_growth (h.two_pow_le_growth (h.two_pow_le_growth a))))) (by omega)

theorem rational_tangent_bound_of_growth {K : ℕ → ℕ} (h : Good K) : Compatibility.RationalTangentPlaceSumBound K^[99 ^ 2] :=
  Compatibility.quotient_tangent_bound_of_lift _ _ (h.lift_of_iterate_bound 1 fun _ => le_rfl) (quot_height_bound_holds _ _ (h.lift_of_iterate_bound 0 fun _ => le_rfl))
    (tangentPlaceSumBound_mono V.AtlasAssembly.explicit_tangent_and_radical_bounds.1 (arithmeticTowerBound_le_iterate2 h))

theorem auxiliaryValue2 {K : ℕ → ℕ} (h : Good K) : ShiftedDimensionBounds (jump2 K) :=
  ExtendedVars.CombinedExplicitBoundsForm.ExplicitGrowthBounds.height_reduction_of_monotone ExtendedVars.CombinedExplicitBoundsForm.ExplicitGrowthBounds.matrix_height_bound_mono V.CenteredGaussianCombinations.coordinate_zero_of_missing_block _ _
    (h.lift_of_iterate_bound 2 fun b => h.iterate_le_of_le_ninety_nine (by norm_num) b) (rational_tangent_bound_of_growth h)
    (ExplicitBoundsAndTwoVarietyInputs.frame_height_bound_of_lift _ _ (h.lift_of_iterate_bound 1 fun _ => le_rfl))
    (ExplicitBoundsAndTwoVarietyInputs.system_exceptional_of_boundary _ _ (h.lift_of_iterate_bound 1 fun _ => le_rfl))

end ArithmeticCore.Effective.ShiftedDimensionEstimates
