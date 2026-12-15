/- Reading edition
Combines quotient minor estimates with iterated growth bounds to obtain explicit weighted
tangent height bounds polynomial in the number field degree.
-/

import P.NumberFields.S.SystemHeightElimination
import P.NumberFields.S.SystemHeightFromFrameBounds
import P.Vojta.B.BoundaryExceptionHomogenization
import P.Vojta.F.FrameSelectionAndHeightControl
import P.Arithmetic.P.PointBoundsFinalAssembly
import P.Vojta.E.EulerIdentityForMissingBlocks

set_option autoImplicit false

namespace PolynomialHeightBounds
open NumberField Module ArithmeticCore ArithmeticCore.V ArithmeticCore.V.Vojta ArithmeticCore.NumberFields ArithmeticCore.NumberFields.Constants2
open StatementData (expTower)

theorem le_iterate6 {G : ℕ → ℕ} (h : Good G) (b : ℕ) : G b ≤ G^[99] b :=
  (Function.id_le_iterate_of_id_le (f := G) (fun a => ((Nat.le_add_right a 2).trans
    (Nat.le_self_pow (by omega) _)).trans (h.2 a)) 98 (G b)).trans_eq (Function.iterate_succ_apply G 98 b).symm

theorem growth_function_iterate_99 {G : ℕ → ℕ} (h : Good G) : Good G^[99] := ⟨h.1.iterate 99, fun b => (h.2 b).trans (le_iterate6 h b)⟩

theorem bound_of_quotientMinor {E G : ℕ → ℕ} (h : PointBounds2.QuotientMinorHeightBound E) (le : ∀ g, E g ≤ G g) : ExplicitInequalities2.TwoVarietyStatement G :=
  fun g σ ν κ _ _ _ _ _ ρ p q h1 h2 h3 F _ _ x v u v' h4 h5 hHyp =>
    have k : g ≤ 2 ^ 2 ^ g := Nat.lt_two_pow_self.le.trans Nat.lt_two_pow_self.le
    (h g σ ν κ ρ p q h1 (fun i => ⟨(h2 i).1.trans k, (h2 i).2.trans (Nat.pow_le_pow_right two_pos k)⟩) h3 F x v u v'
      h4 h5 hHyp).imp
      (fun ⟨H, a, b, c⟩ => ⟨H, a, ⟨b.1.trans (le g), b.2.trans (Nat.pow_le_pow_right two_pos (le g))⟩, c⟩)
      fun e a b ha hb => (e a b ha hb).trans (add_le_add le_rfl
        (mul_le_mul_of_nonneg_left ((height_recursion_properties F).2.1 _ _ (le g)) (Nat.cast_nonneg _)))

theorem of_system_height_estimates {E G : ℕ → ℕ} (h : PointBounds2.QuotientMinorHeightBound E) (hG : Good G) (le : ∀ g, E g ≤ G g) :
    ExplicitInequalities2.EliminationBound ((G^[99] : ℕ → ℕ)^[99] : ℕ → ℕ)^[99] :=
  ExplicitInequalities2.elimination_of_system_height height_recursion_properties _ _ ⟨growth_function_iterate_99 (growth_function_iterate_99 hG), fun _ => le_rfl⟩
    (ExplicitInequalities2.system_height_of_frame_bounds height_recursion_properties CenteredGaussianCombinations.coordinate_zero_of_missing_block _ _ ⟨growth_function_iterate_99 hG, fun _ => le_rfl⟩
      (bound_of_quotientMinor h fun g => (le g).trans (le_iterate6 hG g)) (ExplicitBoundsAndTwoVarietyInputs.frame_height_bound_of_lift _ _ ⟨hG, fun _ => le_rfl⟩)
      (ExplicitBoundsAndTwoVarietyInputs.system_exceptional_of_boundary _ _ ⟨hG, fun _ => le_rfl⟩))

def base_proof (g : ℕ) : ℕ := expTower 3 (10 ^ 15 * ((g + 1) ^ 3 + 1) ^ 5) + 1 + (g + 2) ^ (g + 2)

def size : ℕ → ℕ := ((base_proof^[99] : ℕ → ℕ)^[99] : ℕ → ℕ)^[99]

theorem tower_mono10 (k : ℕ) {a b : ℕ} (h : a ≤ b) : expTower k a ≤ expTower k b := by
  induction k with
  | zero => exact h
  | succ k ih => exact Nat.pow_le_pow_right two_pos ih

theorem isGrowthFunction_bound : Good base_proof :=
  ⟨fun a b h => Nat.add_le_add (Nat.add_le_add_right (tower_mono10 3 (by gcongr)) 1)
    ((Nat.pow_le_pow_left (by omega) _).trans (Nat.pow_le_pow_right (by omega) (by omega))),
    fun _ => Nat.le_add_left _ _⟩

theorem explicit_weighted_tangent_bound : ExplicitInequalities2.EliminationBound size :=
  of_system_height_estimates (PointBounds2.quotient_reduction_holds heightScale_properties_hold _ PointBounds2.explicit_tangent_and_radical_bounds) isGrowthFunction_bound fun _ => Nat.le_add_right _ _

theorem finrank_mul_bound_le (B : ℕ) (F : Type) [Field F] [NumberField F] : finrank ℚ F * parameterBound4 B F ≤
    ((B * finrank ℚ F ^ (B + 1) : ℕ) : ℝ) * (1 + Real.log |(discr F : ℝ)|) := by
  have d1 : (1 : ℝ) ≤ finrank ℚ F := Nat.one_le_cast.2 finrank_pos
  have d0 : (0 : ℝ) < finrank ℚ F := by linarith
  have h1 := mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (add_nonneg zero_le_one (Real.log_nonneg d1))
    (show 1 + Real.log (finrank ℚ F : ℝ) ≤ finrank ℚ F by linarith [Real.log_le_sub_one_of_pos d0]) B) d0.le
  have h2 := le_mul_of_one_le_left (Real.log_nonneg (show (1 : ℝ) ≤ |(discr F : ℝ)| by
    exact_mod_cast Int.one_le_abs (discr_ne_zero F))) (one_le_pow₀ (n := B + 1) d1)
  have h3 : finrank ℚ F * logRootDiscriminant F = Real.log |(discr F : ℝ)| := mul_div_cancel₀ _ d0.ne'
  rw [parameterBound4, mul_left_comm, Nat.cast_mul, Nat.cast_pow, mul_assoc]
  refine mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg _)
  rw [pow_succ] at h2 ⊢
  linarith

theorem weighted_bound_of_explicit_inequality {G : ℕ → ℕ} (h : ExplicitInequalities2.EliminationBound G) : HeightFunctions.EliminationBound G fun n d => G n * d ^ (G n + 1) :=
  fun n σ ν B _ _ _ _ _ _ β ρ h1 h2 F _ _ x v hChartBounds hKAddTwo hLower hFirstTerm => (h n σ ν B β ρ h1 h2 F x v ⟨hChartBounds, hKAddTwo, hLower, hFirstTerm⟩).imp_right
    fun e => e.trans (add_le_add le_rfl (finrank_mul_bound_le _ F))

theorem polynomial_weighted_tangent_bound : HeightFunctions.EliminationBound size fun n d => size n * d ^ (size n + 1) := weighted_bound_of_explicit_inequality explicit_weighted_tangent_bound

end PolynomialHeightBounds
