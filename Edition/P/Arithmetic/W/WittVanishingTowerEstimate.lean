/- Reading edition
Bounds a recursive parameter by k raised to 2⁴⁰⁶ using consecutive double exponential
scales and applies a projective estimate to establish Witt vanishing.
-/

import P.Arithmetic.U.UniformWittVanishingStatement
import P.NumberFields.T.TowerBoundsForExplicitAbcConstants
import P.NumberFields.B.BoundedSlopeArithmeticConsequences

namespace ArithmeticCore.EffectiveDiophantineBounds.SourceBounds
open NumberFields NumberFields.ExplicitAbc E E.TowerArith Module
open HasUniformCoordinateApproximation (below_absorb_offset)
open TowerConstants2 (imported_below_pow_of_le_two_pow)

theorem level_two_constant_le_two_pow : projectiveExponent 2 ≤ 2 ^ 55 := by decide

theorem rescaled_rule_below_shifted_tower {z k : ℕ} (hz : 20 ≤ z) (hk : ImportedBelow 0 z 0 k) :
    ImportedBelow 0 (z + 385) 0 (nonzeroVanishingCoefficient 2 5 k) := by
  have c := @tower_bound_of_le_two_pow_twenty 0 z hz
  unfold nonzeroVanishingCoefficient rescaledRuleBound TowerConstants2.squareEnvelope amplifiedCoefficient
      comparisonCoefficient latticeRealizationSize
  have a₂ : (5 * (6 * (3 * 5) ^ 2) ^ 2) ^ 2 ≤ 2 ^ 47 := by norm_num
  have e : (4 * (6 * (3 * 5) ^ 2) + 14) * ((2 * (6 * (3 * 5) ^ 2) + 3) * (6 * (3 * 5) ^ 2) * 2) +
      10 * (6 * (3 * 5) ^ 2 + 2) ≤ 2 ^ 36 := by norm_num
  have hs := level_two_constant_le_two_pow
  generalize projectiveExponent 2 = s at hs
  generalize 6 * (3 * 5) ^ 2 = b at a₂ e
  have k' : ImportedBelow 0 z 4 (8 * k ^ 2) := (c 8).mul (hk.pow 2)
  have T : ImportedBelow 0 (z + 56) 0 (AbcCriteria.amplificationFactor b b 2 (1000 * (8 * k ^ 2) ^ 8)) :=
    below_absorb_offset (imported_below_pow_of_le_two_pow
      ((((c 2).mul ((c 1000).mul (k'.pow 8))).add (c 2)).mono (c' := 20) (by decide)) e) (by omega)
  generalize AbcCriteria.amplificationFactor b b 2 (1000 * (8 * k ^ 2) ^ 8) = R at T
  have c₁ := @tower_bound_of_le_two_pow_twenty 0 (z + 56) (by omega)
  have h2 : ImportedBelow 0 6 0 (2 * (5 * b ^ 2) ^ 2) := show _ ≤ 2 ^ 64 by omega
  have D := HasUniformCoordinateApproximation.comparison_constant_below (y := z + 56 + 6) (by omega) a₂ (by omega)
    (below_absorb_offset (imported_below_pow_of_le_two_pow h2 a₂) (by omega))
    (((c₁ 20).mul (T.pow 4)).mono (c' := 6) (by decide)).absorb_shift
  have m := ((below_absorb_offset (((c₁ 2).mul T).mono (c' := 2) (by decide)) (by omega)).mul D).mono (c' := 2) (by decide)
  have Q := ((below_absorb_offset (c₁ 200) (by omega)).mul (m.pow 3)).mono (c' := 7) (by decide)
  have M := below_absorb_offset (imported_below_pow_of_le_two_pow Q hs) (show _ ≤ z + 365 by omega)
  have u := @tower_bound_of_le_two_pow_twenty 0 (z + 365) (by omega) 1
  have A := below_absorb_offset (((c (10 ^ 4)).mul (k'.pow 8)).mono (c' := 14) (by decide)) (show _ ≤ z + 365 by omega)
  have A' := below_absorb_offset (((c 100).mul (hk.pow 2)).mono (c' := 4) (by decide)) (show _ ≤ z + 365 by omega)
  exact below_absorb_offset ((A'.mul (((A.mul (((M.add u).mul (below_absorb_offset T (by omega))).add u)).pow 2).add u)).mono
    (c' := 20) (by decide)) (by omega)

theorem exists_double_pow_between_self_and_sq {k : ℕ} (hk : 2 ≤ k) : ∃ z, k ≤ 2 ^ 2 ^ z ∧ 2 ^ 2 ^ z ≤ k ^ 2 := by
  have ex : ∃ z, k ≤ 2 ^ 2 ^ z := ⟨k, (Nat.lt_two_pow_self.trans Nat.lt_two_pow_self).le⟩
  refine ⟨Nat.find ex, Nat.find_spec ex, ?_⟩
  rcases h : Nat.find ex with _ | z
  · exact hk.trans (Nat.le_self_pow two_ne_zero k)
  · rw [pow_succ 2 z, pow_mul]
    exact Nat.pow_le_pow_left (not_le.1 (Nat.find_min ex (by omega))).le 2

theorem growth_le_pow_double_exp {k : ℕ} (hk : 2 ≤ k) : nonzeroVanishingCoefficient 2 5 k ≤ k ^ 2 ^ 406 := by
  obtain ⟨z, h₁, h₂⟩ := exists_double_pow_between_self_and_sq hk
  have h : nonzeroVanishingCoefficient 2 5 k ≤ 2 ^ 2 ^ (z + 405) :=
    rescaled_rule_below_shifted_tower (z := z + 20) (by omega) (below_absorb_offset (show ImportedBelow 0 z 0 k from h₁) (by omega))
  rw [pow_add, pow_mul] at h
  rw [show 406 = 405 + 1 from rfl, pow_succ' 2, pow_mul]
  exact h.trans (Nat.pow_le_pow_left h₂ _)

theorem uniform_witt_vanishing_holds : uniformWittVanishing := fun k hk => ⟨_, growth_le_pow_double_exp (by omega), fun F _ _ J hIndexJ =>
  projective_estimate_of_slope Bounded2.core_slope_of_bounded_components two_pos (by norm_num) F (Fin 5) (Fin 2) 1 k J (by simp) (by simp)
    (by norm_num) hk (le_trans (mul_le_mul_of_nonneg_left ((add_comm _ _).trans_le (add_le_add le_rfl
      (pow_le_pow_right₀ (le_add_of_nonneg_right (Real.log_natCast_nonneg _)) level_two_constant_le_two_pow)))
          (Nat.cast_nonneg _)) hIndexJ)⟩

end ArithmeticCore.EffectiveDiophantineBounds.SourceBounds
