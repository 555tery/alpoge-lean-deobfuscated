/- Reading edition
Defines a growth function, bounds it by an explicit power of two and uses that estimate to
derive the explicit slope two statement.
-/

import P.Arithmetic.E.ExplicitAbcGrowthStatements
import P.Arithmetic.P.ProjectiveGrowthBoundTransfer
import P.Arithmetic.E.ExplicitAbcAssembly

namespace ArithmeticCore.Flat.ExplicitAbc
open E.TowerArith ArithmeticCore.NumberFields.ExplicitAbc
open HasUniformCoordinateApproximation (below_absorb_offset)

def slopeTwoGrowth : ℕ → ℕ := slopeTwoConstant fun a => constantFromBound (projectiveBound 2 (5 * a ^ 2))

theorem slope_two_growth_le_explicit (t : ℕ) : slopeTwoGrowth t ≤ 2 ^ (4096 * (t + 1)) ^ 864 := by
  obtain ⟨y, hy⟩ : ∃ y, y = Nat.log 2 (t + 1) := ⟨_, rfl⟩
  have t₁ : t + 1 ≤ 2 ^ (y + 1) := hy ▸ (Nat.lt_pow_succ_log_self one_lt_two _).le
  have t₂ : 2 ^ y ≤ t + 1 := hy ▸ Nat.pow_log_le_self 2 t.succ_ne_zero
  have hr : clippedFloor t + 1 ≤ 2 ^ (y + 6) := by
    rw [clippedFloor, pow_add] at *
    omega
  have ha : representationSize (clippedFloor t) ≤ 2 ^ (24 * y + 264) :=
    calc _ ≤ (2 ^ 20 * (clippedFloor t + 1) ^ 4) ^ 6 := Nat.pow_le_pow_left (by
            have : 0 < (clippedFloor t + 1) ^ 3 := by positivity
            rw [power2, degreeBound14, pow_succ _ 3]
            nlinarith [Nat.zero_le (clippedFloor t * (clippedFloor t + 1) ^ 3)]) 6
      _ ≤ (2 ^ 20 * (2 ^ (y + 6)) ^ 4) ^ 6 := by gcongr
      _ = _ := by rw [← pow_mul, ← pow_add, ← pow_mul, show (20 + (y + 6) * 4) * 6 = 24 * y + 264 by ring]
  unfold slopeTwoGrowth slopeTwoConstant constantFromBound
  generalize representationSize (clippedFloor t) = a at ha
  generalize hx : 24 * y + 264 = x at ha
  have c := @tower_bound_of_le_two_pow_twenty 0 (2 * x + 100) (by omega)
  have up : ∀ {v i : ℕ}, v ≤ 2 ^ i → i ≤ 2 * x + 100 → ImportedBelow 0 (2 * x + 100) 0 v := fun h hi =>
    tower_bound_of_le_two_pow (h.trans (Nat.pow_le_pow_right two_pos hi))
  have hk : ImportedBelow 0 (2 * x + 100) 16 (degreeScale2 a) := ((c 1000).mul ((up ha (by omega)).pow 4)).mono (by decide)
  have hb : 5 * a ^ 2 ≤ 2 ^ (2 * x + 6) := by
    rw [pow_add, mul_comm, mul_comm 2 x, pow_mul]
    exact Nat.mul_le_mul (Nat.pow_le_pow_left ha 2) (by norm_num)
  have F := projective_growth_imported_below (by omega) two_pos (Nat.le_self_pow (by omega) 2) hb hk
  have c' := @tower_bound_of_le_two_pow_twenty 0 (36 * x + 430) (by omega)
  have m := below_absorb_offset (up ((Nat.le_succ _).trans hr) (by omega)) (show _ ≤ 36 * x + 430 by omega)
  refine le_trans (ImportedBelow.mono (c' := 20) ((((((c' 100).mul (below_absorb_offset hk (by omega))).mul (F.add (c' 1))).pow 2).add
    ((c' 40).mul (m.pow 2)))) (by decide)) (Nat.pow_le_pow_right two_pos ?_)
  calc 2 ^ (36 * x + 430 + 20) ≤ 2 ^ ((12 + y) * 864) := Nat.pow_le_pow_right two_pos (by omega)
    _ ≤ _ := by
      rw [pow_mul, pow_add]
      exact Nat.pow_le_pow_left (Nat.mul_le_mul_left _ t₂) _

theorem source_slope_two_explicit_of_growth (h : sourceSlopeTwoWith slopeTwoGrowth (projectiveExponent 2)) :
    sourceSlopeTwoExplicit := fun t F _ _ x h₀ h₁ =>
  have one : 1 ≤ 1 + Real.log (Module.finrank ℚ F) := le_add_of_nonneg_right (Real.log_natCast_nonneg _)
  (h t F x h₀ h₁).trans (add_le_add le_rfl (mul_le_mul (Nat.cast_le.2 (slope_two_growth_le_explicit t))
    (pow_le_pow_right₀ one (by decide)) (by positivity) (Nat.cast_nonneg _)))

end ArithmeticCore.Flat.ExplicitAbc
