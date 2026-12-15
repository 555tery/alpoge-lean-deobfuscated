/- Reading edition
Bounds n² and nⁿ by towers of two, then shows 2^x ≤ ack 3 x and 2^(2^x) ≤ ack 4 (x+1),
concluding the final bound b ↦ ack 13 (b+5) is a growth function.
-/

import P.Arithmetic.F.FinalBoundPropositions

namespace ArithmeticCore.ExtendedVars.CombinedExplicitBoundsForm.ExplicitGrowthBounds
open ArithmeticCore.V.Vojta ArithmeticCore.V.Main7

private theorem mul_self_le_two_pow_two_mul (n : ℕ) : n * n ≤ 2 ^ (2 * n) := by
  have h : n ≤ 2 ^ n := (Nat.lt_two_pow_self).le
  calc n * n ≤ 2 ^ n * 2 ^ n := Nat.mul_le_mul h h
    _ = 2 ^ (2 * n) := by rw [← pow_add, two_mul]

private theorem self_pow_le_double_exp (n : ℕ) : n ^ n ≤ 2 ^ (2 ^ (2 * n)) := by
  calc n ^ n ≤ (2 ^ n) ^ n := Nat.pow_le_pow_left (Nat.lt_two_pow_self).le n
    _ = 2 ^ (n * n) := by rw [← pow_mul]
    _ ≤ 2 ^ (2 ^ (2 * n)) := Nat.pow_le_pow_right (by norm_num) (mul_self_le_two_pow_two_mul n)

private theorem two_pow_le_ack_three3 (x : ℕ) : 2 ^ x ≤ ack 3 x := by
  have h := eight_mul_two_pow_le_ack_add_three (le_refl 3) x
  omega

private theorem double_exp_le_ack_four_succ (x : ℕ) : 2 ^ (2 ^ x) ≤ ack 4 (x + 1) := by
  calc 2 ^ (2 ^ x) ≤ ack 3 (2 ^ x) := two_pow_le_ack_three3 _
    _ ≤ ack 3 (ack 3 x) := ack_mono_right 3 (two_pow_le_ack_three3 x)
    _ ≤ ack 3 (ack 4 x) := ack_mono_right 3 (ack_mono_left x (by norm_num))
    _ = ack 4 (x + 1) := (ack_succ_succ 3 x).symm

theorem final_bound_is_growth : FinalBoundGrowth := by
  refine ⟨fun a b h => ack_mono_right 13 (Nat.add_le_add_right h 5), fun b => ?_⟩
  show (b + 2) ^ (b + 2) ≤ ack 13 (b + 5)
  have h2 : ack 2 (b + 4) ≤ ack 13 (b + 4) := ack_mono_left (b + 4) (by norm_num)
  have h1 : 2 * (b + 2) + 1 ≤ ack 2 (b + 4) := by rw [ack_two]; omega
  calc (b + 2) ^ (b + 2) ≤ 2 ^ (2 ^ (2 * (b + 2))) := self_pow_le_double_exp _
    _ ≤ ack 4 (2 * (b + 2) + 1) := double_exp_le_ack_four_succ _
    _ ≤ ack 12 (ack 13 (b + 4)) := ack_le_ack (by norm_num) (h1.trans h2)
    _ = ack 13 (b + 5) := (ack_succ_succ 12 (b + 4)).symm

end ArithmeticCore.ExtendedVars.CombinedExplicitBoundsForm.ExplicitGrowthBounds
