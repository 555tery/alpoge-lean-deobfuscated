/- Reading edition
Bounds powers of 100m³ by powers of two and computes the logarithm of the double
exponential constant to obtain explicit growth estimates.
-/

import P.Arithmetic.I.InfiniteDepthScalingReductionDependencies
import P.Arithmetic.V.ValueContextPowerAndErrorArithmetic
import P.Arithmetic.E.ExplicitScaleThresholdComparison

namespace ArithmeticCore.E.InfiniteDepthScaling
open ArithmeticCore.E

theorem hundred_mul_cube_le_two_pow (m : ℕ) : 100 * m ^ 3 ≤ 2 ^ (3 * m + 7) := by
  have hm : m ^ 3 ≤ (2 ^ m) ^ 3 := Nat.pow_le_pow_left (Nat.lt_two_pow_self (n := m)).le 3
  calc 100 * m ^ 3 ≤ 2 ^ 7 * (2 ^ m) ^ 3 := Nat.mul_le_mul (by norm_num) hm
    _ = 2 ^ (3 * m + 7) := by rw [← pow_mul, ← pow_add, Nat.mul_comm m 3, Nat.add_comm]

theorem hundred_mul_cube_pow_le_two_pow (m k : ℕ) : (100 * m ^ 3) ^ k ≤ 2 ^ ((3 * m + 7) * k) := by
  rw [pow_mul]
  exact Nat.pow_le_pow_left (hundred_mul_cube_le_two_pow m) k

theorem twice_cube_pow_two_hundred_le_two_pow (m : ℕ) :
    2 * (100 * m ^ 3) ^ 200 ≤ 2 ^ (100000 * m + 100000) :=
  calc 2 * (100 * m ^ 3) ^ 200 ≤ 2 * 2 ^ ((3 * m + 7) * 200) :=
        Nat.mul_le_mul_left 2 (hundred_mul_cube_pow_le_two_pow m 200)
    _ = 2 ^ ((3 * m + 7) * 200 + 1) := (pow_succ' 2 _).symm
    _ ≤ 2 ^ (100000 * m + 100000) := Nat.pow_le_pow_right (by norm_num) (by omega)

theorem log_imported_auxiliary_constant (m : ℕ) : Real.log (importedAuxiliaryConstant m : ℝ) = (2 : ℝ) ^ (100000 * m + 100000) * Real.log 2 := by
  simp only [importedAuxiliaryConstant, Nat.cast_pow, Nat.cast_ofNat, Real.log_pow]

theorem auxiliary_constant_growth_bounds : auxiliaryThresholdBounds := by
  intro n m J hnm hPLeJ
  have hP : (0 : ℝ) < (importedAuxiliaryConstant m : ℝ) := by
    have : 0 < importedAuxiliaryConstant m := by unfold importedAuxiliaryConstant; exact Nat.pos_of_ne_zero (pow_ne_zero _ two_ne_zero)
    exact_mod_cast this
  refine ⟨((Nat.cast_le (α := ℝ)).2 (ArithmeticCore.E.Setup2.scale_threshold_2000_le_uniform_bound n m hnm)).trans hPLeJ, ?_, ?_⟩
  · have hLogLe : Real.log (importedAuxiliaryConstant m : ℝ) ≤ Real.log J := Real.log_le_log hP hPLeJ
    rw [log_imported_auxiliary_constant] at hLogLe
    have hR : (2 : ℝ) * ((100 * m ^ 3 : ℕ) : ℝ) ^ 200 ≤ (2 : ℝ) ^ (100000 * m + 100000) := by
      exact_mod_cast twice_cube_pow_two_hundred_le_two_pow m
    have hl : (1 : ℝ) / 2 ≤ Real.log 2 := by linarith [Real.log_two_gt_d9]
    have hPowTwoNonneg : (0 : ℝ) ≤ (2 : ℝ) ^ (100000 * m + 100000) := pow_nonneg zero_le_two _
    have hCastPowNonneg : (0 : ℝ) ≤ ((100 * m ^ 3 : ℕ) : ℝ) ^ 200 := pow_nonneg (Nat.cast_nonneg _) _
    generalize (2 : ℝ) ^ (100000 * m + 100000) = A at hR hPowTwoNonneg hLogLe
    generalize ((100 * m ^ 3 : ℕ) : ℝ) ^ 200 = X at hR hCastPowNonneg ⊢
    calc X ≤ A * (1 / 2) := by linarith
      _ ≤ A * Real.log 2 := mul_le_mul_of_nonneg_left hl hPowTwoNonneg
      _ ≤ Real.log J := hLogLe
  · have hE : (3 * m + 7) * 12 ≤ 2 ^ (100000 * m + 100000) := by
      have := Nat.lt_two_pow_self (n := 100000 * m + 100000)
      omega
    unfold importedAuxiliaryConstant
    exact (hundred_mul_cube_pow_le_two_pow m 12).trans (Nat.pow_le_pow_right (by norm_num) hE)

theorem auxiliary_growth_bounds_of_input : auxiliaryThresholdReduction := fun _ => auxiliary_constant_growth_bounds

end ArithmeticCore.E.InfiniteDepthScaling
