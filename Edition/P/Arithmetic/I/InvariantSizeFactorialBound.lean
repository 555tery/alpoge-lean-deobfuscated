/- Reading edition
Bounds the logarithmic and polynomial contributions to the tangent height error by the
sixth power of (d + 3)! when s ≤ d.
-/

import P.Arithmetic.P.PlaceCostMinorFramework

noncomputable section
namespace ArithmeticCore.UniformExplicitBoundsForm
open ArithmeticCore.One

namespace InvariantSizeConstantBound

theorem log_degree_factor_le_five_mul {d : ℕ} (hd : 1 ≤ d) : Real.log (4 * d * 4 ^ d) ≤ 5 * d := by
  have h4 : Real.log 4 ≤ 2 := by
    have : Real.log 4 = 2 * Real.log 2 := by
      rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.log_pow]; norm_num
    rw [this]
    linarith [Real.log_two_lt_d9]
  have hdPos : (0 : ℝ) < d := by exact_mod_cast hd
  have hd' : (1 : ℝ) ≤ d := by exact_mod_cast hd
  rw [Real.log_mul (by positivity) (by positivity), Real.log_mul (by norm_num) (by positivity), Real.log_pow]
  have := Real.log_le_self (Nat.cast_nonneg d : (0 : ℝ) ≤ d)
  have hLog4Bound : (d : ℝ) * Real.log 4 ≤ d * 2 := mul_le_mul_of_nonneg_left h4 hdPos.le
  linarith

theorem log_degree_factor_nonneg {d : ℕ} (hd : 1 ≤ d) : 0 ≤ Real.log (4 * d * 4 ^ d) := by
  have hd' : (1 : ℝ) ≤ d := by exact_mod_cast hd
  have : (1 : ℝ) ≤ 4 ^ d := one_le_pow₀ (by norm_num)
  exact Real.log_nonneg (by nlinarith)

theorem degree_error_le_factorial_sixth_pow {d : ℕ} : d * (2 + 10 * (d + 1) ^ 3 + 5 * d ^ 2) + d.factorial ≤ (d + 3).factorial ^ 6 := by
  have hSixLeFact : 6 ≤ (d + 3).factorial := by
    have := Nat.factorial_le (show 3 ≤ d + 3 by omega)
    rwa [show Nat.factorial 3 = 6 by rfl] at this
  have hDLeFact : d + 1 ≤ (d + 3).factorial := (by omega : d + 1 ≤ d + 3).trans (Nat.self_le_factorial _)
  have hfN : d.factorial ≤ (d + 3).factorial := Nat.factorial_le (by omega)
  generalize (d + 3).factorial = N at hSixLeFact hDLeFact hfN ⊢
  have hCubeLe : (d + 1) ^ 3 ≤ N ^ 3 := Nat.pow_le_pow_left hDLeFact 3
  have hSqLe : d ^ 2 ≤ N ^ 2 := Nat.pow_le_pow_left (by omega) 2
  have hPolyLe : 2 + 10 * (d + 1) ^ 3 + 5 * d ^ 2 ≤ 17 * N ^ 3 := by
    have : 1 ≤ N ^ 2 := Nat.one_le_pow _ _ (by omega)
    have : N ^ 2 ≤ N ^ 3 := Nat.pow_le_pow_right (by omega) (by norm_num)
    omega
  have hMulLe : d * (2 + 10 * (d + 1) ^ 3 + 5 * d ^ 2) ≤ N * (17 * N ^ 3) :=
    Nat.mul_le_mul (by omega) hPolyLe
  have hNLePow4 : N ≤ N ^ 4 := Nat.le_self_pow (by norm_num) N
  have h18Pow4Le : 18 * N ^ 4 ≤ N ^ 6 := by
    calc 18 * N ^ 4 ≤ (N * N) * N ^ 4 := Nat.mul_le_mul_right _ (by nlinarith)
      _ = N ^ 6 := by ring
  have e : N * (17 * N ^ 3) = 17 * N ^ 4 := by ring
  omega

end InvariantSizeConstantBound

open InvariantSizeConstantBound in
theorem log_error_le_invariant_size : InvariantSizeConstantBound := by
  intro d s hs
  rcases Nat.eq_zero_or_pos d with rfl | hd
  · obtain rfl : s = 0 := by omega
    simp [factorialBound]
  have hd' : (1 : ℝ) ≤ d := by exact_mod_cast hd
  have hs' : (s : ℝ) ≤ d := by exact_mod_cast hs
  have hK := log_degree_factor_le_five_mul hd
  have hK0 := log_degree_factor_nonneg hd
  have hA : 2 + 10 * ((d : ℝ) + 1) ^ 3 + d * Real.log (4 * d * 4 ^ d) ≤ 2 + 10 * ((d : ℝ) + 1) ^ 3 + 5 * d ^ 2 := by
    have := mul_le_mul_of_nonneg_left hK (by linarith : (0 : ℝ) ≤ d)
    nlinarith
  have hExprNonneg : 0 ≤ 2 + 10 * ((d : ℝ) + 1) ^ 3 + d * Real.log (4 * d * 4 ^ d) :=
    add_nonneg (by positivity) (mul_nonneg (Nat.cast_nonneg d) hK0)
  have a1 := mul_le_mul hs' hA hExprNonneg (by linarith)
  have hfac : Real.log s.factorial ≤ d.factorial := by
    refine (Real.log_le_self (Nat.cast_nonneg _)).trans ?_
    exact_mod_cast Nat.factorial_le hs
  have key : ((d * (2 + 10 * (d + 1) ^ 3 + 5 * d ^ 2) + d.factorial : ℕ) : ℝ) ≤ (factorialBound d : ℝ) := by
    unfold factorialBound
    exact_mod_cast degree_error_le_factorial_sixth_pow
  push_cast at key
  linarith

end ArithmeticCore.UniformExplicitBoundsForm
