/- Reading edition
Proves elementary logarithm inequalities such as log y ≤ log c + y/c − 1 and a log q bound
for primes q ≤ 2X¹⁰, then derives prime and offset logarithm bounds from height recursion.
-/

import P.NumberFields.E.ExtendedRelationArithmeticRequirements

noncomputable section
namespace ArithmeticCore.NumberFields.PositivelyHomogeneous
open NumberField Module
open ArithmeticCore.E.PositivelyHomogeneous (hSecondCoord weightDenominator smallSlack)

namespace PrimeLogBounds

theorem log_le_log_add_div_sub_one (y c : ℝ) (hy : 0 < y) (hc : 0 < c) :
    Real.log y ≤ Real.log c + y / c - 1 := by
  have h := Real.log_le_sub_one_of_pos (div_pos hy hc)
  rw [Real.log_div hy.ne' hc.ne'] at h
  linarith

theorem mul_log_le_sub_of_four_mul_sq_le (a X : ℝ) (ha : 1 ≤ a) (hX : 4 * a ^ 2 ≤ X) : a * Real.log X ≤ X - 2 * a := by
  have ha0 : 0 < a := by linarith
  have hXPos10 : 0 < X := by nlinarith
  have h1 := log_le_log_add_div_sub_one X (2 * a) hXPos10 (by linarith)
  have h2 := Real.log_le_sub_one_of_pos (show 0 < 2 * a by linarith)
  have h3 : a * (X / (2 * a)) = X / 2 := by field_simp
  calc a * Real.log X ≤ a * (Real.log (2 * a) + X / (2 * a) - 1) :=
        mul_le_mul_of_nonneg_left h1 ha0.le
    _ = a * Real.log (2 * a) + X / 2 - a := by rw [mul_sub, mul_add, h3, mul_one]
    _ ≤ a * (2 * a - 1) + X / 2 - a := by nlinarith [mul_le_mul_of_nonneg_left h2 ha0.le]
    _ ≤ X - 2 * a := by nlinarith

theorem div_ten_mul_log_prime_le (a X : ℝ) (q : ℕ) (ha : 1 ≤ a) (hX : 4 * a ^ 2 ≤ X) (hq : q.Prime)
    (hqX : (q : ℝ) ≤ 2 * X ^ 10) : a / 10 * Real.log q ≤ X := by
  have hXPos10 : 0 < X := by nlinarith
  have hqPos : (0 : ℝ) < q := by exact_mod_cast hq.pos
  have hl : Real.log q ≤ Real.log 2 + 10 * Real.log X := by
    calc Real.log q ≤ Real.log (2 * X ^ 10) := Real.log_le_log hqPos hqX
      _ = Real.log 2 + 10 * Real.log X := by
        rw [Real.log_mul (by norm_num) (by positivity), Real.log_pow]
        push_cast
        ring
  have h2 : Real.log 2 ≤ 1 := by
    have := Real.log_le_sub_one_of_pos (show (0 : ℝ) < 2 by norm_num)
    linarith
  have hm := mul_log_le_sub_of_four_mul_sq_le a X ha hX
  calc a / 10 * Real.log q ≤ a / 10 * (1 + 10 * Real.log X) := by
        apply mul_le_mul_of_nonneg_left _ (by linarith)
        linarith
    _ = a / 10 + a * Real.log X := by ring
    _ ≤ X := by linarith

theorem log_three_add_offset_le (F : Type) [Field F] [NumberField F] (h0 : 0 ≤ logRootDiscriminant F) :
    Real.log (3 + rootDiscriminantScale F) ≤ 4 * (1 + Real.log (finrank ℚ F) + logRootDiscriminant F) := by
  have hd : (1 : ℝ) ≤ finrank ℚ F := by exact_mod_cast Module.finrank_pos
  have he : 1 ≤ Real.exp (logRootDiscriminant F) := Real.one_le_exp h0
  have hde : 1 ≤ (finrank ℚ F : ℝ) ^ 2 * Real.exp (logRootDiscriminant F) :=
    one_le_mul_of_one_le_of_one_le (one_le_pow₀ hd) he
  have hpos : 0 < (finrank ℚ F : ℝ) := by linarith
  have hle : 3 + rootDiscriminantScale F ≤ 5 * (finrank ℚ F : ℝ) ^ 2 * Real.exp (logRootDiscriminant F) := by
    unfold rootDiscriminantScale
    nlinarith
  have h5 : Real.log 5 ≤ 4 := by
    have := Real.log_le_sub_one_of_pos (show (0 : ℝ) < 5 by norm_num)
    linarith
  have hLogBound28 : 0 ≤ Real.log (finrank ℚ F) := Real.log_nonneg hd
  calc Real.log (3 + rootDiscriminantScale F)
        ≤ Real.log (5 * (finrank ℚ F : ℝ) ^ 2 * Real.exp (logRootDiscriminant F)) :=
        Real.log_le_log (by unfold rootDiscriminantScale; positivity) hle
    _ = Real.log 5 + 2 * Real.log (finrank ℚ F) + logRootDiscriminant F := by
        rw [Real.log_mul (by positivity) (Real.exp_pos _).ne', Real.log_mul (by norm_num) (by positivity),
          Real.log_pow, Real.log_exp]
        push_cast
        ring
    _ ≤ 4 * (1 + Real.log (finrank ℚ F) + logRootDiscriminant F) := by linarith

end PrimeLogBounds

open PrimeLogBounds in
theorem prime_log_and_offset_bounds : primeLogBoundsOfHeightRecursion := by
  intro hT F _ _ k Q' q J hk hQPrime hq hJ
  obtain ⟨hTSpec, -, hB, hBc, -⟩ := hT F
  have hOneLeK : (1 : ℝ) ≤ k := by exact_mod_cast hk
  have hOneLeKPowEight : (1 : ℝ) ≤ (k : ℝ) ^ 8 := one_le_pow₀ hOneLeK
  have hQNonneg : (0 : ℝ) ≤ Q' := Nat.cast_nonneg _
  set a : ℝ := 10 ^ 4 * (k : ℝ) ^ 8 * (Q' + 1) with ha
  have hCastSqEq : (((10 ^ 4 * k ^ 8 * (Q' + 1)) ^ 2 : ℕ) : ℝ) = a ^ 2 := by rw [ha]; push_cast; ring
  have hScaledQLeA : 10 ^ 4 * (Q' + 1) ≤ a := by rw [ha]; nlinarith
  have hASqLeJ : a ^ 2 ≤ J := hCastSqEq ▸ (hB _).trans hQPrime
  have hJPos : 0 < J := by nlinarith
  have hCastEq : ((weightDenominator k : ℕ) : ℝ) = 4 * k := by simp [weightDenominator]
  have hCardBoundCast : ((hSecondCoord k : ℕ) : ℝ) = 1000 * (k : ℝ) ^ 8 := by simp [hSecondCoord]
  have hDenominatorMulJ : (weightDenominator k : ℝ) * J = 4 * k * J := by rw [hCastEq]
  have hJLeDenominatorMulJ : J ≤ (weightDenominator k : ℝ) * J := by rw [hDenominatorMulJ]; nlinarith
  have hFourASqLeScaledJ : 4 * a ^ 2 ≤ (weightDenominator k : ℝ) * J := by rw [hDenominatorMulJ]; nlinarith
  have hLogQPos : 0 < Real.log q := Real.log_pos (by exact_mod_cast hq.one_lt)
  have hScaledEstimate := div_ten_mul_log_prime_le a ((weightDenominator k : ℝ) * J) q (by nlinarith) hFourASqLeScaledJ hq hJ
  have hCardMulEqDivTen : (hSecondCoord k : ℝ) * (Q' + 1) = a / 10 := by rw [hCardBoundCast, ha]; ring
  refine ⟨hJPos, hLogQPos, by rw [hCardMulEqDivTen]; exact hScaledEstimate, ?_, ?_, ?_⟩
  · have h1 : 1000 * (k : ℝ) ^ 8 * Real.log q ≤ 4 * k * J := by
      have hle : 1000 * (k : ℝ) ^ 8 ≤ a / 10 := by rw [ha]; nlinarith
      calc 1000 * (k : ℝ) ^ 8 * Real.log q ≤ a / 10 * Real.log q :=
            mul_le_mul_of_nonneg_right hle hLogQPos.le
        _ ≤ (weightDenominator k : ℝ) * J := hScaledEstimate
        _ = 4 * k * J := hDenominatorMulJ
    have h2 : 4 * (k : ℝ) * J ≤ 25 * (k : ℝ) ^ 2 * J := by nlinarith
    have h3 : 40 * (k : ℝ) ^ 6 * Real.log q ≤ J := by
      have hpos : 0 < 25 * (k : ℝ) ^ 2 := by positivity
      by_contra hc
      rw [not_le] at hc
      have := mul_lt_mul_of_pos_left hc hpos
      nlinarith
    rw [smallSlack, div_mul_eq_mul_div, one_mul, le_div_iff₀ (by positivity)]
    linarith
  · have hle : (Q' : ℝ) ≤ a / 10 := by rw [ha]; nlinarith
    calc (Q' : ℝ) * Real.log q ≤ a / 10 * Real.log q := mul_le_mul_of_nonneg_right hle hLogQPos.le
      _ ≤ (weightDenominator k : ℝ) * J := hScaledEstimate
  · have hr := log_three_add_offset_le F hTSpec
    have hc := hBc ((10 ^ 4 * k ^ 8 * (Q' + 1)) ^ 2) 1 (Nat.one_le_iff_ne_zero.mpr (by positivity))
    rw [hCastSqEq, pow_one] at hc
    have hd : (1 : ℝ) ≤ finrank ℚ F := by exact_mod_cast Module.finrank_pos
    have hLogBound28 : 0 ≤ Real.log (finrank ℚ F) := Real.log_nonneg hd
    have hFieldSumLeSelf : 1 + Real.log (finrank ℚ F) + logRootDiscriminant F ≤
        (1 + Real.log (finrank ℚ F) + logRootDiscriminant F) := by nlinarith
    have hFourQLeASq : 4 * (Q' : ℝ) ≤ a ^ 2 := by nlinarith
    have hS : 0 ≤ 1 + Real.log (finrank ℚ F) + logRootDiscriminant F := by linarith
    calc (Q' : ℝ) * Real.log (3 + rootDiscriminantScale F)
          ≤ Q' * (4 * (1 + Real.log (finrank ℚ F) + logRootDiscriminant F)) :=
          mul_le_mul_of_nonneg_left hr hQNonneg
      _ = 4 * Q' * (1 + Real.log (finrank ℚ F) + logRootDiscriminant F) := by ring
      _ ≤ a ^ 2 * (1 + Real.log (finrank ℚ F) + logRootDiscriminant F) :=
          mul_le_mul hFourQLeASq hFieldSumLeSelf hS (by positivity)
      _ ≤ parameterBound4 ((10 ^ 4 * k ^ 8 * (Q' + 1)) ^ 2) F := hc
      _ ≤ J := hQPrime
      _ ≤ (weightDenominator k : ℝ) * J := hJLeDenominatorMulJ

end ArithmeticCore.NumberFields.PositivelyHomogeneous
