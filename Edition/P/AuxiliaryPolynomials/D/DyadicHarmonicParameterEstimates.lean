/- Reading edition
Combines a lower bound for harmonic numbers at powers of two with explicit exponential and
logarithmic estimates to verify parameter inequalities for t ≥ 5.
-/

import P.AuxiliaryPolynomials.W.WeightedExponentCountingEstimates

open Real

namespace ArithmeticCore.AuxiliaryPolynomials

lemma log_two_mul_add_half_lt_harmonic (h : ℕ) : (h : ℝ) * log 2 + 1 / 2 < harmonic (2 ^ h) := by
  have hγ := eulerMascheroniConstant_lt_eulerMascheroniSeq' (2 ^ h)
  have hEulerGt := one_half_lt_eulerMascheroniConstant
  simp only [eulerMascheroniSeq', pow_eq_zero_iff', OfNat.ofNat_ne_zero, ne_eq, false_and,
    ite_false] at hγ
  push_cast at hγ
  rw [Real.log_pow] at hγ
  linarith

lemma two_pow_mul_exp_eq (h : ℕ) : (2 : ℝ) ^ h * exp (-((h : ℝ) + 3) * log 2) = 1 / 8 := by
  have e2 : (2 : ℝ) ^ h = exp (h * log 2) := by rw [exp_nat_mul, exp_log two_pos]
  have hProduct4 : (3 : ℝ) * log 2 = log 8 := by
    rw [show (8 : ℝ) = 2 ^ 3 by norm_num, Real.log_pow]; norm_num
  rw [e2, ← exp_add, show (h : ℝ) * log 2 + -((h : ℝ) + 3) * log 2 = -(3 * log 2) by ring, hProduct4,
    exp_neg, exp_log (by norm_num)]
  norm_num

lemma exp_neg_log_two_div_four_le : exp (-log 2 / 4) ≤ 0.8409 := by
  have hpos := exp_pos (-log 2 / 4)
  have h4 : exp (-log 2 / 4) ^ 4 = 1 / 2 := by
    rw [← exp_nat_mul, show ((4 : ℕ) : ℝ) * (-log 2 / 4) = -log 2 by push_cast; ring, exp_neg,
      exp_log two_pos]
    norm_num
  by_contra hlt
  replace hlt := not_le.mp hlt
  have : (0.8409 : ℝ) ^ 4 < exp (-log 2 / 4) ^ 4 := by gcongr
  rw [h4] at this
  norm_num at this

lemma neg_log_one_sub_exp_le3 : -log (1 - exp (-log 2 / 4)) ≤ 3 * log 2 - 0.2143 := by
  have ha := exp_neg_log_two_div_four_le
  have hu : (0.1591 : ℝ) ≤ 1 - exp (-log 2 / 4) := by linarith
  have hPos : 0 < 1 - exp (-log 2 / 4) := by linarith
  have hinv : (8 * (1 - exp (-log 2 / 4)))⁻¹ ≤ (8 * (0.1591 : ℝ))⁻¹ := by gcongr
  have hlog := log_le_sub_one_of_pos (inv_pos.mpr (by positivity : (0 : ℝ) < 8 * (1 - exp (-log 2 / 4))))
  rw [log_inv, log_mul (by norm_num) hPos.ne', show (8 : ℝ) = 2 ^ 3 by norm_num, Real.log_pow] at hlog
  norm_num at hinv hlog ⊢
  linarith

theorem explicitHarmonicInequality : harmonicBalanceInstance := by
  intro h t ht
  have hl : 0 < log 2 := log_pos one_lt_two
  have hLogTwo := log_two_lt_d9
  have hPos12 : (5 : ℝ) ≤ t := by exact_mod_cast ht
  set ℓ := log 2 with hℓ
  have hD : -((4 * t * (h + 3) : ℕ) : ℝ) / (4 * t / ℓ) = -((h : ℝ) + 3) * ℓ := by
    field_simp; push_cast; ring
  have hi : -((t : ℕ) : ℝ) / (4 * t / ℓ) = -ℓ / 4 := by field_simp
  have hTi : 4 * (t : ℝ) / ℓ / t = 4 / ℓ := by field_simp
  have hH := log_two_mul_add_half_lt_harmonic h
  have hx := neg_log_one_sub_exp_le3
  set s := ℓ⁻¹ with hs
  have hInvMul : s * ℓ = 1 := inv_mul_cancel₀ hl.ne'
  have hs0 : 1.44269 ≤ s := by
    rw [hs, le_inv_comm₀ (by norm_num) hl]; norm_num at hLogTwo ⊢; linarith
  have hT : 4 * (t : ℝ) / ℓ = 4 * t * s := by rw [hs]; ring
  have hA : 4 * (t : ℝ) * s * (harmonic (2 ^ h) : ℝ) ≥ 4 * t * h + 2 * t * s := by
    have : 4 * (t : ℝ) * s * ((harmonic (2 ^ h) : ℝ) - (h * ℓ + 1 / 2)) ≥ 0 :=
      mul_nonneg (by positivity) (by linarith)
    have e : 4 * (t : ℝ) * s * ((harmonic (2 ^ h) : ℝ) - (h * ℓ + 1 / 2)) =
        4 * t * s * (harmonic (2 ^ h) : ℝ) - (4 * t * h + 2 * t * s) := by
      linear_combination (-4 * (t : ℝ) * h) * hInvMul
    linarith
  have hB : 4 * (t : ℝ) * s * (-log (1 - exp (-ℓ / 4))) ≤ 12 * t - 0.8572 * t * s := by
    have : 4 * (t : ℝ) * s * (-log (1 - exp (-ℓ / 4)) - (3 * ℓ - 0.2143)) ≤ 0 := by
      apply mul_nonpos_of_nonneg_of_nonpos (by positivity); linarith
    have e : 4 * (t : ℝ) * s * (-log (1 - exp (-ℓ / 4)) - (3 * ℓ - 0.2143)) =
        4 * t * s * (-log (1 - exp (-ℓ / 4))) - (12 * t - 0.8572 * t * s) := by
      linear_combination (-12 * (t : ℝ)) * hInvMul
    linarith
  unfold HarmonicDegreeBound exponentialTail
  have hPowExpEq : ((2 : ℕ) : ℝ) ^ h * exp (-((h : ℝ) + 3) * ℓ) = 1 / 8 := by
    rw [Nat.cast_two]; exact two_pow_mul_exp_eq h
  rw [hD, hi, hTi, hT, Nat.cast_pow, hPowExpEq, show 4 / ℓ = 4 * s by ring]
  have hProdBound : 0 ≤ (s - 1.44269) * (2.32145 * t - 1.5) := by
    apply mul_nonneg <;> linarith
  push_cast
  nlinarith

end ArithmeticCore.AuxiliaryPolynomials
