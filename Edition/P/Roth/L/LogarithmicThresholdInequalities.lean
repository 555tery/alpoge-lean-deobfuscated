/- Reading edition
Proves a real inequality dominating linear plus logarithmic growth by a linear term and
applies it to establish multi-parameter numerical threshold bounds for height and degree
parameters.
-/

module
public import P.Roth.P.PolynomialExponentialSumBounds
public import P.Roth.L.LogarithmicSelfBoundInversion

@[expose] public section

noncomputable section
namespace ArithmeticCore.Roth2.Subspace2

private theorem linear_add_log_lt_self {B₁ B₂ X k : ℝ} (h₁ : 0 ≤ B₁) (h₂ : 0 ≤ B₂) (hX : 1 ≤ X)
    (hk : (2 * B₁ + B₂ ^ 2 + 1) * X ≤ k) : B₁ * X + B₂ * Real.log (k + 1) < k := by
  by_contra h
  push_neg at h
  have hkReal : 0 ≤ k := le_trans (mul_nonneg (by positivity) (by linarith)) hk
  have hab := le_of_le_add_mul_log k (B₁ * X) B₂ hkReal h₂ h
  have h3 := mul_le_mul_of_nonneg_left hX (sq_nonneg B₂)
  linarith

theorem exponent_height_threshold_ineq : exponentialSumErrorEstimate := by
  intro a s c n e d t m k X E Y ha hy N hA hak hd hm1 hmn hX hE hY hIndep3 hScaleBound37 hhy hkBound6 hN
  have hA' : (exponentialSumErrorThreshold s c n e d t : ℝ) ≤ a := by exact_mod_cast hA
  simp only [exponentialSumErrorThreshold] at hA'
  push_cast at hA'
  have hc : (0 : ℝ) < c := by
    rcases Nat.eq_zero_or_pos c with h | h
    · norm_num [h] at hScaleBound37
    · exact_mod_cast h
  have hUpperBound10 : 0 < ha := by
    by_contra h
    push_neg at h
    have := mul_le_mul_of_nonneg_left h hc.le
    rw [mul_zero] at this
    linarith
  have hXZero : (0 : ℝ) ≤ X := by linarith
  have ht : (0 : ℝ) ≤ t := Nat.cast_nonneg t
  have hD : (1 : ℝ) ≤ d := by exact_mod_cast hd
  have hM : (1 : ℝ) ≤ m := by exact_mod_cast hm1
  have hMN : (m : ℝ) ≤ n := by exact_mod_cast hmn
  have hQ : (1 : ℝ) ≤ n := le_trans hM hMN
  have he : (0 : ℝ) ≤ e := Nat.cast_nonneg e
  have hs : (0 : ℝ) ≤ s := Nat.cast_nonneg s
  have haBound4 : (0 : ℝ) ≤ (a : ℝ) * X := mul_nonneg (Nat.cast_nonneg a) hXZero
  have hkReal : 0 ≤ k := le_trans haBound4 hak
  have hL : 0 ≤ Real.log (k + 1) := Real.log_nonneg (by linarith)
  have hPCubeBound : (1 : ℝ) ≤ (n : ℝ) ^ 3 := one_le_pow₀ hQ
  have hCubicThreshold : (2 * (6 * (c : ℝ) * (t + 1) * d * (n : ℝ) ^ 3 * (1 + e)) +
      (6 * (c : ℝ) * (t + 1) * d * (n : ℝ) ^ 3 * e) ^ 2 + 1) * X ≤ k := by
    refine le_trans (mul_le_mul_of_nonneg_right ?_ hXZero) hak
    have h1 : (0 : ℝ) ≤ (c : ℝ) * s + 2 * c * (1 + e) := by positivity
    linarith [sq_nonneg (2 * (c : ℝ) * e)]
  have hLinearThreshold : (2 * ((c : ℝ) * s + 2 * c * (1 + e)) + (2 * (c : ℝ) * e) ^ 2 + 1) * X ≤ k := by
    refine le_trans (mul_le_mul_of_nonneg_right ?_ hXZero) hak
    have h1 : (0 : ℝ) ≤ 6 * (c : ℝ) * (t + 1) * d * (n : ℝ) ^ 3 * (1 + e) := by positivity
    linarith [sq_nonneg (6 * (c : ℝ) * (t + 1) * d * (n : ℝ) ^ 3 * e)]
  have hCubicEstimate := linear_add_log_lt_self (by positivity) (by positivity) hX hCubicThreshold
  have hLinearEstimate := linear_add_log_lt_self (by positivity) (by positivity) hX hLinearThreshold
  refine ⟨fun h2 => ?_, ?_⟩
  ·
    have hk := hkBound6 h2
    have hEstimateAux : 2 * (c : ℝ) * E ≤ 2 * c * ((1 + e) * X + e * Real.log (k + 1)) :=
      mul_le_mul_of_nonneg_left (by linarith) (by positivity)
    have : (c : ℝ) * (s * X) < c * hy := by linarith
    exact lt_of_mul_lt_mul_left this hc.le
  ·
    have hZPos : 0 ≤ E + Y := by linarith
    have hG : (0 : ℝ) < c * (t + 1) := by positivity
    have hScaleAux15 : 6 * ((c : ℝ) * (t + 1)) * (d * (n : ℝ) ^ 3 * (E + Y)) ≤ k := by
      have := mul_le_mul_of_nonneg_left hIndep3
        (by positivity : (0 : ℝ) ≤ 6 * (c : ℝ) * (t + 1) * d * (n : ℝ) ^ 3)
      linarith
    have hqPos2 : 0 ≤ k * ha := mul_nonneg hkReal hUpperBound10.le
    have hden : (((4 * d * (t + 1) : ℕ) : ℝ) + 1) = 4 * (d : ℝ) * (t + 1) + 1 := by push_cast; ring
    rw [hden]
    have hDenAux : (0 : ℝ) < 4 * (d : ℝ) * (t + 1) + 1 := by positivity
    have hp₁ : (d : ℝ) * hy / (4 * (d : ℝ) * (t + 1) + 1) ≤ k * ha / (4 * (t + 1)) + m * E := by
      rw [div_le_iff₀ hDenAux]
      have h1 : (d : ℝ) * hy ≤ d * (k * ha + m * E) := mul_le_mul_of_nonneg_left hhy (by linarith)
      have h2 : (m : ℝ) * E * d ≤ m * E * (4 * (d : ℝ) * (t + 1) + 1) :=
        mul_le_mul_of_nonneg_left (by linarith [mul_nonneg (by linarith : (0:ℝ) ≤ d) ht]) (by positivity)
      have h3 : k * ha / (4 * (t + 1)) * (4 * (d : ℝ) * (t + 1) + 1) =
          d * (k * ha) + k * ha / (4 * (t + 1)) := by
        field_simp
      have h4 : 0 ≤ k * ha / (4 * (t + 1)) := by positivity
      linarith
    have hch : ((m.choose 2 : ℕ) : ℝ) ≤ (m : ℝ) ^ 2 / 2 := by
      rw [Nat.cast_choose_two ℝ m]
      have hm0 : (0 : ℝ) ≤ m := by linarith
      linarith [show (m : ℝ) * ((m : ℝ) - 1) = (m : ℝ) ^ 2 - m by ring]
    have hProdEstimate : (0 : ℝ) ≤ ((m.choose 2 : ℕ) : ℝ) := Nat.cast_nonneg _
    have hp₂ : ((m.choose 2 : ℕ) : ℝ) * N ≤ 2 * d * (m : ℝ) ^ 3 * (E + Y) := by
      have h1 := mul_le_mul_of_nonneg_left hN hProdEstimate
      have h2 := mul_le_mul_of_nonneg_right hch
        (by positivity : (0 : ℝ) ≤ 4 * d * m * (E + Y))
      linarith
    have hM3 : (m : ℝ) ^ 3 ≤ (n : ℝ) ^ 3 := pow_le_pow_left₀ (by linarith) hMN 3
    have hp₃ : (d : ℝ) * E + m * E + 2 * d * (m : ℝ) ^ 3 * (E + Y) ≤ 4 * (d * (n : ℝ) ^ 3 * (E + Y)) := by
      have hMono17 : (E + Y) * 1 ≤ (E + Y) * (n : ℝ) ^ 3 := mul_le_mul_of_nonneg_left hPCubeBound hZPos
      have h1 : (d : ℝ) * E ≤ d * (E + Y) := mul_le_mul_of_nonneg_left (by linarith) (by linarith)
      have hFirst : (d : ℝ) * ((E + Y) * 1) ≤ d * ((E + Y) * (n : ℝ) ^ 3) :=
        mul_le_mul_of_nonneg_left hMono17 (by linarith)
      have hQLe3 : (n : ℝ) ≤ (n : ℝ) ^ 3 := le_self_pow₀ hQ (by norm_num)
      have hDEq : (m : ℝ) ≤ d * (n : ℝ) ^ 3 := by
        have := mul_le_mul_of_nonneg_right hD (by positivity : (0 : ℝ) ≤ (n : ℝ) ^ 3)
        linarith
      have h2 : (m : ℝ) * E ≤ d * (n : ℝ) ^ 3 * (E + Y) :=
        mul_le_mul hDEq (by linarith) hE (by positivity)
      have h3 := mul_le_mul_of_nonneg_left hM3 (by positivity : (0 : ℝ) ≤ 2 * d * (E + Y))
      linarith
    have hp₄ : 4 * ((d : ℝ) * (n : ℝ) ^ 3 * (E + Y)) ≤ 2 / 3 * (k / (c * (t + 1))) := by
      rw [mul_div_assoc', le_div_iff₀ hG]
      linarith
    have hDivBound4 : k / (c * (t + 1)) ≤ k * ha / (t + 1) := by
      rw [div_le_div_iff₀ hG (by positivity)]
      have := mul_le_mul_of_nonneg_left hScaleBound37 (by positivity : (0 : ℝ) ≤ k * (t + 1))
      linarith
    have hp₆ : k * ha / (4 * ((t : ℝ) + 1)) = 1 / 4 * (k * ha / (t + 1)) := by
      rw [one_div_mul_eq_div, div_div, mul_comm ((t : ℝ) + 1) 4]
    have hDivEq6 : 1 / ((t : ℝ) + 1) * k * ha = k * ha / (t + 1) := by
      rw [one_div_mul_eq_div, div_mul_eq_mul_div]
    have hQuotientNonneg2 : 0 ≤ k * ha / (t + 1) := by positivity
    rw [hDivEq6]
    linarith

end ArithmeticCore.Roth2.Subspace2
