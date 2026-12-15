/- Reading edition
Bounds log |4A³ + 27B²| by six times the logarithmic coefficient height and transfers a
lower bound with its constant divided by six.
-/

module
public import P.Consequences.H.HeightLowerBoundRoadmap

@[expose] public section

namespace ArithmeticResults

private lemma abs_discr_term_le_height_base_pow_six (A B : ℤ) :
    |(shortDiscriminantFactor A B : ℝ)| ≤ (max (max ((|A| : ℝ) ^ 3) ((B : ℝ) ^ 2)) 2) ^ 6 := by
  set M := max (max ((|A| : ℝ) ^ 3) ((B : ℝ) ^ 2)) 2
  have h1 : (|A| : ℝ) ^ 3 ≤ M := le_trans (le_max_left _ _) (le_max_left _ _)
  have h2 : (B : ℝ) ^ 2 ≤ M := le_trans (le_max_right _ _) (le_max_left _ _)
  have h3 : (2 : ℝ) ≤ M := le_max_right _ _
  have hD : |(shortDiscriminantFactor A B : ℝ)| ≤ 4 * (|A| : ℝ) ^ 3 + 27 * (B : ℝ) ^ 2 := by
    unfold shortDiscriminantFactor
    push_cast
    calc |4 * (A : ℝ) ^ 3 + 27 * (B : ℝ) ^ 2| ≤ |4 * (A : ℝ) ^ 3| + |27 * (B : ℝ) ^ 2| :=
          abs_add_le _ _
      _ = 4 * |(A : ℝ)| ^ 3 + 27 * (B : ℝ) ^ 2 := by
          rw [abs_mul, abs_mul, abs_pow, abs_of_nonneg (sq_nonneg (B : ℝ))]
          norm_num
  have h32 : (32 : ℝ) ≤ M ^ 5 := by
    calc (32 : ℝ) = 2 ^ 5 := by norm_num
      _ ≤ M ^ 5 := pow_le_pow_left₀ (by norm_num) h3 5
  calc |(shortDiscriminantFactor A B : ℝ)| ≤ 4 * (|A| : ℝ) ^ 3 + 27 * (B : ℝ) ^ 2 := hD
    _ ≤ 32 * M := by linarith
    _ ≤ M ^ 5 * M := by nlinarith
    _ = M ^ 6 := by ring

private lemma log_discr_term_le_six_mul_height (A B : ℤ) (hD : shortDiscriminantFactor A B ≠ 0) :
    Real.log |(shortDiscriminantFactor A B : ℝ)| ≤ 6 * shortCurveHeight A B := by
  have hpos : 0 < |(shortDiscriminantFactor A B : ℝ)| := abs_pos.mpr (by exact_mod_cast hD)
  calc Real.log |(shortDiscriminantFactor A B : ℝ)|
      ≤ Real.log ((max (max ((|A| : ℝ) ^ 3) ((B : ℝ) ^ 2)) 2) ^ 6) :=
        Real.log_le_log hpos (abs_discr_term_le_height_base_pow_six A B)
    _ = 6 * shortCurveHeight A B := by
        rw [Real.log_pow, shortCurveHeight]
        norm_num

theorem discr_bound_of_coefficient_bound : ScaledLowerBoundStep := by
  rintro c ⟨hc, h⟩
  refine ⟨by positivity, fun A B hD hR P hP => ?_⟩
  calc c / 6 * Real.log |(shortDiscriminantFactor A B : ℝ)| ≤ c / 6 * (6 * shortCurveHeight A B) :=
        mul_le_mul_of_nonneg_left (log_discr_term_le_six_mul_height A B hD) (by positivity)
    _ = c * shortCurveHeight A B := by ring
    _ ≤ canonicalHeight4 P := h A B hD hR P hP

end ArithmeticResults

end
