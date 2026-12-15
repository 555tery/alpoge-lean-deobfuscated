/- Reading edition
Expresses the normalized logarithmic norm through the absolute algebraic norm and
establishes nonnegativity, additivity under multiplication, power scaling, and comparison
with the logarithmic house.
-/

import P.NumberFields.I.IntegralCoordinatesAndWittGraphDataPart2
import P.Arithmetic.L.LogHouseClosureProperties

noncomputable section
namespace ArithmeticCore.NumberFields.CoordDual.Data2
open NumberField Module ArithmeticCore.HeightElimination ArithmeticCore.NumberFields

namespace LogNormProperties

variable {F : Type} [Field F] [NumberField F]

theorem integerLogHeight_norm (x : 𝓞 F) (hx : x ≠ 0) :
    ArithmeticCore.integerLogHeight (Algebra.norm ℤ x) = Real.log |((Algebra.norm ℤ x : ℤ) : ℝ)| := by
  have h1 := ArithmeticCore.F.LogHouse.one_le_abs_norm_of_ne_zero2 x hx
  unfold ArithmeticCore.integerLogHeight
  rw [max_eq_right h1]

theorem log_abs_norm_eq_degree_mul_log_norm (x : 𝓞 F) (hx : x ≠ 0) :
    Real.log |((Algebra.norm ℤ x : ℤ) : ℝ)| = finrank ℚ F * logNorm2 x := by
  have hd : (0 : ℝ) < finrank ℚ F := by exact_mod_cast Module.finrank_pos
  unfold logNorm2
  rw [integerLogHeight_norm x hx, mul_div_cancel₀ _ hd.ne']

theorem logNorm_eq_log_abs_norm_div_finrank (x : 𝓞 F) (hx : x ≠ 0) :
    logNorm2 x = Real.log |((Algebra.norm ℤ x : ℤ) : ℝ)| / finrank ℚ F := by
  unfold logNorm2
  rw [integerLogHeight_norm x hx]

end LogNormProperties

open LogNormProperties in
theorem log_norm_properties : LogNormProperties := by
  intro F _ _ x y hx hy
  have hd : (0 : ℝ) < finrank ℚ F := by exact_mod_cast Module.finrank_pos
  obtain ⟨hlo, hhi⟩ := (ArithmeticCore.F.log_house_properties2 F x y).2.2.2.2.2.1 hx
  refine ⟨?_, ?_, ?_, ?_, log_abs_norm_eq_degree_mul_log_norm x hx⟩
  · rw [logNorm_eq_log_abs_norm_div_finrank x hx]
    exact div_nonneg hlo hd.le
  · rw [logNorm_eq_log_abs_norm_div_finrank x hx, div_le_iff₀ hd, mul_comm]
    exact hhi
  · rw [logNorm_eq_log_abs_norm_div_finrank x hx, logNorm_eq_log_abs_norm_div_finrank y hy,
      logNorm_eq_log_abs_norm_div_finrank (x * y) (mul_ne_zero hx hy), ← add_div, map_mul,
      Int.cast_mul, abs_mul, Real.log_mul]
    · exact abs_ne_zero.mpr (Int.cast_ne_zero.mpr (Algebra.norm_ne_zero_iff.mpr hx))
    · exact abs_ne_zero.mpr (Int.cast_ne_zero.mpr (Algebra.norm_ne_zero_iff.mpr hy))
  · intro k
    rw [logNorm_eq_log_abs_norm_div_finrank x hx, logNorm_eq_log_abs_norm_div_finrank (x ^ k) (pow_ne_zero k hx),
        map_pow, Int.cast_pow, abs_pow, Real.log_pow,
      mul_div_assoc]

end ArithmeticCore.NumberFields.CoordDual.Data2
