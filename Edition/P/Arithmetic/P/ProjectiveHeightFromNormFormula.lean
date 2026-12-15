/- Reading edition
Derives the projective height formula from the quotient height formula by expressing the
logarithmic norm as a weighted sum over infinite places.
-/

import P.Arithmetic.B.BinaryFormHeightAndShearStatements

noncomputable section
namespace ArithmeticCore.Gadget
open NumberField Module ArithmeticCore.HeightElimination ArithmeticCore.F

namespace ProjectiveHeightFromQuotientFormula

variable {F : Type} [Field F] [NumberField F]

theorem sum_weighted_log_place_eq_log_norm (y : 𝓞 F) (hy : y ≠ 0) :
    ∑ w : InfinitePlace F, (w.mult : ℝ) * Real.log (w (y : F)) = logNorm2 y := by
  have hy' : (y : F) ≠ 0 := by exact_mod_cast hy
  have h1 := InfinitePlace.prod_eq_abs_norm (y : F)
  have h2 : ((Algebra.norm ℤ y : ℤ) : ℚ) = Algebra.norm ℚ (y : F) := Algebra.coe_norm_int y
  rw [← h2] at h1
  push_cast at h1
  unfold logNorm2
  rw [← h1, Real.log_prod (fun w _ => pow_ne_zero _ (InfinitePlace.pos_iff.2 hy').ne')]
  refine Finset.sum_congr rfl fun w _ => ?_
  rw [Real.log_pow]

omit [NumberField F] in
theorem log_place_add_log_max_div (w : InfinitePlace F) (x y : F) (hy : y ≠ 0) :
    Real.log (w y) + Real.log (max 1 (w (x / y))) = Real.log (max (w x) (w y)) := by
  have hwy : 0 < w y := InfinitePlace.pos_iff.2 hy
  rw [← Real.log_mul hwy.ne' (lt_of_lt_of_le one_pos (le_max_left _ _)).ne', map_div₀,
    mul_max_of_nonneg _ _ hwy.le, mul_one, mul_div_cancel₀ _ hwy.ne', max_comm]

end ProjectiveHeightFromQuotientFormula

open ProjectiveHeightFromQuotientFormula in
theorem projective_height_of_quotient_formula : ProjectiveHeightFromQuotientFormula := by
  intro hPremise F _ _ x y hy
  have hy' : (y : F) ≠ 0 := by exact_mod_cast hy
  rw [hPremise F x y hy, ← sum_weighted_log_place_eq_log_norm y hy, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun w _ => ?_
  rw [← mul_add, log_place_add_log_max_div w _ _ hy']

end ArithmeticCore.Gadget
