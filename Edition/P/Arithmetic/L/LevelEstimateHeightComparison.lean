/- Reading edition
Identifies the affine height and logarithmic radical with standard heights, defines a
double exponential level constant, and bounds the affine height of t ≠ 0,1 accordingly.
-/

import P.Arithmetic.E.ExplicitAbcAndPrimeSelectionBoundsPart2
import P.Consequences.H.HeightInvarianceAndRootBound
import P.AdditionalResults.H.HeightRadicalsAndCyclicIsogenyBounds

namespace ArithmeticCore.EllipticCurves.LevelEstimates

open StatementData NumberField Module IntermediateField IsDedekindDomain

variable {F : Type} [Field F] [NumberField F]

theorem affineHeight_eq_ht (x : F) : CyclicIsogenyBounds.affineHeight2 x = ht x := by
  have hx : IsIntegral ℚ x := Algebra.IsIntegral.isIntegral x
  have h := ArithmeticResults.height_algebraMap_eq (L := F) (AdjoinSimple.gen ℚ x)
  rw [AdjoinSimple.algebraMap_gen] at h
  rw [h, CyclicIsogenyBounds.affineHeight2, absLogHeight₁, absMulHeight₁, dite_eq_left hx, Real.log_rpow (Height.mulHeight₁_pos _), ht,
    Height.logHeight₁_eq_log_mulHeight₁, div_eq_inv_mul]

theorem radical_log_eq_logarithmicRadical (x : F) : CyclicIsogenyBounds.normalizedLogRadical F x = logarithmicRadical2 x := by
  unfold CyclicIsogenyBounds.normalizedLogRadical CyclicIsogenyBounds.radicalNorm logarithmicRadical2
  rw [Real.log_finprod fun v => ?_]
  · congr 1
    refine finsum_congr fun v => ?_
    rw [finsum_eq_if, Valuation.map_sub_swap]
    split_ifs <;> simp
  · split_ifs
    · exact Nat.cast_pos.2 (zero_lt_one.trans (HeightOneSpectrum.one_lt_absNorm v))
    · exact one_pos

def levelConstant (D : ℕ) : ℕ := 2 ^ 2 ^ (5000 * 2 ^ D)

theorem two_le_levelConstant (D : ℕ) : 2 ≤ levelConstant D := Nat.le_self_pow (Nat.two_pow_pos _).ne' 2

theorem affineHeight_le_level_bound {D : ℕ} (hF : finrank ℚ F ≤ D) (t : F) (h0 : t ≠ 0) (h1 : t ≠ 1) :
    CyclicIsogenyBounds.affineHeight2 t ≤ levelConstant D * (finrank ℚ F : ℝ) ^ 1 * (1 +
        CyclicIsogenyBounds.normalizedLogRadical F t + CyclicIsogenyBounds.normalizedLogDiscriminant F) := by
  have h : FieldInequalityAt (finrank ℚ F) (1 / (((0 : ℕ) : ℝ) + 1)) (2 ^ 2 ^ (2500 * 2 ^ finrank ℚ F * (0 + 2)) : ℕ) :=
    ArithmeticCore.explicit_number_field_abc _ 0
  have hle : 2 ^ 2 ^ (2500 * 2 ^ finrank ℚ F * (0 + 2)) ≤ levelConstant D := by
    have := Nat.pow_le_pow_right two_pos hF
    exact Nat.pow_le_pow_right two_pos (Nat.pow_le_pow_right two_pos (by omega))
  have hL : 0 ≤ Real.log |(discr F : ℝ)| := (Real.log_intCast_nonneg _).trans_eq (Real.log_abs _).symm
  have H := (h F rfl t h0 h1).trans (add_le_add le_rfl
    (mul_le_mul_of_nonneg_right (Nat.cast_le.2 hle) (by linarith)))
  have hA : (2 : ℝ) ≤ levelConstant D := by exact_mod_cast two_le_levelConstant D
  have hd : (1 : ℝ) ≤ finrank ℚ F := Nat.one_le_cast.2 finrank_pos
  have hN : 0 ≤ logarithmicRadical2 t := div_nonneg
    (finsum_nonneg fun _ => finsum_nonneg fun _ => Real.log_natCast_nonneg _) (Nat.cast_nonneg _)
  have hrd : (finrank ℚ F : ℝ) * CyclicIsogenyBounds.normalizedLogDiscriminant F = Real.log |(discr F : ℝ)| :=
      mul_div_cancel₀ _ (by positivity)
  rw [affineHeight_eq_ht, radical_log_eq_logarithmicRadical, pow_one, mul_assoc, mul_add, hrd]
  rw [show (1 + 1 / (((0 : ℕ) : ℝ) + 1)) = 2 by norm_num] at H
  have h3 := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hd (by linarith : 0 ≤ 1 + logarithmicRadical2 t))
    (by linarith : (0 : ℝ) ≤ levelConstant D)
  have h4 := mul_le_mul_of_nonneg_right hA hN
  linarith

end ArithmeticCore.EllipticCurves.LevelEstimates
