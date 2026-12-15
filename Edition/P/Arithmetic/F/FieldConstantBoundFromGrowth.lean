/- Reading edition
Compares polynomial expressions with the base growth function and the imported projective
bound, then combines these estimates to bound the number field constant using growth
properties.
-/

import P.Arithmetic.T.TangentBasesAndStageConstruction

namespace ArithmeticCore.FixedDegree2
open ArithmeticCore.V.FourPointHypotheses ArithmeticCore.NumberFields ArithmeticCore.UniformExplicitBoundsForm NumberField Module
open StatementData (ht)

private theorem fieldHeightConstant_nonneg2 (F : Type) [Field F] [NumberField F] : 0 ≤ fieldConstant2 F := by
  have hd : (1 : ℝ) ≤ finrank ℚ F := by exact_mod_cast Module.finrank_pos
  have hD : (1 : ℤ) ≤ |discr F| := Int.one_le_abs (discr_ne_zero F)
  have hD' : (1 : ℝ) ≤ |(discr F : ℝ)| := by rw [← Int.cast_abs]; exact_mod_cast hD
  have h1 : 0 ≤ Real.log (finrank ℚ F) := Real.log_nonneg hd
  have h2 : 0 ≤ logRootDiscriminant F := div_nonneg (Real.log_nonneg hD') (by positivity)
  unfold fieldConstant2
  positivity

private theorem height_nonneg21 {F : Type} [Field F] [NumberField F] {γ : Type} [Fintype γ]
    (c : γ → F) : 0 ≤ height2 c := by
  have h : 0 ≤ ∑ k, ht (c k) := Finset.sum_nonneg fun k _ =>
    div_nonneg (Height.zero_le_logHeight₁ (c k)) (Nat.cast_nonneg _)
  unfold height2
  linarith

private theorem hundred_mul_cube_le_baseGrowth (b : ℕ) : 100 * (b + 1) ^ 3 ≤ baseGrowth 0 b := by
  have h1 : (b + 1) ^ 3 ≤ (b + 2) ^ 3 := Nat.pow_le_pow_left (by omega) 3
  have h2 : 100 ≤ (b + 2) ^ 97 :=
    calc 100 ≤ 2 ^ 97 := by norm_num
      _ ≤ (b + 2) ^ 97 := Nat.pow_le_pow_left (by omega) 97
  calc 100 * (b + 1) ^ 3 ≤ (b + 2) ^ 97 * (b + 2) ^ 3 := Nat.mul_le_mul h2 h1
    _ = baseGrowth 0 b := by simp only [baseGrowth]; ring

private theorem baseGrowth_le_importedBound (hF : GrowthIterationProperties) (b : ℕ) : baseGrowth 0 b ≤
    importedProjectiveLevelBound 0 2 b := by
  have h := ((hF 0).2.2 (baseGrowth 0) (hF 0).1).1 1 (9 ^ 2) b b (by norm_num) le_rfl
  rw [Function.iterate_one] at h
  exact h

private theorem hundred_mul_sq_le_importedBound (hF : GrowthIterationProperties) {K W g : ℕ} (hK : K ≤ W) (hW : W ≤ g) :
    100 * (K + 1) * (W + 1) ^ 2 ≤ importedProjectiveLevelBound 0 2 g := by
  have hK' : K + 1 ≤ g + 1 := by omega
  have hW' : (W + 1) ^ 2 ≤ (g + 1) ^ 2 := Nat.pow_le_pow_left (by omega) 2
  calc 100 * (K + 1) * (W + 1) ^ 2 ≤ 100 * (g + 1) * (g + 1) ^ 2 :=
        Nat.mul_le_mul (Nat.mul_le_mul_left 100 hK') hW'
    _ = 100 * (g + 1) ^ 3 := by ring
    _ ≤ baseGrowth 0 g := hundred_mul_cube_le_baseGrowth g
    _ ≤ importedProjectiveLevelBound 0 2 g := baseGrowth_le_importedBound hF g

theorem field_constant_bound_from_growth : FieldConstantBoundFromGrowth := by
  intro hF F _ _ K W g γ _ c J hK hW hIndexJ
  have hN : ((100 * (K + 1) * (W + 1) ^ 2 : ℕ) : ℝ) ≤ (importedProjectiveLevelBound 0 2 g : ℝ) := by
    exact_mod_cast hundred_mul_sq_le_importedBound hF hK hW
  have he := fieldHeightConstant_nonneg2 F
  have hh := height_nonneg21 c
  have hL : (0 : ℝ) ≤ (importedProjectiveLevelBound 0 2 g : ℝ) := Nat.cast_nonneg _
  calc ((100 * (K + 1) * (W + 1) ^ 2 : ℕ) : ℝ) * fieldConstant2 F
      ≤ (importedProjectiveLevelBound 0 2 g : ℝ) * fieldConstant2 F := mul_le_mul_of_nonneg_right hN he
    _ ≤ (importedProjectiveLevelBound 0 2 g : ℝ) * (height2 c + fieldConstant2 F) :=
        mul_le_mul_of_nonneg_left (by linarith) hL
    _ ≤ J := hIndexJ

end ArithmeticCore.FixedDegree2
