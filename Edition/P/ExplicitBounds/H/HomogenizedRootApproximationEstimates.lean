/- Reading edition
Bounds a homogenized polynomial value by the rational approximation error and deduces an
explicit lower bound for approximating a real algebraic root.
-/

import P.ExplicitBounds.B.BinaryFormsToRootApproximation

section

noncomputable section
namespace ArithBounds.RothTheorem2
open ArithmeticCore ArithmeticCore.WeightedFormValues MvPolynomial

theorem abs_homogenize_eval_le_root_error {d : ℕ} {f : Polynomial ℤ} (hfd : f.natDegree = d) (hd : 2 ≤ d)
    (hirr : Irreducible (f.map (Int.castRingHom ℚ))) {α : ℝ} (hα : Polynomial.aeval α f = 0) {x y :
        ℤ}
    (hy : 0 < y) (h1 : |α - x / y| ≤ 1) :
    |((evalBinaryPoly (WeightedRothBounds.homogenizeBinary d f) x y : ℤ) : ℝ)| ≤
      (y : ℝ) ^ d * (d * univariateCoeffL1Norm f * (univariateCoeffL1Norm f + 1) ^ d * |α - x / y|) := by
  have hfNe : f ≠ 0 := by
    rintro rfl
    exact hirr.ne_zero (Polynomial.map_zero _)
  have hY : (0 : ℝ) < y := by exact_mod_cast hy
  have hF0 : evalBinaryPoly (WeightedRothBounds.homogenizeBinary d f) x y ≠ 0 :=
      WeightedRothBounds.eval_homogenize_binary_ne_zero hfd hd hirr x y hy.ne'
  have hNormOne2 : 1 ≤ univariateCoeffL1Norm f := by
    rw [← WeightedRothBounds.coeff_norm_homogenize_binary d f]
    apply WeightedRothBounds.one_le_binaryPolyCoeffL1Norm_of_ne_zero
    intro h
    apply hF0
    rw [h]
    simp [evalBinaryPoly]
  have hEvalZero : (f.map (Int.castRingHom ℝ)).eval α = 0 := by
    rw [Polynomial.eval_map, ← algebraMap_int_eq, ← Polynomial.aeval_def]
    exact hα
  have hRootAbsLeCoeffNorm : |α| ≤ univariateCoeffL1Norm f := WeightedRothBounds.abs_root_le_coeff_norm hfd
      (by omega) hfNe hNormOne2 hEvalZero
  have hrR : |(x : ℝ) / y| ≤ univariateCoeffL1Norm f + 1 := by
    have h := abs_add_le α ((x : ℝ) / y - α)
    rw [show α + ((x : ℝ) / y - α) = x / y by ring, abs_sub_comm] at h
    linarith
  have hlip := WeightedRothBounds.abs_eval_sub_eval_le hfd
      (by linarith : (1 : ℝ) ≤ univariateCoeffL1Norm f + 1) hrR (by linarith : |α| ≤ univariateCoeffL1Norm f
      + 1)
  rw [hEvalZero, sub_zero, abs_sub_comm ((x : ℝ) / y) α] at hlip
  have hHomog := WeightedRothBounds.cast_eval_homogenize_binary_eq (K := ℝ) hfd.le x y hY.ne'
  rw [hHomog, abs_mul, abs_pow, abs_of_pos hY]
  exact mul_le_mul_of_nonneg_left hlip (pow_nonneg hY.le _)

theorem root_error_ge_reciprocal_degree_bound {d : ℕ} {f : Polynomial ℤ} (hfd : f.natDegree = d) (hd : 2 ≤ d)
    (hirr : Irreducible (f.map (Int.castRingHom ℚ))) {α : ℝ} (hα : Polynomial.aeval α f = 0) {x y :
        ℤ}
    (hy : 0 < y) (h1 : |α - x / y| ≤ 1) :
    1 / ((d : ℝ) * univariateCoeffL1Norm f * (univariateCoeffL1Norm f + 1) ^ d * (y : ℝ) ^ d) ≤ |α - x / y| := by
  have hY : (0 : ℝ) < y := by exact_mod_cast hy
  have hF0 : evalBinaryPoly (WeightedRothBounds.homogenizeBinary d f) x y ≠ 0 :=
      WeightedRothBounds.eval_homogenize_binary_ne_zero hfd hd hirr x y hy.ne'
  have hNormOne2 : 1 ≤ univariateCoeffL1Norm f := by
    rw [← WeightedRothBounds.coeff_norm_homogenize_binary d f]
    apply WeightedRothBounds.one_le_binaryPolyCoeffL1Norm_of_ne_zero
    intro h
    apply hF0
    rw [h]
    simp [evalBinaryPoly]
  have hdPos : (0 : ℝ) < d := by exact_mod_cast (by omega : 0 < d)
  have hPos : 0 < (d : ℝ) * univariateCoeffL1Norm f * (univariateCoeffL1Norm f + 1) ^ d * (y : ℝ) ^ d := by
    have : (0 : ℝ) < univariateCoeffL1Norm f + 1 := by linarith
    have : (0 : ℝ) < univariateCoeffL1Norm f := by linarith
    positivity
  have hOneLeAbsFormValue : (1 : ℝ) ≤ |((evalBinaryPoly (WeightedRothBounds.homogenizeBinary d f) x y : ℤ) : ℝ)| := by
    have := Int.one_le_abs hF0
    rw [← Int.cast_abs]
    exact_mod_cast this
  rw [div_le_iff₀ hPos]
  calc (1 : ℝ) ≤ |((evalBinaryPoly (WeightedRothBounds.homogenizeBinary d f) x y : ℤ) : ℝ)| := hOneLeAbsFormValue
    _ ≤ (y : ℝ) ^ d * (d * univariateCoeffL1Norm f * (univariateCoeffL1Norm f + 1) ^ d * |α - x / y|) :=
        abs_homogenize_eval_le_root_error hfd hd hirr hα hy h1
    _ = |α - x / y| * ((d : ℝ) * univariateCoeffL1Norm f * (univariateCoeffL1Norm f + 1) ^ d * (y : ℝ) ^ d) := by ring

end ArithBounds.RothTheorem2
