import EffectiveRoth.Homogenize

/-!
# From homogenized binary-form bounds to rational approximation estimates

Reading edition of project 11, `P.M13979` (lines 9–73).
Relates `|evalForm (homogenize d f) x y|` to `|α - x / y|` for a real root `α` of `f`,
and derives Liouville's lower bound on `|α - x / y|` for irreducible polynomials of degree `≥ 2`.
-/

namespace EffectiveRothReading

-- Project 11 · P.M13979 · lines 9–42
/-- Upper bound on the homogenized form value in terms of the rational approximation error `|α - x / y|`. -/
theorem abs_eval_homogenize_le {d : ℕ} {f : Polynomial ℤ} (hfd : f.natDegree = d) (hd : 2 ≤ d)
    (hirr : Irreducible (f.map (Int.castRingHom ℚ))) {α : ℝ} (hα : Polynomial.aeval α f = 0)
    {x y : ℤ} (hy : 0 < y) (h1 : |α - x / y| ≤ 1) :
    |((evalForm (homogenize d f) x y : ℤ) : ℝ)| ≤
      (y : ℝ) ^ d * (d * polyNorm f * (polyNorm f + 1) ^ d * |α - x / y|) := by
  have hf0 : f ≠ 0 := by
    rintro rfl
    exact hirr.ne_zero (Polynomial.map_zero _)
  have hyPos : (0 : ℝ) < y := by exact_mod_cast hy
  have hL : 1 ≤ polyNorm f := one_le_polyNorm_of_irreducible hfd hd hirr
  have hEvalZero : (f.map (Int.castRingHom ℝ)).eval α = 0 := by
    rw [Polynomial.eval_map, ← algebraMap_int_eq, ← Polynomial.aeval_def]
    exact hα
  have hRoot : |α| ≤ polyNorm f := abs_root_le_polyNorm hfd (by omega) hf0 hL hEvalZero
  have hrR : |(x : ℝ) / y| ≤ polyNorm f + 1 := by
    have h := abs_add_le α ((x : ℝ) / y - α)
    rw [show α + ((x : ℝ) / y - α) = x / y by ring, abs_sub_comm] at h
    linarith
  have hlip := abs_eval_sub_eval_le hfd
    (by linarith : (1 : ℝ) ≤ polyNorm f + 1) hrR (by linarith : |α| ≤ polyNorm f + 1)
  rw [hEvalZero, sub_zero, abs_sub_comm ((x : ℝ) / y) α] at hlip
  have hHomog := cast_eval_homogenize (K := ℝ) hfd.le x y hyPos.ne'
  rw [hHomog, abs_mul, abs_pow, abs_of_pos hyPos]
  exact mul_le_mul_of_nonneg_left hlip (pow_nonneg hyPos.le _)

-- Project 11 · P.M13979 · lines 44–73
/-- Liouville's rational approximation lower bound for irreducible polynomials of degree `≥ 2`. -/
theorem liouville_approximation_bound {d : ℕ} {f : Polynomial ℤ} (hfd : f.natDegree = d)
    (hd : 2 ≤ d) (hirr : Irreducible (f.map (Int.castRingHom ℚ))) {α : ℝ}
    (hα : Polynomial.aeval α f = 0) {x y : ℤ} (hy : 0 < y) (h1 : |α - x / y| ≤ 1) :
    1 / ((d : ℝ) * polyNorm f * (polyNorm f + 1) ^ d * (y : ℝ) ^ d) ≤ |α - x / y| := by
  have hF0 : evalForm (homogenize d f) x y ≠ 0 :=
    eval_homogenize_ne_zero hfd hd hirr x y hy.ne'
  have hL : 1 ≤ polyNorm f := one_le_polyNorm_of_irreducible hfd hd hirr
  have hdPos : (0 : ℝ) < d := by exact_mod_cast (by omega : 0 < d)
  have hPos : 0 < (d : ℝ) * polyNorm f * (polyNorm f + 1) ^ d * (y : ℝ) ^ d := by
    have : (0 : ℝ) < polyNorm f + 1 := by linarith
    have : (0 : ℝ) < polyNorm f := by linarith
    have hyPos : (0 : ℝ) < y := by exact_mod_cast hy
    positivity
  have hOneLe : (1 : ℝ) ≤ |((evalForm (homogenize d f) x y : ℤ) : ℝ)| := by
    have := Int.one_le_abs hF0
    rw [← Int.cast_abs]
    exact_mod_cast this
  rw [div_le_iff₀ hPos]
  calc (1 : ℝ) ≤ |((evalForm (homogenize d f) x y : ℤ) : ℝ)| := hOneLe
    _ ≤ (y : ℝ) ^ d * (d * polyNorm f * (polyNorm f + 1) ^ d * |α - x / y|) :=
        abs_eval_homogenize_le hfd hd hirr hα hy h1
    _ = |α - x / y| * ((d : ℝ) * polyNorm f * (polyNorm f + 1) ^ d * (y : ℝ) ^ d) := by ring

end EffectiveRothReading
