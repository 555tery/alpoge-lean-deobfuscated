/- Reading edition
Uses a polynomial Bézout identity and the short Weierstrass equation to represent the
x-coordinate of twice a rational point by homogeneous quartics up to nonzero scaling.
-/

module
public import P.Consequences.E.EllipticHeightAndTorsionReductions

@[expose] public section

namespace ArithmeticResults

open WeierstrassCurve

private lemma duplication_forms_bezout_identity (A B : ℤ) (x : ℚ) :
    (12 * x ^ 2 + 16 * A) * duplicationForms A B ![x, 1] 0 -
      (3 * x ^ 3 - 5 * A * x - 27 * B) * duplicationForms A B ![x, 1] 1 =
        4 * (shortDiscriminantFactor A B : ℚ) := by
  simp only [duplicationForms, shortDiscriminantFactor, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
  push_cast
  ring

private lemma duplication_first_ne_zero_of_second_zero (A B : ℤ) (hD : shortDiscriminantFactor A B ≠ 0) (x : ℚ)
    (hV : duplicationForms A B ![x, 1] 1 = 0) : duplicationForms A B ![x, 1] 0 ≠ 0 := by
  intro hU
  have h := duplication_forms_bezout_identity A B x
  rw [hU, hV] at h
  have : (shortDiscriminantFactor A B : ℚ) ≠ 0 := by exact_mod_cast hD
  exact this (by linarith)

private lemma duplication_second_eq_four_cubic (A B : ℤ) (x : ℚ) :
    duplicationForms A B ![x, 1] 1 = 4 * (x ^ 3 + A * x + B) := by
  simp [duplicationForms]

private lemma duplication_first_eq_quartic (A B : ℤ) (x : ℚ) :
    duplicationForms A B ![x, 1] 0 = x ^ 4 - 2 * A * x ^ 2 - 8 * B * x + A ^ 2 := by
  simp [duplicationForms]

private lemma short_curve_equation_of_nonsingular {A B : ℤ} {x y : ℚ}
    (h : (shortWeierstrassCurve A B).toAffine.Nonsingular x y) : y ^ 2 = x ^ 3 + A * x + B := by
  have h1 := (Affine.equation_iff x y).mp h.1
  simp only [shortWeierstrassCurve] at h1
  linear_combination h1

theorem projective_x_duplication : DuplicationXRepFormula := by
  intro A B hD P
  classical
  rcases P with _ | ⟨x, y, h⟩
  · refine ⟨1, one_ne_zero, ?_⟩
    change (2 • (0 : ShortCurvePoint A B)).xRep = (1 : ℚ) • duplicationForms A B (0 : ShortCurvePoint A B).xRep
    rw [smul_zero, Affine.Point.xRep_zero]
    ext i
    fin_cases i <;> simp [duplicationForms]
  · rw [two_nsmul, Affine.Point.xRep_some]
    have hy := short_curve_equation_of_nonsingular h
    by_cases hn : y = (shortWeierstrassCurve A B).toAffine.negY x y
    · have hy0 : y = 0 := by
        simp only [Affine.negY, shortWeierstrassCurve] at hn
        linarith
      have hV : duplicationForms A B ![x, 1] 1 = 0 := by
        rw [duplication_second_eq_four_cubic, ← hy, hy0]
        ring
      have hU := duplication_first_ne_zero_of_second_zero A B hD x hV
      refine ⟨(duplicationForms A B ![x, 1] 0)⁻¹, inv_ne_zero hU, ?_⟩
      rw [Affine.Point.xRep_add_self_of_Y_eq h hn]
      ext i
      fin_cases i
      · simp [hU]
      · simp [hV]
    · have hy0 : y ≠ 0 := by
        intro hy0
        apply hn
        simp [Affine.negY, shortWeierstrassCurve, hy0]
      have hV : duplicationForms A B ![x, 1] 1 ≠ 0 := by
        rw [duplication_second_eq_four_cubic, ← hy]
        exact mul_ne_zero four_ne_zero (pow_ne_zero 2 hy0)
      refine ⟨(duplicationForms A B ![x, 1] 1)⁻¹, inv_ne_zero hV, ?_⟩
      rw [Affine.Point.xRep_add_self_of_Y_ne h hn]
      ext i
      fin_cases i
      · simp only [Fin.zero_eta, Matrix.cons_val_zero, Pi.smul_apply, smul_eq_mul]
        rw [duplication_first_eq_quartic, duplication_second_eq_four_cubic]
        rw [eq_comm, inv_mul_eq_div]
        congr 1 <;> simp only [shortWeierstrassCurve, b₂, b₄, b₆, b₈] <;> ring
      · simp [hV]

end ArithmeticResults
