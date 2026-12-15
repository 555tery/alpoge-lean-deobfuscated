/- Reading edition
Establishes weighted coefficient and individual degree bounds for zero and variables,
together with rules for addition, integer scaling and relaxation of bounds.
-/

import P.NumberFields.T.TraceDualAndPolynomialWeightCriteriaPart2

noncomputable section
namespace ArithmeticCore.NumberFields
open MvPolynomial

private lemma polynomial_bound_zero4 {r : ℕ} (ℓ : ℝ) (k : ℕ) :
    hasWeightedPolynomialBound ℓ k (0 : MvPolynomial (Fin r) ℤ) 0 := by
  refine ⟨fun i => by simp [degreeOf_zero], fun μ => by simp⟩

private lemma polynomial_weight_bound_X {r : ℕ} (ℓ : ℝ) (i : Fin r) :
    hasWeightedPolynomialBound ℓ 1 (X i : MvPolynomial (Fin r) ℤ) (Real.exp ℓ) := by
  classical
  refine ⟨fun j => ?_, fun μ => ?_⟩
  · rw [degreeOf_X]
    split_ifs <;> simp
  · rw [coeff_X]
    split_ifs with h
    · subst h
      simp [Finsupp.degree_single]
    · simpa using (Real.exp_pos ℓ).le

private lemma polynomial_bound_add3 {r : ℕ} {ℓ B B' : ℝ} {k : ℕ} {P Q : MvPolynomial (Fin r) ℤ}
    (hP : hasWeightedPolynomialBound ℓ k P B) (hQ : hasWeightedPolynomialBound ℓ k Q B') :
        hasWeightedPolynomialBound ℓ k (P + Q) (B + B') := by
  refine ⟨fun i => (degreeOf_add_le i P Q).trans (max_le (hP.1 i) (hQ.1 i)), fun μ => ?_⟩
  have hw : 0 ≤ Real.exp (ℓ * μ.degree) := (Real.exp_pos _).le
  calc |((P + Q).coeff μ : ℝ)| * Real.exp (ℓ * μ.degree)
      ≤ (|(P.coeff μ : ℝ)| + |(Q.coeff μ : ℝ)|) * Real.exp (ℓ * μ.degree) := by
        rw [show ((P + Q).coeff μ : ℝ) = P.coeff μ + Q.coeff μ by simp]
        exact mul_le_mul_of_nonneg_right (abs_add_le _ _) hw
    _ = |(P.coeff μ : ℝ)| * Real.exp (ℓ * μ.degree) +
          |(Q.coeff μ : ℝ)| * Real.exp (ℓ * μ.degree) := add_mul _ _ _
    _ ≤ B + B' := add_le_add (hP.2 μ) (hQ.2 μ)

private lemma polynomial_weight_bound_const_mul {r : ℕ} {ℓ B : ℝ} {k : ℕ} {P : MvPolynomial (Fin r) ℤ} (n : ℤ)
    (hP : hasWeightedPolynomialBound ℓ k P B) : hasWeightedPolynomialBound ℓ k (C n * P) (|(n : ℝ)| * B) := by
  refine ⟨fun i => (degreeOf_C_mul_le P i n).trans (hP.1 i), fun μ => ?_⟩
  rw [coeff_C_mul, Int.cast_mul, abs_mul, mul_assoc]
  exact mul_le_mul_of_nonneg_left (hP.2 μ) (abs_nonneg _)

private lemma polynomial_bound_mono5 {r : ℕ} {ℓ B B' : ℝ} {k k' : ℕ} {P : MvPolynomial (Fin r) ℤ}
    (hk : k ≤ k') (hB : B ≤ B') (hP : hasWeightedPolynomialBound ℓ k P B) : hasWeightedPolynomialBound ℓ k' P B' :=
  ⟨fun i => (hP.1 i).trans hk, fun μ => (hP.2 μ).trans hB⟩

theorem assemble_polynomial_weight_laws : weightedPolynomialBoundRules := fun _ _ _ ℓ _ _ =>
  ⟨polynomial_bound_zero4 ℓ _, polynomial_weight_bound_X ℓ, fun _ _ hP hQ => polynomial_bound_add3 hP hQ,
    fun _ n hP => polynomial_weight_bound_const_mul n hP, fun _ hk hB hP => polynomial_bound_mono5 hk hB hP⟩

theorem polynomial_weight_bound_laws : weightedPolynomialBoundRules := assemble_polynomial_weight_laws

end ArithmeticCore.NumberFields
