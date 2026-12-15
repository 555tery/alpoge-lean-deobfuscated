/- Reading edition
Shows that the normalized polynomial weight matrix is invariant under nonzero complex
scaling, simplifies on unit vectors, and is smooth away from zero.
-/

import P.Hyperbolicity.A.AnalyticImplicationsForPeriodWeights
import P.Hyperbolicity.P.PolynomialFrameWeightRestriction

noncomputable section

open MeasureTheory Metric Set Filter Topology Complex
open scoped ContDiff

namespace ArithmeticCore.Hyperbolic2.PolynomialWeightRegularity

open FrameWeightRestriction

variable {N R : ℕ}

private theorem norm_sq_smul4 (a : ℂ) (y : ComplexVec N) : normSq2 (a • y) = ‖a‖ ^ 2 * normSq2 y := by
  simp only [normSq2, Pi.smul_apply, smul_eq_mul, norm_mul, mul_pow, Finset.mul_sum]

private theorem norm_sq_pos3 {y : ComplexVec N} (hy : y ≠ 0) : 0 < normSq2 y := by
  obtain ⟨i, hi⟩ := Function.ne_iff.mp hy
  exact lt_of_lt_of_le (pow_pos (norm_pos_iff.mpr hi) 2)
    (Finset.single_le_sum (f := fun j => ‖y j‖ ^ 2) (fun j _ => sq_nonneg _) (Finset.mem_univ i))

theorem weight_matrix_smul (c : Fin R → Fin R → MvPolynomial (Fin N × Fin N) ℂ) {a : ℂ} (ha : a ≠ 0) (y : ComplexVec N) :
    normalizedWeightMatrix c (a • y) = normalizedWeightMatrix c y := by
  have key : (fun p : Fin N × Fin N => (a • y) p.1 * star ((a • y) p.2) / (normSq2 (a • y) : ℂ)) =
      fun p => y p.1 * star (y p.2) / (normSq2 y : ℂ) := by
    funext p
    simp only [Pi.smul_apply, smul_eq_mul, star_mul', norm_sq_smul4]
    push_cast
    have hn : (‖a‖ : ℂ) ^ 2 = a * star a := by
      rw [Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq]
      push_cast
      ring
    have ha' : a * star a ≠ 0 := mul_ne_zero ha (star_ne_zero.mpr ha)
    rw [hn, show a * y p.1 * (star a * star (y p.2)) = a * star a * (y p.1 * star (y p.2)) by ring,
      mul_div_mul_left _ _ ha']
  ext i j
  simp only [normalizedWeightMatrix, Matrix.of_apply, key]

theorem weight_matrix_of_sq_norm_eq_one (c : Fin R → Fin R → MvPolynomial (Fin N × Fin N) ℂ) {y : ComplexVec N} (hy : normSq2 y = 1) :
    normalizedWeightMatrix c y = Matrix.of fun i j => MvPolynomial.eval (fun p => y p.1 * star (y p.2)) (c i j) := by
  ext i j
  simp [normalizedWeightMatrix, hy]

theorem contDiffOn_weight_matrix (c : Fin R → Fin R → MvPolynomial (Fin N × Fin N) ℂ) :
    ContDiffOn ℝ ∞ (fun y : ComplexVec N => fun i j => normalizedWeightMatrix c y i j) {0}ᶜ := by
  have hPoint4 : ∀ p : Fin N × Fin N,
      ContDiffOn ℝ ∞ (fun y : ComplexVec N => y p.1 * star (y p.2) / (normSq2 y : ℂ)) {0}ᶜ := by
    intro p
    have h2 : ContDiff ℝ ∞ (fun y : ComplexVec N => y p.2) := contDiff_apply ℝ ℂ p.2
    have h1 : ContDiff ℝ ∞ (fun y : ComplexVec N => y p.1 * star (y p.2)) :=
      (contDiff_apply ℝ ℂ p.1).mul (Complex.conjCLE.contDiff.comp h2)
    have hn : ContDiff ℝ ∞ (normSq2 : ComplexVec N → ℝ) :=
      ContDiff.sum fun i _ => (contDiff_norm_sq ℝ).comp (contDiff_apply ℝ ℂ i)
    have hinv : ContDiffOn ℝ ∞ (fun y : ComplexVec N => (normSq2 y)⁻¹) {0}ᶜ :=
      hn.contDiffOn.inv fun y hy => (norm_sq_pos3 hy).ne'
    refine (hinv.smul h1.contDiffOn).congr fun y _ => ?_
    simp [div_eq_mul_inv, Complex.real_smul, mul_comm]
  have hRealization : ∀ P : MvPolynomial (Fin N × Fin N) ℂ, ContDiffOn ℝ ∞
      (fun y : ComplexVec N => MvPolynomial.eval (fun p => y p.1 * star (y p.2) / (normSq2 y : ℂ)) P) {0}ᶜ := by
    intro P
    induction P using MvPolynomial.induction_on with
    | C a => simpa using contDiffOn_const
    | add P Q hP hQ => simpa using hP.add hQ
    | mul_X P p hP => simpa using hP.mul (hPoint4 p)
  exact contDiffOn_pi.mpr fun i => contDiffOn_pi.mpr fun j => hRealization (c i j)

end ArithmeticCore.Hyperbolic2.PolynomialWeightRegularity
