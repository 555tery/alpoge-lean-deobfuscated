/- Reading edition
Recovers Hermitian matrices by polarization and represents the triple form at each cone
point by a Hermitian matrix, with continuity for fixed vectors.
-/

import P.Hyperbolicity.P.ProofStepInterfaceProps

noncomputable section

open MeasureTheory Metric Set Filter Topology Complex
open scoped ContDiff ComplexOrder

namespace ArithmeticCore.Hyperbolic2.Log2.HermitianTripleFormPolarization

open ArithmeticCore.Hyperbolic2 ArithmeticCore.Hyperbolic2.Log2

variable {N n : ℕ}

def polarizationCoeff (q : ComplexVec N → ℝ) (j k : Fin N) : ℂ :=
  ((q (restrictToVar j + restrictToVar k) - q (restrictToVar j - restrictToVar k) : ℝ) : ℂ) / 4 -
    I * ((q (restrictToVar j + I • restrictToVar k) - q (restrictToVar j - I • restrictToVar k) : ℝ) : ℂ) / 4

theorem polar_quadratic_form_eq_matrix {A : Matrix (Fin N) (Fin N) ℂ} (hA : A.IsHermitian) :
    Matrix.of (polarizationCoeff fun V => realQuadraticForm A V) = A := by
  have key : ∀ w : ComplexVec N, ((realQuadraticForm A w : ℝ) : ℂ) = star w ⬝ᵥ A.mulVec w := by
    intro w
    apply Complex.ext
    · simp [realQuadraticForm]
    · simpa [realQuadraticForm] using (hA.im_star_dotProduct_mulVec_self w).symm
  ext j k
  simp only [Matrix.of_apply, polarizationCoeff, Complex.ofReal_sub, key]
  simp [restrictToVar, Matrix.mulVec_add, Matrix.mulVec_sub, Matrix.mulVec_smul, add_dotProduct, sub_dotProduct]
  ring_nf
  rw [I_sq]
  ring

private lemma contDiff_normSq4 : ContDiff ℝ 2 (normSq2 : ComplexVec N → ℝ) := by
  unfold normSq2
  exact ContDiff.sum fun i _ => (contDiff_norm_sq ℝ).comp (contDiff_apply ℝ ℂ i)

private lemma normSq_pos8 {y : ComplexVec N} (hy : y ≠ 0) : 0 < normSq2 y := by
  obtain ⟨i, hi⟩ := Function.ne_iff.1 hy
  exact lt_of_lt_of_le (pow_pos (norm_pos_iff.2 hi) 2)
    (Finset.single_le_sum (f := fun j => ‖y j‖ ^ 2) (fun j _ => by positivity) (Finset.mem_univ i))

theorem exists_hermitian_triple_form (hL : leviFormCalculus) (gramInput3 : GramExistenceAndDeterminantChange) (C : MetricCone3 N n) (δ : ℝ) {φ : ComplexVec N → ℝ}
    (hφ : isScaleInvariantSmooth φ) {y : ComplexVec N} (hy : y ∈ C.periodPoints2) :
    ∃ A : Matrix (Fin N) (Fin N) ℂ, A.IsHermitian ∧ ∀ V, C.tripleForm δ φ y V = realQuadraticForm A V := by
  have hy0 : y ≠ 0 := hy.1
  obtain ⟨F, hF, hFProp⟩ := hL.1 N (fun z => Real.log (normSq2 z)) y
    (contDiff_normSq4.contDiffAt.log (normSq_pos8 hy0).ne')
  obtain ⟨L, hLMem, hLProp⟩ := hL.1 N φ y
    ((hφ.1.contDiffAt (isOpen_compl_singleton.mem_nhds hy0)).of_le (by norm_num))
  have hK : (Matrix.of (C.centeredComb y)).IsHermitian := (C.isGaussUnit.2.1 y hy).1.isHermitian
  refine ⟨(1 + δ) • Matrix.of (C.centeredComb y) - (((n : ℝ) + 1) * ((C.k : ℝ) + 1) - δ) • F + L,
    ((hK.smul (IsSelfAdjoint.all _)).sub (hF.smul (IsSelfAdjoint.all _))).add hLMem, fun V => ?_⟩
  rw [MetricCone3.tripleForm, ← (((gramInput3 N 0).2 y hy0).2 V).1, hFProp, hLProp]
  simp only [realQuadraticForm, Matrix.add_mulVec, Matrix.sub_mulVec, Matrix.smul_mulVec, dotProduct_add, dotProduct_sub,
    dotProduct_smul, Complex.add_re, Complex.sub_re, Complex.smul_re, smul_eq_mul]

theorem continuousOn_tripleForm (C : MetricCone3 N n) (δ : ℝ) {φ : ComplexVec N → ℝ} (hφ : isScaleInvariantSmooth φ) (V : ComplexVec N) :
    ContinuousOn (fun y => C.tripleForm δ φ y V) C.periodPoints2 := by
  have hsub : C.periodPoints2 ⊆ {0}ᶜ := fun y hy => hy.1
  have hg : ∀ i j, ContinuousOn (fun y => C.centeredComb y i j) C.periodPoints2 := fun i j =>
    (continuous_apply j).comp_continuousOn ((continuous_apply i).comp_continuousOn C.isGaussUnit.1)
  have hK : ContinuousOn (fun y => realQuadraticForm (Matrix.of (C.centeredComb y)) V) C.periodPoints2 := by
    unfold realQuadraticForm Matrix.mulVec dotProduct
    simp only [Matrix.of_apply]
    fun_prop (disch := assumption)
  have hn : Continuous (normSq2 : ComplexVec N → ℝ) := contDiff_normSq4.continuous
  have hF : ContinuousOn (fun y => projectiveMetricSq y V) C.periodPoints2 := by
    unfold projectiveMetricSq
    refine ContinuousOn.div (by unfold dotProduct; fun_prop) (by fun_prop) fun y hy => ?_
    exact pow_ne_zero 2 (normSq_pos8 hy.1).ne'
  have hD : ContinuousOn (fun y => fderiv ℝ (fderiv ℝ φ) y) {0}ᶜ :=
    (hφ.1.fderiv_of_isOpen isOpen_compl_singleton (m := 1) (by norm_num)).continuousOn_fderiv_of_isOpen
      isOpen_compl_singleton le_rfl
  have hl : ContinuousOn (fun y => leviForm2 φ y V) C.periodPoints2 := by
    unfold leviForm2
    refine (ContinuousOn.div_const ?_ _).mono hsub
    exact ((hD.clm_apply continuousOn_const).clm_apply continuousOn_const).add
      ((hD.clm_apply continuousOn_const).clm_apply continuousOn_const)
  unfold MetricCone3.tripleForm
  exact ((continuousOn_const.mul hK).sub (continuousOn_const.mul hF)).add hl

end ArithmeticCore.Hyperbolic2.Log2.HermitianTripleFormPolarization
