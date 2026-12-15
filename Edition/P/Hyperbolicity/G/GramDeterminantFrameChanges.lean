/- Reading edition
Establishes continuity of quadratic and projective forms, verifies tangent closure under
scaling and derives the Gram determinant transformation law for invertible frame changes.
-/

import P.Hyperbolicity.C.ConeDiscVariationConditions

noncomputable section

open Metric Set Filter Topology Complex

namespace ArithmeticCore.Hyperbolic2.ComplexBranchEstimates.AdmissibleWeightStabilityStep.FrameChangeProperties

variable {N n : ℕ}

lemma sum_norm_sq_smul6 (c : ℂ) (y : ComplexVec N) : normSq2 (c • y) = ‖c‖ ^ 2 * normSq2 y := by
  simp only [normSq2, Pi.smul_apply, smul_eq_mul, norm_mul, mul_pow, Finset.mul_sum]

lemma sum_norm_sq_pos {y : ComplexVec N} (hy : y ≠ 0) : 0 < normSq2 y := by
  obtain ⟨i, hi⟩ := Function.ne_iff.mp hy
  exact Finset.sum_pos' (fun j _ => by positivity) ⟨i, Finset.mem_univ _, pow_pos (norm_pos_iff.mpr hi) 2⟩

lemma fin_cons_smul_eq_smul_cons (c : ℂ) (y : ComplexVec N) (V : Fin n → ComplexVec N) :
    (Fin.cons (c • y) (c • V) : Fin (n + 1) → ComplexVec N) = c • (Fin.cons y V : Fin (n + 1) → ComplexVec N) := by
  funext a
  refine Fin.cases ?_ (fun j => ?_) a <;> simp

lemma block_min_gram_smul (hG : GramExistenceAndDeterminantChange) {k : ℕ} (c : ℂ) (B : Fin k → ComplexVec N) :
    blockMinGram (c • B) = ‖c‖ ^ (2 * k) * blockMinGram B := by
  have h := (hG N k).1 B |>.2.2 (c • (1 : Matrix (Fin k) (Fin k) ℂ))
  have hB : (fun a => ∑ b, (c • (1 : Matrix (Fin k) (Fin k) ℂ)) a b • B b) = c • B := by
    funext a
    simp [Matrix.smul_apply, Matrix.one_apply, ite_smul, Finset.sum_ite_eq]
  rw [hB] at h
  rw [h, Matrix.det_smul, Matrix.det_one, mul_one, Fintype.card_fin, norm_pow, ← pow_mul, mul_comm k 2]

lemma continuous_matrix_quadratic_form2 {k : ℕ} :
    Continuous fun p : (Fin k → Fin k → ℂ) × ComplexVec k => realQuadraticForm (Matrix.of p.1) p.2 := by
  simp only [realQuadraticForm, Matrix.mulVec, dotProduct, Matrix.of_apply, Pi.star_apply]
  fun_prop

lemma continuous_sum_norm_sq6 : Continuous fun v : ComplexVec N => normSq2 v := by
  unfold normSq2
  fun_prop

lemma continuous_block_min_gram {k : ℕ} : Continuous fun B : Fin k → ComplexVec N => blockMinGram B := by
  unfold blockMinGram
  refine Complex.continuous_re.comp (Continuous.matrix_det ?_)
  refine continuous_pi fun a => continuous_pi fun b => ?_
  simp only [Matrix.of_apply, dotProduct, Pi.star_apply]
  fun_prop

lemma continuousAt_projective_form {y V : ComplexVec N} (hy : y ≠ 0) :
    ContinuousAt (fun q : ComplexVec N × ComplexVec N => projectiveMetricSq q.1 q.2) (y, V) := by
  have h1 : Continuous fun q : ComplexVec N × ComplexVec N => normSq2 q.1 * normSq2 q.2 - ‖star q.1 ⬝ᵥ q.2‖ ^ 2 := by
    unfold normSq2
    simp only [dotProduct, Pi.star_apply]
    fun_prop
  have h2 : Continuous fun q : ComplexVec N × ComplexVec N => normSq2 q.1 ^ 2 :=
    (continuous_sum_norm_sq6.comp continuous_fst).pow 2
  exact h1.continuousAt.div h2.continuousAt (pow_ne_zero _ (sum_norm_sq_pos hy).ne')

lemma tangent_smul2 {C : Cone N n} {y V : ComplexVec N} (h : C.IsTangent2 y V) (c : ℂ) :
    C.IsTangent2 y (c • V) := by
  intro j
  rw [dotProduct_smul, h j, smul_zero]

lemma independent_and_gram_det_change_basis (hG : GramExistenceAndDeterminantChange) {k : ℕ} {B : Fin k → ComplexVec N}
    (hB : LinearIndependent ℂ B) (M : Matrix (Fin k) (Fin k) ℂ) (hM : M.det ≠ 0) :
    LinearIndependent ℂ (fun a => ∑ b, M a b • B b) ∧
      blockMinGram (fun a => ∑ b, M a b • B b) = ‖M.det‖ ^ 2 * blockMinGram B := by
  have h := (hG N k).1 B
  have hg : blockMinGram (fun a => ∑ b, M a b • B b) = ‖M.det‖ ^ 2 * blockMinGram B := h.2.2 M
  refine ⟨?_, hg⟩
  have h' := ((hG N k).1 fun a => ∑ b, M a b • B b).2.1
  rw [← h', hg]
  exact mul_pos (by positivity) (h.2.1.mpr hB)

end ArithmeticCore.Hyperbolic2.ComplexBranchEstimates.AdmissibleWeightStabilityStep.FrameChangeProperties
