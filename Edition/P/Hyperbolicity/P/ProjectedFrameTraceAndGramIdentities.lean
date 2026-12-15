/- Reading edition
Uses equality of quadratic forms on the annihilator of a unit vector to derive a trace
formula and express an augmented Gram determinant through projected principal minors.
-/

import P.Hyperbolicity.A.AnalyticImplicationsForPeriodWeights
import P.Hyperbolicity.W.WeightedOuterProductsAndPrincipalMinors

noncomputable section

open MeasureTheory Metric Set Filter Topology Complex Matrix
open scoped ComplexOrder
open ArithmeticCore.Hyperbolic2.ComplexBranchEstimates.CertificateOfIdempotenceAndForms.WeightedOuterProductsAndPrincipalMinors

namespace ArithmeticCore.Hyperbolic2.ComplexBranchEstimates.CertificateOfIdempotenceAndForms.ProjectedFrameIdentities

open ArithmeticCore.Hyperbolic2

variable {N R n : ℕ}

private theorem star_dot_product_self_eq_sum_norm_sq2 (v : ComplexVec N) : star v ⬝ᵥ v = (normSq2 v : ℂ) := by
  simp only [dotProduct, normSq2, Pi.star_apply, Complex.ofReal_sum, Complex.ofReal_pow]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Complex.star_def, Complex.conj_mul']

private theorem weighted_frame_quadratic_form (s : Fin R → ComplexVec N) (c : Matrix (Fin R) (Fin R) ℂ) (η : ComplexVec N) :
    star η ⬝ᵥ weightedOuterSum s c *ᵥ η = star (fun i => star η ⬝ᵥ s i) ⬝ᵥ c *ᵥ fun i => star η ⬝ᵥ s i := by
  simp only [weightedOuterSum, sum_mulVec, smul_mulVec, vecMulVec_mulVec, dotProduct_sum, dotProduct_smul]
  simp only [dotProduct, mulVec, Finset.mul_sum, Pi.star_apply, smul_eq_mul, MulOpposite.smul_eq_mul_unop,
    MulOpposite.unop_op, star_sum, star_mul', star_star]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun k _ => ?_
  rw [← Finset.mul_sum, ← Finset.mul_sum, ← Finset.mul_sum, ← Finset.mul_sum]
  have h : (∑ x, η x * star (s i x)) = ∑ x, star (s i x) * η x :=
    Finset.sum_congr rfl fun _ _ => mul_comm _ _
  rw [h]
  ring

private theorem sum_norm_sq_eq_re_star_dot_product_self (w : ComplexVec n) : normSq2 w = (star w ⬝ᵥ w).re := by
  rw [star_dot_product_self_eq_sum_norm_sq2, Complex.ofReal_re]

private theorem quadratic_form_one_eq_sq_norm (w : ComplexVec n) : realQuadraticForm (1 : Matrix (Fin n) (Fin n) ℂ) w = normSq2 w := by
  rw [realQuadraticForm, one_mulVec, sum_norm_sq_eq_re_star_dot_product_self]

private theorem weighted_frame_matrix_hermitian (s : Fin R → ComplexVec N) {c : Matrix (Fin R) (Fin R) ℂ} (hc : c.IsHermitian) :
    (weightedOuterSum s c).IsHermitian := by
  unfold weightedOuterSum IsHermitian
  rw [conjTranspose_sum]
  simp only [conjTranspose_sum, conjTranspose_smul, conjTranspose_vecMulVec, star_star]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun k _ => ?_
  rw [← hc.apply i k]

private theorem complement_matrix_hermitian (y : ComplexVec N) : (orthogonalProj y).IsHermitian := by
  unfold orthogonalProj IsHermitian
  rw [conjTranspose_sub, conjTranspose_one, conjTranspose_vecMulVec, star_star]

private theorem hermitian_pairing_conj_swap {E : Matrix (Fin N) (Fin N) ℂ} (hE : E.IsHermitian) (u v : ComplexVec N) :
    star v ⬝ᵥ E *ᵥ u = star (star u ⬝ᵥ E *ᵥ v) := by
  rw [star_dotProduct, star_mulVec, hE.eq, dotProduct_mulVec]

private theorem hermitian_eq_zero_of_re_quad_zero {E : Matrix (Fin N) (Fin N) ℂ} (hE : E.IsHermitian)
    (h : ∀ v : ComplexVec N, (star v ⬝ᵥ E *ᵥ v).re = 0) : E = 0 := by
  have hTailBound : ∀ u v : ComplexVec N, (star u ⬝ᵥ E *ᵥ v).re = 0 := by
    intro u v
    have h1 := h (u + v)
    simp only [star_add, mulVec_add, add_dotProduct, dotProduct_add, Complex.add_re, h u, h v] at h1
    rw [hermitian_pairing_conj_swap hE u v, Complex.star_def, Complex.conj_re] at h1
    linarith
  have imported_bound_spec : ∀ u v : ComplexVec N, star u ⬝ᵥ E *ᵥ v = 0 := by
    intro u v
    have h2 := hTailBound u (Complex.I • v)
    rw [mulVec_smul, dotProduct_smul, smul_eq_mul, Complex.mul_re, Complex.I_re, Complex.I_im] at h2
    refine Complex.ext (hTailBound u v) ?_
    simpa using h2
  ext i j
  have h3 := imported_bound_spec (Pi.single i 1) (Pi.single j 1)
  simpa using h3

private theorem unit_dot_complement_mul_vec_eq_zero {y : ComplexVec N} (hy : normSq2 y = 1) (v : ComplexVec N) :
    star y ⬝ᵥ orthogonalProj y *ᵥ v = 0 := by
  rw [orthogonalProj, sub_mulVec, one_mulVec, vecMulVec_mulVec, dotProduct_sub, dotProduct_smul,
    star_dot_product_self_eq_sum_norm_sq2, hy]
  simp

private theorem complement_sandwich_quadratic_form (y : ComplexVec N) (D : Matrix (Fin N) (Fin N) ℂ) (v : ComplexVec N) :
    star v ⬝ᵥ (orthogonalProj y * D * orthogonalProj y) *ᵥ v = star (orthogonalProj y *ᵥ v) ⬝ᵥ D *ᵥ (orthogonalProj y *ᵥ v) := by
  rw [← mulVec_mulVec, ← mulVec_mulVec, dotProduct_mulVec, star_mulVec, (complement_matrix_hermitian y).eq]

private theorem projected_frame_difference_eq_zero {c : Matrix (Fin R) (Fin R) ℂ} {y : ComplexVec N} {s : Fin R → ComplexVec N}
    {b : Fin n → ComplexVec N} (hy : normSq2 y = 1) (hc : c.IsHermitian)
    (hb : ∀ ξ : ComplexVec N, ξ ⬝ᵥ y = 0 → normSq2 (fun j => ξ ⬝ᵥ b j) = realQuadraticForm c fun i => ξ ⬝ᵥ s i) :
    orthogonalProj y * (weightedOuterSum b 1 - weightedOuterSum s c) * orthogonalProj y = 0 := by
  refine hermitian_eq_zero_of_re_quad_zero ?_ fun v => ?_
  · have hD : (weightedOuterSum b 1 - weightedOuterSum s c).IsHermitian :=
      (weighted_frame_matrix_hermitian b isHermitian_one).sub (weighted_frame_matrix_hermitian s hc)
    unfold IsHermitian
    rw [conjTranspose_mul, conjTranspose_mul, (complement_matrix_hermitian y).eq, hD.eq, Matrix.mul_assoc]
  · rw [complement_sandwich_quadratic_form]
    set η := orthogonalProj y *ᵥ v
    have hη : star η ⬝ᵥ y = 0 := by
      rw [star_dotProduct, unit_dot_complement_mul_vec_eq_zero hy, star_zero]
    have h := hb (star η) hη
    rw [sub_mulVec, dotProduct_sub, Complex.sub_re, weighted_frame_quadratic_form, weighted_frame_quadratic_form]
    rw [sum_norm_sq_eq_re_star_dot_product_self] at h
    simp only [realQuadraticForm, one_mulVec] at h ⊢
    linarith

private theorem frame_matrix_one_eq_sum_outer (b : Fin n → ComplexVec N) :
    weightedOuterSum b 1 = ∑ j, vecMulVec (b j) (star (b j)) := by
  simp [weightedOuterSum, one_apply, ite_smul]

private theorem mul_complement_of_mul_vec_zero {H : Matrix (Fin N) (Fin N) ℂ} {y : ComplexVec N} (hMulVecZero5 : H *ᵥ y = 0) :
    H * orthogonalProj y = H := by
  rw [orthogonalProj, Matrix.mul_sub, Matrix.mul_one, mul_vecMulVec, hMulVecZero5]
  simp

private theorem complement_mul_of_mul_vec_zero {H : Matrix (Fin N) (Fin N) ℂ} {y : ComplexVec N} (hH : H.IsHermitian)
    (hMulVecZero5 : H *ᵥ y = 0) : orthogonalProj y * H = H := by
  have h : star y ᵥ* H = 0 := by
    rw [← hH.eq, ← star_mulVec, hMulVecZero5, star_zero]
  rw [orthogonalProj, Matrix.sub_mul, Matrix.one_mul, vecMulVec_mul, h]
  simp

private theorem complement_mul_vec_eq_sub (y v : ComplexVec N) : orthogonalProj y *ᵥ v = v - (star y ⬝ᵥ v) • y := by
  rw [orthogonalProj, sub_mulVec, one_mulVec, vecMulVec_mulVec]
  simp

theorem sum_quadratic_forms_eq_trace_re2 {N R n : ℕ} {H : Matrix (Fin N) (Fin N) ℂ} {c : Matrix (Fin R) (Fin R) ℂ}
    {y : ComplexVec N} {s : Fin R → ComplexVec N} {b : Fin n → ComplexVec N} (hy : normSq2 y = 1) (hH : H.IsHermitian)
    (hMulVecZero5 : H *ᵥ y = 0) (hc : c.IsHermitian)
    (hb : ∀ ξ : ComplexVec N, ξ ⬝ᵥ y = 0 → normSq2 (fun j => ξ ⬝ᵥ b j) = realQuadraticForm c fun i => ξ ⬝ᵥ s i) :
    ∑ j, realQuadraticForm H (b j) = (H * weightedOuterSum s c).trace.re := by
  have hsum : ∑ j, realQuadraticForm H (b j) = (H * weightedOuterSum b 1).trace.re := by
    rw [frame_matrix_one_eq_sum_outer, Matrix.mul_sum, trace_sum, Complex.re_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [realQuadraticForm, mul_vecMulVec, trace_vecMulVec, dotProduct_comm]
  have hRel29 := projected_frame_difference_eq_zero hy hc hb
  have hStepError : (H * (weightedOuterSum b 1 - weightedOuterSum s c)).trace = 0 := by
    calc (H * (weightedOuterSum b 1 - weightedOuterSum s c)).trace
        = (orthogonalProj y * (H * orthogonalProj y * (weightedOuterSum b 1 - weightedOuterSum s c))).trace := by
          rw [mul_complement_of_mul_vec_zero hMulVecZero5, ← Matrix.mul_assoc, complement_mul_of_mul_vec_zero hH hMulVecZero5]
      _ = (H * (orthogonalProj y * (weightedOuterSum b 1 - weightedOuterSum s c) * orthogonalProj y)).trace := by
          rw [trace_mul_comm]
          simp only [Matrix.mul_assoc]
      _ = 0 := by rw [hRel29, Matrix.mul_zero, trace_zero]
  rw [hsum]
  rw [Matrix.mul_sub, trace_sub, sub_eq_zero] at hStepError
  rw [hStepError]

private theorem gram_cons_unit_eq_projected_gram (hG : GramExistenceAndDeterminantChange) {y : ComplexVec N} (hy : normSq2 y = 1) (b : Fin n → ComplexVec N) :
    blockMinGram (Fin.cons y b : Fin (n + 1) → ComplexVec N) = blockMinGram (N := N) fun j => orthogonalProj y *ᵥ b j := by
  have hYY : star y ⬝ᵥ y = 1 := by rw [star_dot_product_self_eq_sum_norm_sq2, hy, Complex.ofReal_one]
  set M : Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ := Matrix.of fun a k =>
    if a = k then 1 else if k = 0 then -((Fin.cons 0 fun j => star y ⬝ᵥ b j : Fin (n + 1) → ℂ) a) else 0
  have hAction4 : (fun a => ∑ k, M a k • (Fin.cons y b : Fin (n + 1) → ComplexVec N) k) =
      Fin.cons y fun j => orthogonalProj y *ᵥ b j := by
    funext a
    refine Fin.cases ?_ (fun j => ?_) a
    · simp [M]
    · simp [M, Fin.sum_univ_succ, Fin.succ_ne_zero, complement_mul_vec_eq_sub, Fin.succ_inj, sub_eq_neg_add]
  have hDetAux4 : M.det = 1 := by
    have hsub : M.submatrix Fin.succ Fin.succ = 1 := by
      ext a k
      simp [M, one_apply, Fin.succ_inj, Fin.succ_ne_zero]
    rw [det_succ_row_zero, Fin.sum_univ_succ, Fin.succAbove_zero, hsub, det_one]
    simp [M, (Fin.succ_ne_zero _).symm]
  have hScale9 := ((hG N (n + 1)).1 (Fin.cons y b)).2.2 M
  rw [hAction4, hDetAux4, norm_one, one_pow, one_mul] at hScale9
  rw [← hScale9, blockMinGram, blockMinGram, det_succ_row_zero, Fin.sum_univ_succ]
  have hPointwise10 : ∀ j, star y ⬝ᵥ orthogonalProj y *ᵥ b j = 0 := fun j => unit_dot_complement_mul_vec_eq_zero hy _
  simp [hYY, hPointwise10]
  rfl

private theorem principal_minor_sum_eq_gram_det (hG : GramExistenceAndDeterminantChange) (B : Fin n → ComplexVec N) :
    principalMinorSum n (weightedOuterSum B 1) = blockMinGram B := by
  set A : Matrix (Fin N) (Fin n) ℂ := Matrix.of fun l j => B j l
  have hA : weightedOuterSum B 1 = A * Aᴴ := by
    rw [frame_matrix_one_eq_sum_outer]
    ext l m
    simp [A, mul_apply, vecMulVec_apply, Matrix.sum_apply]
  have hDet3 : ∀ α : Fin n → Fin N, ((A * Aᴴ).submatrix α α).det.re = ‖columnMinor B α‖ ^ 2 := by
    intro α
    have hsub : (A * Aᴴ).submatrix α α = A.submatrix α id * (A.submatrix α id)ᴴ := by
      ext a k
      simp [mul_apply]
    have hm : columnMinor B α = (A.submatrix α id).det := by
      rw [columnMinor, ← det_transpose]
      rfl
    rw [hsub, det_mul, det_conjTranspose, hm, Complex.star_def, Complex.mul_conj']
    norm_cast
  have hFactor2 := ((hG N n).1 B).1
  rw [principalMinorSum, hA]
  simp only [hDet3]
  have hSqAux : (∑ α, ‖columnMinor B α‖ ^ 2) = normSq2 (columnMinor B) := rfl
  rw [hSqAux, ← hFactor2]
  have hpos : (n.factorial : ℝ) ≠ 0 := by positivity
  field_simp

theorem gram_cons_eq_projected_minor_sum {N R n : ℕ} (hG : GramExistenceAndDeterminantChange) {c : Matrix (Fin R) (Fin R) ℂ}
    {y : ComplexVec N} {s : Fin R → ComplexVec N} {b : Fin n → ComplexVec N} (hy : normSq2 y = 1) (hc : c.IsHermitian)
    (hb : ∀ ξ : ComplexVec N, ξ ⬝ᵥ y = 0 → normSq2 (fun j => ξ ⬝ᵥ b j) = realQuadraticForm c fun i => ξ ⬝ᵥ s i) :
    blockMinGram (Fin.cons y b : Fin (n + 1) → ComplexVec N) = principalMinorSum n (orthogonalProj y * weightedOuterSum s c * orthogonalProj y) := by
  have hRel29 := projected_frame_difference_eq_zero hy hc hb
  rw [Matrix.mul_sub, Matrix.sub_mul, sub_eq_zero] at hRel29
  have hP : orthogonalProj y * weightedOuterSum b 1 * orthogonalProj y = weightedOuterSum (fun j => orthogonalProj y *ᵥ b j) 1 := by
    rw [frame_matrix_one_eq_sum_outer, frame_matrix_one_eq_sum_outer, Matrix.mul_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun j _ => ?_
    have hWitness : star (b j) ᵥ* orthogonalProj y = star (orthogonalProj y *ᵥ b j) := by
      rw [star_mulVec, (complement_matrix_hermitian y).eq]
    rw [mul_vecMulVec, vecMulVec_mul, hWitness]
  rw [← hRel29, hP, principal_minor_sum_eq_gram_det hG, gram_cons_unit_eq_projected_gram hG hy]

end ArithmeticCore.Hyperbolic2.ComplexBranchEstimates.CertificateOfIdempotenceAndForms.ProjectedFrameIdentities
