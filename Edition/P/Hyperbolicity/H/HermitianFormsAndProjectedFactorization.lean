/- Reading edition
Establishes scaling and polarization identities for Hermitian forms and factors projected
weighted outer products when the generating vectors lie in a prescribed span.
-/

import P.Hyperbolicity.A.AnalyticImplicationsForPeriodWeights
import P.Hyperbolicity.W.WeightedOuterProductsAndPrincipalMinors

noncomputable section

open MeasureTheory Metric Set Filter Topology Complex Matrix
open scoped ComplexOrder
open ArithmeticCore.Hyperbolic2.ComplexBranchEstimates.CertificateOfIdempotenceAndForms.WeightedOuterProductsAndPrincipalMinors

namespace ArithmeticCore.Hyperbolic2.ComplexBranchEstimates.CertificateOfIdempotenceAndForms.HermitianFormsAndProjectedFactorization

open ArithmeticCore.Hyperbolic2

private lemma star_mul_eq_one_of_norm_eq_one {a : ℂ} (ha : ‖a‖ = 1) : star a * a = 1 := by
  have h := Complex.conj_mul' a
  rw [ha] at h
  simpa using h

private lemma mul_star_eq_one_of_norm_eq_one {a : ℂ} (ha : ‖a‖ = 1) : a * star a = 1 := by
  rw [mul_comm]; exact star_mul_eq_one_of_norm_eq_one ha

theorem hermitian_form_smul {N : ℕ} (H : Matrix (Fin N) (Fin N) ℂ) (a : ℂ) (V : ComplexVec N) :
    realQuadraticForm H (a • V) = ‖a‖ ^ 2 * realQuadraticForm H V := by
  unfold realQuadraticForm
  rw [star_smul, mulVec_smul, dotProduct_smul, smul_dotProduct, smul_smul]
  have h : a * star a = ((‖a‖ ^ 2 : ℝ) : ℂ) := by
    rw [show star a = (starRingEnd ℂ) a from rfl, Complex.mul_conj']; push_cast; ring
  rw [smul_eq_mul, h, Complex.re_ofReal_mul]

theorem weighted_outer_sum_unit_smul {N R : ℕ} (s : Fin R → ComplexVec N) (c : Matrix (Fin R) (Fin R) ℂ) {a : ℂ} (ha : ‖a‖ = 1) :
    weightedOuterSum (fun i => a • s i) c = weightedOuterSum s c := by
  unfold weightedOuterSum
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun k _ => ?_
  congr 1
  ext l m
  simp only [vecMulVec_apply, Pi.smul_apply, Pi.star_apply, smul_eq_mul, star_mul']
  have h := mul_star_eq_one_of_norm_eq_one ha
  calc a * s k l * (star a * star (s i m)) = (a * star a) * (s k l * star (s i m)) := by ring
    _ = s k l * star (s i m) := by rw [h, one_mul]

theorem orthogonal_proj_unit_smul {N : ℕ} (y : ComplexVec N) {a : ℂ} (ha : ‖a‖ = 1) : orthogonalProj (a • y) = orthogonalProj y := by
  unfold orthogonalProj
  congr 1
  ext l m
  simp only [vecMulVec_apply, Pi.smul_apply, Pi.star_apply, smul_eq_mul, star_mul']
  have h := mul_star_eq_one_of_norm_eq_one ha
  calc a * y l * (star a * star (y m)) = (a * star a) * (y l * star (y m)) := by ring
    _ = y l * star (y m) := by rw [h, one_mul]

theorem eval_smul_of_is_homogeneous16 {N e : ℕ} {p : MvPolynomial (Fin N) ℂ} (hp : p.IsHomogeneous e) (a : ℂ)
    (y : ComplexVec N) : MvPolynomial.eval (a • y) p = a ^ e * MvPolynomial.eval y p := by
  rw [MvPolynomial.eval_eq', MvPolynomial.eval_eq', Finset.mul_sum]
  refine Finset.sum_congr rfl fun d hd => ?_
  have hdeg : ∑ i, d i = e := by
    rw [← Finsupp.degree_eq_sum, Finsupp.degree_apply]
    exact (hp.degree_eq_sum_deg_support hd).symm
  simp only [Pi.smul_apply, smul_eq_mul, mul_pow, Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum, hdeg]
  ring

section Pairing

variable {N : ℕ} (H : Matrix (Fin N) (Fin N) ℂ)

private lemma sesquilinear_add_self (V W : ComplexVec N) :
    star (V + W) ⬝ᵥ H *ᵥ (V + W) =
      star V ⬝ᵥ H *ᵥ V + star V ⬝ᵥ H *ᵥ W + star W ⬝ᵥ H *ᵥ V + star W ⬝ᵥ H *ᵥ W := by
  rw [star_add, mulVec_add, add_dotProduct, dotProduct_add, dotProduct_add]; ring

private lemma sesquilinear_smul_left (a : ℂ) (V W : ComplexVec N) :
    star (a • V) ⬝ᵥ H *ᵥ W = star a * (star V ⬝ᵥ H *ᵥ W) := by
  rw [star_smul, smul_dotProduct, smul_eq_mul]

private lemma sesquilinear_smul_right (a : ℂ) (V W : ComplexVec N) :
    star V ⬝ᵥ H *ᵥ (a • W) = a * (star V ⬝ᵥ H *ᵥ W) := by
  rw [mulVec_smul, dotProduct_smul, smul_eq_mul]

private lemma hermitian_pair_swap2 {H : Matrix (Fin N) (Fin N) ℂ} (hH : H.IsHermitian) (V W : ComplexVec N) :
    star W ⬝ᵥ H *ᵥ V = star (star V ⬝ᵥ H *ᵥ W) := by
  simp only [dotProduct, mulVec, star_sum, star_mul', star_star, Finset.mul_sum, Pi.star_apply]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  have h : star (H i j) = H j i := by
    have := congrFun (congrFun hH j) i
    rw [conjTranspose_apply] at this
    exact this
  rw [← h]; ring

private lemma hermitian_self_im_eq_zero {H : Matrix (Fin N) (Fin N) ℂ} (hH : H.IsHermitian) (V : ComplexVec N) :
    (star V ⬝ᵥ H *ᵥ V).im = 0 := by
  have h := hermitian_pair_swap2 hH V V
  have := congrArg Complex.im h
  simp only [Complex.star_def, Complex.conj_im] at this
  linarith

private lemma pair_eq_zero_of_self_eq_zero {H : Matrix (Fin N) (Fin N) ℂ} (hQ : ∀ V : ComplexVec N, star V ⬝ᵥ H *ᵥ V = 0)
    (V W : ComplexVec N) : star V ⬝ᵥ H *ᵥ W = 0 := by
  have h1 := sesquilinear_add_self H V W
  have h2 := sesquilinear_add_self H V (I • W)
  rw [hQ, hQ, hQ] at h1
  rw [hQ, hQ, hQ, sesquilinear_smul_left, sesquilinear_smul_right] at h2
  have hs : star I = -I := by simp
  rw [hs] at h2
  have key : (2 * I) * (star V ⬝ᵥ H *ᵥ W) = 0 := by linear_combination (-I) * h1 - h2
  rcases mul_eq_zero.1 key with h | h
  · exfalso; simp at h
  · exact h

private lemma entry_eq_pair_single (i j : Fin N) :
    H i j = star (Pi.single i (1 : ℂ) : ComplexVec N) ⬝ᵥ H *ᵥ (Pi.single j 1 : ComplexVec N) := by
  rw [mulVec_single]
  simp [dotProduct, Pi.single_apply]

end Pairing

theorem hermitian_eq_of_quadratic_form_eq {N : ℕ} {H₁ H₂ : Matrix (Fin N) (Fin N) ℂ} (h₁ : H₁.IsHermitian) (h₂ : H₂.IsHermitian)
    (h : ∀ V, realQuadraticForm H₁ V = realQuadraticForm H₂ V) : H₁ = H₂ := by
  have hD : (H₁ - H₂).IsHermitian := h₁.sub h₂
  have hQ : ∀ V : ComplexVec N, star V ⬝ᵥ (H₁ - H₂) *ᵥ V = 0 := by
    intro V
    apply Complex.ext
    · have := h V
      unfold realQuadraticForm at this
      rw [sub_mulVec, dotProduct_sub, Complex.sub_re, this, sub_self, Complex.zero_re]
    · rw [hermitian_self_im_eq_zero hD, Complex.zero_im]
  rw [← sub_eq_zero]
  ext i j
  rw [entry_eq_pair_single (H₁ - H₂) i j, pair_eq_zero_of_self_eq_zero hQ, Matrix.zero_apply]

theorem mulVec_eq_zero_of_translation_invariant {N : ℕ} {H : Matrix (Fin N) (Fin N) ℂ} {y : ComplexVec N}
    (hH : H.IsHermitian) (h : ∀ (V : ComplexVec N) (a : ℂ), realQuadraticForm H (V + a • y) = realQuadraticForm H V) : H *ᵥ y = 0 := by
  have hy : realQuadraticForm H y = 0 := by
    have := h 0 1
    rw [zero_add, one_smul] at this
    rw [this]; simp [realQuadraticForm]
  have key : ∀ (V : ComplexVec N) (a : ℂ), (a * (star V ⬝ᵥ H *ᵥ y)).re = 0 := by
    intro V a
    have e := h V a
    unfold realQuadraticForm at e hy
    rw [sesquilinear_add_self, sesquilinear_smul_left, sesquilinear_smul_right, sesquilinear_smul_left, sesquilinear_smul_right,
      hermitian_pair_swap2 hH V y] at e
    simp only [Complex.add_re] at e
    have hTailBound : (star a * (a * (star y ⬝ᵥ H *ᵥ y))).re = 0 := by
      rw [← mul_assoc, show star a * a = ((‖a‖ ^ 2 : ℝ) : ℂ) by
        rw [show star a = (starRingEnd ℂ) a from rfl, Complex.conj_mul']; push_cast; ring,
        Complex.re_ofReal_mul, hy, mul_zero]
    have hc : (star a * star (star V ⬝ᵥ H *ᵥ y)).re = (a * (star V ⬝ᵥ H *ᵥ y)).re := by
      rw [← star_mul', Complex.star_def, Complex.conj_re]
    linarith
  have hw : ∀ V : ComplexVec N, star V ⬝ᵥ H *ᵥ y = 0 := by
    intro V
    have h1 := key V 1
    have h2 := key V I
    rw [one_mul] at h1
    simp only [Complex.mul_re, Complex.I_re, Complex.I_im, zero_mul, one_mul, zero_sub] at h2
    exact Complex.ext (by rw [Complex.zero_re]; exact h1) (by rw [Complex.zero_im]; linarith)
  ext i
  have := hw (Pi.single i 1)
  simpa [dotProduct, Pi.single_apply] using this

private lemma star_dot_product_self_eq_sum_norm_sq3 {N : ℕ} (y : ComplexVec N) : star y ⬝ᵥ y = ((normSq2 y : ℝ) : ℂ) := by
  simp only [dotProduct, normSq2, Pi.star_apply]
  push_cast
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [show star (y i) = (starRingEnd ℂ) (y i) from rfl, Complex.conj_mul']

private lemma orthogonal_proj_mulVec_self {N : ℕ} {y : ComplexVec N} (hy : normSq2 y = 1) : orthogonalProj y *ᵥ y = 0 := by
  unfold orthogonalProj
  rw [sub_mulVec, one_mulVec, vecMulVec_mulVec, star_dot_product_self_eq_sum_norm_sq3, hy]
  ext l
  simp

private lemma orthogonal_proj_conjTranspose {N : ℕ} (y : ComplexVec N) : (orthogonalProj y)ᴴ = orthogonalProj y := by
  unfold orthogonalProj
  rw [conjTranspose_sub, conjTranspose_one, conjTranspose_vecMulVec, star_star]

private lemma weighted_outer_sum_eq_matrix_product {N R : ℕ} (s : Fin R → ComplexVec N) (c : Matrix (Fin R) (Fin R) ℂ) :
    weightedOuterSum s c = Matrix.of (fun l k => s k l) * cᵀ * (Matrix.of (fun l k => s k l))ᴴ := by
  ext l m
  simp only [weightedOuterSum, Matrix.sum_apply, Matrix.smul_apply, vecMulVec_apply, Pi.star_apply, smul_eq_mul,
    mul_apply, of_apply, transpose_apply, conjTranspose_apply, Finset.sum_mul]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun k _ => ?_
  ring

theorem exists_projected_outer_factorization {N n R : ℕ} {y : ComplexVec N} {s : Fin R → ComplexVec N} {V : Fin n → ComplexVec N}
    (hy : normSq2 y = 1) (hs : ∀ i, s i ∈ Submodule.span ℂ (Set.range (Fin.cons y V : Fin (n + 1) → ComplexVec N))) :
    ∃ U : Matrix (Fin N) (Fin n) ℂ, ∃ M : Matrix (Fin R) (Fin n) ℂ, ∀ c : Matrix (Fin R) (Fin R) ℂ,
      orthogonalProj y * weightedOuterSum s c * orthogonalProj y = U * (Mᴴ * cᵀ * M) * Uᴴ := by
  choose g hg using fun i => (Submodule.mem_span_range_iff_exists_fun ℂ).1 (hs i)
  set P := orthogonalProj y with hPEq
  have hPs : ∀ k, P *ᵥ s k = ∑ a, g k a.succ • P *ᵥ V a := by
    intro k
    rw [← hg k, mulVec_sum, Fin.sum_univ_succ]
    simp only [mulVec_smul, Fin.cons_zero, Fin.cons_succ]
    rw [hPEq, orthogonal_proj_mulVec_self hy, smul_zero, zero_add]
  refine ⟨Matrix.of fun l a => (P *ᵥ V a) l, Matrix.of fun i a => star (g i a.succ), fun c => ?_⟩
  set S : Matrix (Fin N) (Fin R) ℂ := Matrix.of fun l k => s k l
  set U : Matrix (Fin N) (Fin n) ℂ := Matrix.of fun l a => (P *ᵥ V a) l
  set M : Matrix (Fin R) (Fin n) ℂ := Matrix.of fun i a => star (g i a.succ)
  have hPIn : P * S = U * Mᴴ := by
    ext l k
    have := congrFun (hPs k) l
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul] at this
    simp only [mul_apply, S, U, M, of_apply, conjTranspose_apply, star_star]
    rw [show (∑ m, P l m * s k m) = (P *ᵥ s k) l from rfl, this]
    exact Finset.sum_congr rfl fun a _ => mul_comm _ _
  have hSP : Sᴴ * P = M * Uᴴ := by
    have := congrArg conjTranspose hPIn
    rwa [conjTranspose_mul, conjTranspose_mul, conjTranspose_conjTranspose, hPEq, orthogonal_proj_conjTranspose,
      ← hPEq] at this
  rw [weighted_outer_sum_eq_matrix_product]
  calc P * (S * cᵀ * Sᴴ) * P = (P * S) * cᵀ * (Sᴴ * P) := by simp only [Matrix.mul_assoc]
    _ = U * (Mᴴ * cᵀ * M) * Uᴴ := by rw [hPIn, hSP]; simp only [Matrix.mul_assoc]

end ArithmeticCore.Hyperbolic2.ComplexBranchEstimates.CertificateOfIdempotenceAndForms.HermitianFormsAndProjectedFactorization
