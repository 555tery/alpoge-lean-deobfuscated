/- Reading edition
Collects identities for Hermitian quadratic forms, including Hermitian symmetrization,
inverse matrix forms, squared norm scaling, and the projection formula for the transverse
ratio, which vanishes in dimension one.
-/

import P.Hyperbolicity.A.AnalyticImplicationsForPeriodWeights

noncomputable section

open Metric Set Filter Topology Complex Matrix
open scoped ContDiff ComplexOrder

namespace ArithmeticCore.Hyperbolic2.HermitianQuadraticFormFacts

theorem hermitian_form_smul3 {k : ℕ} (H : Matrix (Fin k) (Fin k) ℂ) (a : ℂ) (V : ComplexVec k) :
    realQuadraticForm H (a • V) = ‖a‖ ^ 2 * realQuadraticForm H V := by
  simp only [realQuadraticForm, star_smul, Matrix.mulVec_smul, smul_dotProduct, dotProduct_smul, smul_eq_mul]
  rw [← mul_assoc, Complex.star_def, Complex.mul_conj', ← Complex.ofReal_pow, Complex.re_ofReal_mul]

theorem quadForm_hermitianPart_eq {k : ℕ} (c : Fin k → Fin k → ℂ) (V : ComplexVec k) :
    realQuadraticForm (Matrix.of fun i j => (c i j + star (c j i)) / 2) V = realQuadraticForm (Matrix.of c) V := by
  have key : ∀ i j, (star (V i) * ((c i j + star (c j i)) / 2 * V j)).re
      = ((star (V i) * (c i j * V j)).re + (star (V j) * (c j i * V i)).re) / 2 := by
    intro i j
    have h2 : (star (V i) * (star (c j i) * V j)).re = (star (V j) * (c j i * V i)).re := by
      rw [← Complex.conj_re]; congr 1; simp; ring
    rw [← h2, show star (V i) * ((c i j + star (c j i)) / 2 * V j)
      = (star (V i) * (c i j * V j) + star (V i) * (star (c j i) * V j)) / 2 by ring]
    simp [Complex.div_ofNat_re]
  simp only [realQuadraticForm, dotProduct, mulVec, Matrix.of_apply, Finset.mul_sum, Complex.re_sum, Pi.star_apply, key]
  simp only [add_div, Finset.sum_add_distrib]
  rw [Finset.sum_comm (f := fun i j => (star (V j) * (c j i * V i)).re / 2)]
  simp only [← Finset.sum_add_distrib]
  congr 1; ext i; congr 1; ext j; ring

theorem hermitian_form_pos_of_pos_def {k : ℕ} {H : Matrix (Fin k) (Fin k) ℂ} (hH : H.PosDef) {V : ComplexVec k} (hV : V ≠ 0) :
    0 < realQuadraticForm H V :=
  (Complex.pos_iff.mp (hH.dotProduct_mulVec_pos hV)).1

private theorem star_dot_mulVec_eq_quadForm {k : ℕ} {H : Matrix (Fin k) (Fin k) ℂ} (hH : H.IsHermitian) (V : ComplexVec k) :
    star V ⬝ᵥ H *ᵥ V = (realQuadraticForm H V : ℂ) := by
  have h := hH.star_dotProduct_mulVec_comm V V
  apply Complex.ext
  · simp [realQuadraticForm]
  · have := congrArg Complex.im h
    simp only [Complex.star_def, Complex.conj_im] at this
    simp only [Complex.ofReal_im]
    linarith

theorem star_mul_vec_dot_product_eq_hermitian_form {k : ℕ} {H : Matrix (Fin k) (Fin k) ℂ} (hH : H.IsHermitian) (V : ComplexVec k) :
    star (H *ᵥ V) ⬝ᵥ V = (realQuadraticForm H V : ℂ) := by
  rw [star_mulVec, hH.eq, ← dotProduct_mulVec, star_dot_mulVec_eq_quadForm hH]

theorem quadForm_inv_mulVec_eq {k : ℕ} {H : Matrix (Fin k) (Fin k) ℂ} (hH : H.PosDef) (V : ComplexVec k) :
    realQuadraticForm H⁻¹ (H *ᵥ V) = realQuadraticForm H V := by
  have hu : IsUnit H.det := (Matrix.isUnit_iff_isUnit_det H).mp hH.isUnit
  have : H⁻¹ *ᵥ (H *ᵥ V) = V := by rw [mulVec_mulVec, nonsing_inv_mul H hu, one_mulVec]
  unfold realQuadraticForm
  rw [this, star_mul_vec_dot_product_eq_hermitian_form hH.isHermitian, Complex.ofReal_re]
  rfl

theorem norm_star_dot_sq_le_form_mul_inv_form {k : ℕ} {H : Matrix (Fin k) (Fin k) ℂ} (hH : H.PosDef) (l V : ComplexVec k) :
    ‖star l ⬝ᵥ V‖ ^ 2 ≤ realQuadraticForm H V * realQuadraticForm H⁻¹ l := by
  have hu : IsUnit H.det := (Matrix.isUnit_iff_isUnit_det H).mp hH.isUnit
  have hIntegralInv2 : H⁻¹.IsHermitian := hH.isHermitian.inv
  set μ := H⁻¹ *ᵥ l
  have h1 : star μ ⬝ᵥ H *ᵥ V = star l ⬝ᵥ V := by
    rw [star_mulVec, hIntegralInv2.eq, ← dotProduct_mulVec, mulVec_mulVec, nonsing_inv_mul H hu, one_mulVec]
  have h2 : realQuadraticForm H μ = realQuadraticForm H⁻¹ l := by
    have : H *ᵥ μ = l := by rw [mulVec_mulVec, mul_nonsing_inv H hu, one_mulVec]
    unfold realQuadraticForm; rw [this, star_mulVec, hIntegralInv2.eq, ← dotProduct_mulVec]
  have cs := hH.star_dotProduct_mulVec_mul_le μ V
  rw [h1, star_dot_mulVec_eq_quadForm hH.isHermitian, star_dot_mulVec_eq_quadForm hH.isHermitian, h2, Complex.star_def,
    Complex.conj_mul'] at cs
  have := (Complex.le_def.mp cs).1
  simp only [← Complex.ofReal_pow, ← Complex.ofReal_mul, Complex.ofReal_re] at this
  linarith

private theorem normSq_eq_star_dot_self {N : ℕ} (w : ComplexVec N) : (normSq2 w : ℂ) = star w ⬝ᵥ w := by
  simp only [normSq2, dotProduct, Pi.star_apply, Complex.star_def, Complex.conj_mul']
  push_cast; rfl

private theorem normSq_smul7 {N : ℕ} (a : ℂ) (w : ComplexVec N) : normSq2 (a • w) = ‖a‖ ^ 2 * normSq2 w := by
  simp only [normSq2, Pi.smul_apply, smul_eq_mul, norm_mul, mul_pow, Finset.mul_sum]

theorem normSq_smul_projection_eq {N : ℕ} {x : ComplexVec N} (hx : x ≠ 0) (V : ComplexVec N) (a : ℂ) :
    normSq2 (a • (V - ((star x ⬝ᵥ V) / (normSq2 x : ℂ)) • x)) = normSq2 (a • x) * projectiveMetricSq x V := by
  have hnx : 0 < normSq2 x := by
    obtain ⟨i, hi⟩ := Function.ne_iff.mp hx
    exact lt_of_lt_of_le (pow_pos (norm_pos_iff.mpr hi) 2) (Finset.single_le_sum (f := fun i => ‖x i‖ ^ 2)
      (fun i _ => by positivity) (Finset.mem_univ i))
  rw [normSq_smul7, normSq_smul7, projectiveMetricSq]
  have hsub : normSq2 (V - ((star x ⬝ᵥ V) / (normSq2 x : ℂ)) • x) = normSq2 V - ‖star x ⬝ᵥ V‖ ^ 2 / normSq2 x := by
    apply Complex.ofReal_injective
    have hpV : star V ⬝ᵥ x = star (star x ⬝ᵥ V) := by
      rw [star_dotProduct]
    have hn : (normSq2 x : ℂ) ≠ 0 := by exact_mod_cast hnx.ne'
    rw [normSq_eq_star_dot_self]
    simp only [star_sub, star_smul, dotProduct_sub, sub_dotProduct, dotProduct_smul, smul_dotProduct,
      smul_eq_mul, hpV, ← normSq_eq_star_dot_self]
    push_cast
    rw [← Complex.conj_mul', star_div₀, Complex.star_def, Complex.conj_ofReal]
    field_simp
    ring
  rw [hsub]
  field_simp

theorem transverseRatio_dim_one_eq_zero (y V : ComplexVec 1) : projectiveMetricSq y V = 0 := by
  simp [projectiveMetricSq, normSq2, dotProduct, mul_pow]

end ArithmeticCore.Hyperbolic2.HermitianQuadraticFormFacts
