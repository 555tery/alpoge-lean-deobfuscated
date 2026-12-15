/- Reading edition
Constructs the orthogonal projection associated with an independent frame, proves its span
invariance and continuity, and represents the projective form by a positive semidefinite
matrix.
-/

import P.Hyperbolicity.A.AnalyticImplicationsForPeriodWeights

noncomputable section

open MeasureTheory Metric Set Filter Topology Complex Matrix
open scoped ContDiff ComplexOrder

namespace ArithmeticCore.Hyperbolic2.ComplexBranchEstimates.MetricMatrixExistsOfBaseAndIdempotence.FrameAndProjectiveMatrices

variable {N M k : ℕ}

def frameProjection (F : Fin k → ComplexVec N) : Matrix (Fin N) (Fin N) ℂ :=
  Matrix.of (fun i a => F a i) * ((Matrix.of fun i a => F a i)ᴴ * Matrix.of (fun i a => F a i))⁻¹ *
    (Matrix.of fun i a => F a i)ᴴ

private def columnMatrix (F : Fin k → ComplexVec N) : Matrix (Fin N) (Fin k) ℂ := Matrix.of fun i a => F a i

private lemma frame_projection_eq_matrix_product (F : Fin k → ComplexVec N) :
    frameProjection F = columnMatrix F * ((columnMatrix F)ᴴ * columnMatrix F)⁻¹ * (columnMatrix F)ᴴ := rfl

private lemma frame_matrix_mul_vec_eq_sum (F : Fin k → ComplexVec N) (c : Fin k → ℂ) : columnMatrix F *ᵥ c = ∑ a, c a • F a := by
  ext i
  simp [columnMatrix, mulVec, dotProduct, Finset.sum_apply, mul_comm]

private lemma frame_matrix_mul_vec_mem_span (F : Fin k → ComplexVec N) (c : Fin k → ℂ) :
    columnMatrix F *ᵥ c ∈ Submodule.span ℂ (Set.range F) := by
  rw [frame_matrix_mul_vec_eq_sum]
  exact Submodule.sum_mem _ fun a _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨a, rfl⟩)

private lemma gram_matrix_det_ne_zero {F : Fin k → ComplexVec N} (hF : LinearIndependent ℂ F) :
    ((columnMatrix F)ᴴ * columnMatrix F).det ≠ 0 := by
  intro h
  obtain ⟨v, hWitness, hNz2⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr h
  have h1 : star (columnMatrix F *ᵥ v) ⬝ᵥ (columnMatrix F *ᵥ v) = 0 := by
    rw [star_mulVec, ← dotProduct_mulVec, mulVec_mulVec, hNz2, dotProduct_zero]
  have h2 : columnMatrix F *ᵥ v = 0 := dotProduct_star_self_eq_zero.mp h1
  rw [frame_matrix_mul_vec_eq_sum] at h2
  exact hWitness (funext (Fintype.linearIndependent_iff.mp hF v h2))

theorem frame_projection_mul_vec_mem_span (F : Fin k → ComplexVec N) (V : ComplexVec N) :
    frameProjection F *ᵥ V ∈ Submodule.span ℂ (Set.range F) := by
  rw [frame_projection_eq_matrix_product, ← mulVec_mulVec, ← mulVec_mulVec]
  exact frame_matrix_mul_vec_mem_span _ _

theorem frame_projection_fixes_span {F : Fin k → ComplexVec N} (hF : LinearIndependent ℂ F) {W : ComplexVec N}
    (hW : W ∈ Submodule.span ℂ (Set.range F)) : frameProjection F *ᵥ W = W := by
  obtain ⟨c, rfl⟩ := (Submodule.mem_span_range_iff_exists_fun ℂ).mp hW
  rw [← frame_matrix_mul_vec_eq_sum, mulVec_mulVec, frame_projection_eq_matrix_product,
    show columnMatrix F * ((columnMatrix F)ᴴ * columnMatrix F)⁻¹ * (columnMatrix F)ᴴ * columnMatrix F =
      columnMatrix F * (((columnMatrix F)ᴴ * columnMatrix F)⁻¹ * ((columnMatrix F)ᴴ * columnMatrix F)) by simp only [Matrix.mul_assoc],
    nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr (gram_matrix_det_ne_zero hF)), Matrix.mul_one]

private lemma frame_projection_mul_frame_matrix {F F' : Fin k → ComplexVec N} (hF' : LinearIndependent ℂ F')
    (h : ∀ a, F a ∈ Submodule.span ℂ (Set.range F')) : frameProjection F' * columnMatrix F = columnMatrix F := by
  ext i a
  have := congrFun (frame_projection_fixes_span hF' (h a)) i
  simpa [columnMatrix, mul_apply, mulVec, dotProduct] using this

private lemma frame_projection_conj_transpose (F : Fin k → ComplexVec N) : (frameProjection F)ᴴ = frameProjection F := by
  simp [frame_projection_eq_matrix_product, conjTranspose_mul, conjTranspose_nonsing_inv, Matrix.mul_assoc]

private lemma projection_mul_of_span_le {F F' : Fin k → ComplexVec N} (hF' : LinearIndependent ℂ F')
    (h : Submodule.span ℂ (Set.range F) ≤ Submodule.span ℂ (Set.range F')) :
    frameProjection F' * frameProjection F = frameProjection F := by
  rw [frame_projection_eq_matrix_product F, ← Matrix.mul_assoc, ← Matrix.mul_assoc,
    frame_projection_mul_frame_matrix hF' fun a => h (Submodule.subset_span ⟨a, rfl⟩)]

theorem frame_projection_eq_of_span_eq {F F' : Fin k → ComplexVec N} (hF : LinearIndependent ℂ F) (hF' : LinearIndependent ℂ F')
    (h : Submodule.span ℂ (Set.range F) = Submodule.span ℂ (Set.range F')) : frameProjection F = frameProjection F' := by
  calc frameProjection F = (frameProjection F' * frameProjection F)ᴴ := by
        rw [projection_mul_of_span_le hF' h.le, frame_projection_conj_transpose]
    _ = frameProjection F * frameProjection F' := by
        rw [conjTranspose_mul, frame_projection_conj_transpose, frame_projection_conj_transpose]
    _ = frameProjection F' := projection_mul_of_span_le hF h.ge

theorem continuousAt_frame_projection {X : Type} [TopologicalSpace X] {F : X → Fin k → ComplexVec N} {x : X}
    (hc : ContinuousAt F x) (hF : LinearIndependent ℂ (F x)) : ContinuousAt (fun x => frameProjection (F x)) x := by
  have hcols : Continuous fun F : Fin k → ComplexVec N => columnMatrix F :=
    continuous_matrix fun i a => (continuous_apply i).comp (continuous_apply a)
  have hG : Continuous fun F : Fin k → ComplexVec N => (columnMatrix F)ᴴ * columnMatrix F :=
    hcols.matrix_conjTranspose.matrix_mul hcols
  have hinv : ContinuousAt (fun F : Fin k → ComplexVec N => ((columnMatrix F)ᴴ * columnMatrix F)⁻¹) (F x) := by
    refine (continuousAt_matrix_inv _ ?_).comp hG.continuousAt
    rw [Ring.inverse_eq_inv']
    exact continuousAt_inv₀ (gram_matrix_det_ne_zero hF)
  have hΦ : Continuous fun p : Matrix (Fin N) (Fin k) ℂ × Matrix (Fin k) (Fin k) ℂ => p.1 * p.2 * p.1ᴴ :=
    (continuous_fst.matrix_mul continuous_snd).matrix_mul continuous_fst.matrix_conjTranspose
  have hNondeg : ContinuousAt (fun F : Fin k → ComplexVec N => (columnMatrix F, ((columnMatrix F)ᴴ * columnMatrix F)⁻¹)) (F x) :=
    hcols.continuousAt.prodMk hinv
  have hP : ContinuousAt (fun F : Fin k → ComplexVec N => frameProjection F) (F x) :=
    ContinuousAt.comp (g := fun p : Matrix (Fin N) (Fin k) ℂ × Matrix (Fin k) (Fin k) ℂ => p.1 * p.2 * p.1ᴴ)
      (f := fun F : Fin k → ComplexVec N => (columnMatrix F, ((columnMatrix F)ᴴ * columnMatrix F)⁻¹)) hΦ.continuousAt hNondeg
  exact ContinuousAt.comp (g := fun F : Fin k → ComplexVec N => frameProjection F) hP hc

def projectiveFormMatrix (y : ComplexVec M) : Matrix (Fin M) (Fin M) ℂ :=
  ((normSq2 y : ℂ))⁻¹ • (1 : Matrix (Fin M) (Fin M) ℂ) - ((normSq2 y : ℂ) ^ 2)⁻¹ • vecMulVec y (star y)

private lemma star_dot_product_self_eq_sum_norm_sq (w : ComplexVec M) : star w ⬝ᵥ w = (normSq2 w : ℂ) := by
  simp [dotProduct, normSq2, Complex.conj_mul']

theorem projective_matrix_quadratic_form (y w : ComplexVec M) : star w ⬝ᵥ projectiveFormMatrix y *ᵥ w = (projectiveMetricSq y w : ℂ) := by
  have h1 : star w ⬝ᵥ y = star (star y ⬝ᵥ w) := star_dotProduct w y
  simp only [projectiveFormMatrix, sub_mulVec, smul_mulVec, one_mulVec, vecMulVec_mulVec, op_smul_eq_smul,
    dotProduct_sub, dotProduct_smul, smul_eq_mul, star_dot_product_self_eq_sum_norm_sq, h1]
  rw [Complex.star_def, Complex.mul_conj', projectiveMetricSq]
  by_cases hy : normSq2 y = 0
  · simp [hy]
  · push_cast
    field_simp

theorem projective_matrix_pos_semidef (hG : GramExistenceAndDeterminantChange) {y : ComplexVec M} (hy : y ≠ 0) : (projectiveFormMatrix y).PosSemidef := by
  refine PosSemidef.of_dotProduct_mulVec_nonneg ?_ fun x => ?_
  · simp [IsHermitian, projectiveFormMatrix, conjTranspose_sub, conjTranspose_smul]
  · rw [projective_matrix_quadratic_form]
    exact_mod_cast (((hG M 0).2 y hy).2 x).2.1

private lemma sum_norm_sq_ne_zero2 {y : ComplexVec M} (hy : y ≠ 0) : normSq2 y ≠ 0 := by
  intro h
  apply hy
  funext i
  have := (Finset.sum_eq_zero_iff_of_nonneg (fun i _ => by positivity)).mp h i (Finset.mem_univ i)
  simpa using this

theorem continuousAt_projective_form_matrix {y : ComplexVec M} (hy : y ≠ 0) : ContinuousAt projectiveFormMatrix y := by
  have hc : Continuous fun y : ComplexVec M => (normSq2 y : ℂ) := by
    unfold normSq2
    fun_prop
  have hNonzero : (normSq2 y : ℂ) ≠ 0 := by exact_mod_cast sum_norm_sq_ne_zero2 hy
  change ContinuousAt (fun y : ComplexVec M => ((normSq2 y : ℂ))⁻¹ • (1 : Matrix (Fin M) (Fin M) ℂ) -
    ((normSq2 y : ℂ) ^ 2)⁻¹ • vecMulVec y (star y)) y
  exact ((hc.continuousAt.inv₀ hNonzero).smul continuousAt_const).sub
    (((hc.continuousAt.pow 2).inv₀ (pow_ne_zero 2 hNonzero)).smul
      (continuous_id.matrix_vecMulVec continuous_star).continuousAt)

theorem matrix_eq_of_quadratic_forms_eq {A B : Matrix (Fin M) (Fin M) ℂ}
    (h : ∀ V, star V ⬝ᵥ A *ᵥ V = star V ⬝ᵥ B *ᵥ V) : A = B := by
  rw [← sub_eq_zero]
  set D := A - B
  have hq : ∀ V, star V ⬝ᵥ D *ᵥ V = 0 := fun V => by simp [D, sub_mulVec, dotProduct_sub, h V]
  have hb : ∀ u v : ComplexVec M, star u ⬝ᵥ D *ᵥ v = 0 := by
    intro u v
    have e1 := hq (u + v)
    have e2 := hq (u + I • v)
    simp only [star_add, star_smul, mulVec_add, mulVec_smul, add_dotProduct, dotProduct_add, smul_dotProduct,
      dotProduct_smul, hq u, hq v, smul_eq_mul, Complex.star_def, Complex.conj_I, mul_zero, add_zero,
      zero_add] at e1 e2
    linear_combination (e1 - I * e2) / 2 +
      (star u ⬝ᵥ D *ᵥ v - star v ⬝ᵥ D *ᵥ u) / 2 * Complex.I_sq
  ext i j
  have := hb (Pi.single i 1) (Pi.single j 1)
  simpa [mulVec_single, single_dotProduct] using this

theorem quadratic_form_conj_transpose_mul2 (A : Matrix (Fin M) (Fin N) ℂ) (Q : Matrix (Fin M) (Fin M) ℂ)
    (V : ComplexVec N) : star V ⬝ᵥ (Aᴴ * Q * A) *ᵥ V = star (A *ᵥ V) ⬝ᵥ Q *ᵥ (A *ᵥ V) := by
  rw [← mulVec_mulVec, ← mulVec_mulVec, dotProduct_mulVec, ← star_mulVec]

end ArithmeticCore.Hyperbolic2.ComplexBranchEstimates.MetricMatrixExistsOfBaseAndIdempotence.FrameAndProjectiveMatrices
