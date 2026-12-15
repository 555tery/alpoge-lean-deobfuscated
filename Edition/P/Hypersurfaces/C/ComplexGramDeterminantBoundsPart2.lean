/- Reading edition
Characterizes positivity of complex Gram determinants by linear independence and derives
determinant bounds and equality formulas using orthonormal bases.
-/

import P.Hypersurfaces.S.SmoothFormMetricStructures

noncomputable section
open Matrix InnerProductSpace Module
open scoped InnerProductSpace ComplexOrder

namespace SmoothHypersurfaces2.OperatorModel.firstModel
variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℂ V] {p : ℕ} (x : Fin p → V)

theorem gram_det_nonneg : 0 ≤ gramDet x := (Complex.nonneg_iff.1 (posSemidef_gram ℂ x).det_nonneg).1

theorem gram_det_pos_iff_linear_independent : 0 < gramDet x ↔ LinearIndependent ℂ x := by
  rw [← posDef_gram_iff_linearIndependent]
  refine ⟨fun h => (posSemidef_gram ℂ x).posDef_iff_isUnit.2 ((isUnit_iff_isUnit_det _).2 (Ne.isUnit fun z => ?_)), fun h => (Complex.pos_iff.1 h.det_pos).1⟩
  rw [gramDet, z] at h
  exact h.false

theorem gram_det_linear_combination (g : Matrix (Fin p) (Fin p) ℂ) : gramDet (fun a => ∑ b, g a b • x b) = ‖g.det‖ ^ 2 * gramDet x := by
  have e : gram ℂ (fun a => ∑ b, g a b • x b) = gᵀᴴ * gram ℂ x * gᵀ := by
    ext a b
    simp only [gram_apply, inner_sum, sum_inner, inner_smul_left, inner_smul_right, mul_apply, conjTranspose_apply, transpose_apply, Finset.sum_mul, Finset.mul_sum]
    exact Finset.sum_congr rfl fun c _ => Finset.sum_congr rfl fun c' _ => by rw [mul_comm]; rfl
  rw [gramDet, e, det_mul, det_mul, det_conjTranspose, det_transpose, mul_right_comm, Complex.star_def, Complex.conj_mul', ← Complex.ofReal_pow, Complex.re_ofReal_mul]
  rfl

theorem orthonormal_expansion_and_det_sq {W : Submodule ℂ V} (e : OrthonormalBasis (Fin p) ℂ W) (h : ∀ b, x b ∈ W) :
    (∀ b, ∑ a, ⟪(e a : V), x b⟫_ℂ • (e a : V) = x b) ∧ ‖(of fun a b => ⟪(e a : V), x b⟫_ℂ).det‖ ^ 2 = gramDet x := by
  have s : ∀ b, ∑ a, ⟪(e a : V), x b⟫_ℂ • (e a : V) = x b := fun b => by simpa using congrArg Subtype.val (e.sum_repr' ⟨x b, h b⟩)
  have o : gram ℂ (fun a => (e a : V)) = 1 := gram_eq_one_iff_orthonormal.2 (W.subtypeₗᵢ.orthonormal_comp_iff.2 e.orthonormal)
  have k := gram_det_linear_combination (fun a => (e a : V)) (of fun a b => ⟪(e a : V), x b⟫_ℂ)ᵀ
  rw [det_transpose, show gramDet (fun a => (e a : V)) = 1 by rw [gramDet, o, det_one, Complex.one_re], mul_one] at k
  exact ⟨s, k.symm.trans (congrArg gramDet (funext s))⟩

theorem pair2 (y : Fin p → V) : ‖(of fun a b => ⟪y a, x b⟫_ℂ).det‖ ^ 2 ≤ gramDet x * ∏ a, ‖y a‖ ^ 2 := by
  by_cases li : LinearIndependent ℂ x
  · have : FiniteDimensional ℂ (Submodule.span ℂ (Set.range x)) := FiniteDimensional.span_of_finite ℂ (Set.finite_range x)
    obtain ⟨f, f1, f2⟩ : ∃ f : Fin p → Submodule.span ℂ (Set.range x), (∀ a, ‖f a‖ ≤ ‖y a‖) ∧ ∀ a u, ⟪f a, u⟫_ℂ = ⟪y a, (u : V)⟫_ℂ :=
      ⟨fun a => (Submodule.span ℂ (Set.range x)).orthogonalProjection (y a), fun a => Submodule.norm_orthogonalProjection_apply_le _ _,
        fun a u => Submodule.inner_orthogonalProjection_eq_of_mem_right u (y a)⟩
    have d := gramSchmidtOrthonormalBasis_det (finrank_span_eq_card li) f
    generalize gramSchmidtOrthonormalBasis (finrank_span_eq_card li) f = e at d
    obtain ⟨s, t⟩ := orthonormal_expansion_and_det_sq x e fun b => Submodule.subset_span ⟨b, rfl⟩
    have m : (of fun a b => ⟪y a, x b⟫_ℂ) = (e.toBasis.toMatrix f)ᴴ * of fun a b => ⟪(e a : V), x b⟫_ℂ := by
      ext a b
      rw [of_apply, mul_apply]
      conv_lhs => rw [← s b, inner_sum]
      refine Finset.sum_congr rfl fun c _ => ?_
      rw [inner_smul_right, ← f2, conjTranspose_apply, Basis.toMatrix_apply, e.coe_toBasis_repr_apply, e.repr_apply_apply, of_apply, mul_comm, ← inner_conj_symm]
      rfl
    rw [m, det_mul, norm_mul, mul_pow, t, mul_comm, det_conjTranspose, norm_star, ← Basis.det_apply, d, norm_prod, ← Finset.prod_pow]
    refine mul_le_mul_of_nonneg_left (Finset.prod_le_prod₀ (fun _ _ => sq_nonneg _) fun a _ => pow_le_pow_left₀ (norm_nonneg _) ?_ 2) (gram_det_nonneg x)
    exact (norm_inner_le_norm _ _).trans (by rw [e.orthonormal.1, one_mul]; exact f1 a)
  · obtain ⟨c, z, i, n⟩ := Fintype.not_linearIndependent_iff.1 li
    rw [exists_mulVec_eq_zero_iff.1 ⟨c, fun q => n (congrFun q i), funext fun a => by
      simpa [inner_sum, inner_smul_right, mulVec, dotProduct, mul_comm] using congrArg (⟪y a, ·⟫_ℂ) z⟩, norm_zero, zero_pow two_ne_zero]
    exact mul_nonneg (gram_det_nonneg x) (Finset.prod_nonneg fun _ _ => sq_nonneg _)

theorem gram_det_le_prod_norm_sq : gramDet x ≤ ∏ a, ‖x a‖ ^ 2 := by
  rcases (gram_det_nonneg x).eq_or_lt with z | h
  · exact z ▸ Finset.prod_nonneg fun _ _ => sq_nonneg _
  · exact le_of_mul_le_mul_left (((sq _).symm.trans_le (pow_le_pow_left₀ h.le (Complex.re_le_norm _) 2)).trans (pair2 x x)) h

theorem exists_orthonormal_of_gram_det_pos (h : 0 < gramDet x) : ∃ y : Fin p → V, Orthonormal ℂ y ∧ Submodule.span ℂ (Set.range y) = Submodule.span ℂ (Set.range x) ∧
    ‖(of fun a b => ⟪y a, x b⟫_ℂ).det‖ ^ 2 = gramDet x := by
  have : FiniteDimensional ℂ (Submodule.span ℂ (Set.range x)) := FiniteDimensional.span_of_finite ℂ (Set.finite_range x)
  have e := gramSchmidtOrthonormalBasis (finrank_span_eq_card ((gram_det_pos_iff_linear_independent x).1 h)) 0
  obtain ⟨s, t⟩ := orthonormal_expansion_and_det_sq x e fun b => Submodule.subset_span ⟨b, rfl⟩
  refine ⟨fun a => e a, (Submodule.span ℂ (Set.range x)).subtypeₗᵢ.orthonormal_comp_iff.2 e.orthonormal, le_antisymm (Submodule.span_le.2 ?_) (Submodule.span_le.2 ?_), t⟩
  · rintro _ ⟨a, rfl⟩
    exact (e a).2
  · rintro _ ⟨b, rfl⟩
    rw [← s b]
    exact Submodule.sum_mem _ fun a _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨a, rfl⟩)

end SmoothHypersurfaces2.OperatorModel.firstModel
