/- Reading edition
Proves chain rules for chart transition maps, determinant multiplicativity and positivity
transfer, smoothness of holomorphic transitions, and that orientation-preserving smooth
compatibility of charts is symmetric and transitive.
-/

import Mathlib
set_option autoImplicit false

namespace ProjectiveVarieties2.OperatorModel.OrientedChartTransitions
open Filter Topology Set
open scoped ContDiff
variable {F M : Type} [NormedAddCommGroup F] [TopologicalSpace M] {a b : OpenPartialHomeomorph M F} (c : OpenPartialHomeomorph M F) {x : M}

theorem transition_eventuallyEq_comp2 (ha : x ∈ a.source) (hb : x ∈ b.source) : c ∘ a.symm =ᶠ[𝓝 (a x)] (c ∘ b.symm) ∘ (b ∘ a.symm) :=
  ((a.continuousAt_symm (a.map_source ha)).eventually (b.open_source.mem_nhds (by rwa [a.left_inv ha]))).mono fun _ h => congrArg c (b.left_inv h).symm
theorem differentiableAt_transition_comp {𝕜 : Type} [NontriviallyNormedField 𝕜] [NormedSpace 𝕜 F] (ha : x ∈ a.source) (hb : x ∈ b.source) (h : DifferentiableAt 𝕜 (b ∘ a.symm) (a x))
    (h' : DifferentiableAt 𝕜 (c ∘ b.symm) (b x)) : DifferentiableAt 𝕜 (c ∘ a.symm) (a x) ∧
      fderiv 𝕜 (c ∘ a.symm) (a x) = fderiv 𝕜 (c ∘ b.symm) (b x) ∘L fderiv 𝕜 (b ∘ a.symm) (a x) := by
  have e : (b ∘ a.symm) (a x) = b x := congrArg b (a.left_inv ha)
  rw [← e] at h' ⊢
  have := (h'.hasFDerivAt.comp (a x) h.hasFDerivAt).congr_of_eventuallyEq (transition_eventuallyEq_comp2 c ha hb)
  exact ⟨this.differentiableAt, this.fderiv⟩
variable [NormedSpace ℂ F]
theorem contDiffAt_transition_comp (ha : x ∈ a.source) (hb : x ∈ b.source) (h : ContDiffAt ℝ ∞ (b ∘ a.symm) (a x)) (h' : ContDiffAt ℝ ∞ (c ∘ b.symm) (b x)) :
    ContDiffAt ℝ ∞ (c ∘ a.symm) (a x) ∧ fderiv ℝ (c ∘ a.symm) (a x) = fderiv ℝ (c ∘ b.symm) (b x) ∘L fderiv ℝ (b ∘ a.symm) (a x) := by
  refine ⟨?_, (differentiableAt_transition_comp c ha hb (h.differentiableAt (by simp)) (h'.differentiableAt (by simp))).2⟩
  have e : (b ∘ a.symm) (a x) = b x := congrArg b (a.left_inv ha)
  rw [← e] at h'
  exact (h'.comp (a x) h).congr_of_eventuallyEq (transition_eventuallyEq_comp2 c ha hb)
theorem fderiv_chart_comp_symm (ha : x ∈ a.source) : fderiv ℝ (a ∘ a.symm) (a x) = .id ℝ F :=
  (show a ∘ a.symm =ᶠ[𝓝 (a x)] id from a.eventually_right_inverse (a.map_source ha)).fderiv_eq.trans fderiv_id
theorem fderiv_transition_inv_comp (ha : x ∈ a.source) (hb : x ∈ b.source) (h : ContDiffAt ℝ ∞ (b ∘ a.symm) (a x)) (h' : ContDiffAt ℝ ∞ (a ∘ b.symm) (b x)) :
    fderiv ℝ (a ∘ b.symm) (b x) ∘L fderiv ℝ (b ∘ a.symm) (a x) = .id ℝ F := (contDiffAt_transition_comp a ha hb h h').2.symm.trans (fderiv_chart_comp_symm ha)
theorem det_comp2 (A B : F →L[ℝ] F) : (A ∘L B).det = A.det * B.det := LinearMap.det_comp A.toLinearMap B.toLinearMap
theorem det_mul_det_of_comp_eq_id {A B : F →L[ℝ] F} (h : A ∘L B = .id ℝ F) : A.det * B.det = 1 := (det_comp2 A B).symm.trans ((congrArg _ h).trans LinearMap.det_id)
theorem det_pos_of_rightInverse {A B : F →L[ℝ] F} (h : A ∘L B = .id ℝ F) (p : 0 < B.det) : 0 < A.det := (pos_iff_pos_of_mul_pos ((det_mul_det_of_comp_eq_id h).symm ▸ one_pos)).2 p
theorem complex_linear {f : F → F} {y : F} (h : DifferentiableAt ℂ f y) (v : F) : fderiv ℝ f y (Complex.I • v) = Complex.I • fderiv ℝ f y v := by
  rw [(h.hasFDerivAt.restrictScalars ℝ).fderiv]
  exact (fderiv ℂ f y).map_smul _ v
theorem regular_of_holomorphic_transition (hHolSmooth : ∀ (f : F → F) (O : Set F), IsOpen O → DifferentiableOn ℂ f O → ContDiffOn ℂ ∞ f O)
    (h : ∀ x, x ∈ a.source → x ∈ b.source → DifferentiableAt ℂ (b ∘ a.symm) (a x)) (ha : x ∈ a.source) (hb : x ∈ b.source) : ContDiffAt ℝ ∞ (b ∘ a.symm) (a x) := by
  have o := a.isOpen_inter_preimage_symm b.open_source
  refine ((hHolSmooth _ _ o fun y m => ?_).contDiffAt (o.mem_nhds ⟨a.map_source ha, show a.symm (a x) ∈ b.source by rwa [a.left_inv ha]⟩)).restrict_scalars ℝ
  have := h _ (a.map_target m.1) m.2
  rw [a.right_inv m.1] at this
  exact this.differentiableWithinAt
theorem sym [FiniteDimensional ℝ F] (ha : x ∈ a.source) (hb : x ∈ b.source) (h : ContDiffAt ℝ ∞ (b ∘ a.symm) (a x))
    (d : (fderiv ℝ (b ∘ a.symm) (a x)).det ≠ 0) : ContDiffAt ℝ ∞ (a ∘ b.symm) (b x) := by
  have := FiniteDimensional.complete ℝ F
  have e : (a.symm.trans b).symm (b x) = a x := congrArg a (b.left_inv hb)
  refine (a.symm.trans b).contDiffAt_symm (f₀' := (fderiv ℝ (b ∘ a.symm) (a x)).toContinuousLinearEquivOfDetNeZero d)
    ⟨b.map_source hb, show b.symm (b x) ∈ a.source by rwa [b.left_inv hb]⟩ ?_ ?_ <;> rw [e]
  · rw [ContinuousLinearMap.coe_toContinuousLinearEquivOfDetNeZero]
    exact (h.differentiableAt (by simp)).hasFDerivAt
  · exact h
def R (a b : OpenPartialHomeomorph M F) (x : M) : Prop :=
  ContDiffAt ℝ ∞ (b ∘ a.symm) (a x) ∧ ContDiffAt ℝ ∞ (a ∘ b.symm) (b x) ∧ 0 < (fderiv ℝ (b ∘ a.symm) (a x)).det
theorem R.symm (h : R a b x) (ha : x ∈ a.source) (hb : x ∈ b.source) : R b a x := ⟨h.2.1, h.1, det_pos_of_rightInverse (fderiv_transition_inv_comp ha hb h.1 h.2.1) h.2.2⟩
theorem R.trans {c : OpenPartialHomeomorph M F} (h : R a b x) (h' : R b c x) (ha : x ∈ a.source) (hb : x ∈ b.source) (hc : x ∈ c.source) : R a c x :=
  ⟨(contDiffAt_transition_comp c ha hb h.1 h'.1).1, (contDiffAt_transition_comp a hc hb h'.2.1 h.2.1).1, by rw [(contDiffAt_transition_comp c ha hb h.1 h'.1).2, det_comp2]; exact mul_pos h'.2.2 h.2.2⟩

end ProjectiveVarieties2.OperatorModel.OrientedChartTransitions
