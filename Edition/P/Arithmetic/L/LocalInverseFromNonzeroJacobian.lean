/- Reading edition
Shows that a family of smooth functions on an open set with nonvanishing Jacobian
determinant at a point admits a holomorphic local inverse on a small ball around its
image.
-/

module
public import P.Arithmetic.H.HolomorphicFunctionAlgebraAndJacobian
public import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ContDiff

@[expose] public section

noncomputable section

namespace ArithmeticCore.HeightUnderFieldExtension

theorem holomorphicAlgebra.exists_local_inverse_of_jacobian_ne_zero {ι : Type} [Fintype ι] [DecidableEq ι] {U :
    TopologicalSpace.Opens (ι → ℂ)}
    (f : ι → holomorphicAlgebra U) (x₀ : U) (h : (holomorphicAlgebra.jacobianDet6 f).1 x₀ ≠ 0) :
    ∃ (r : ℝ) (ψ : (ι → ℂ) → ι → ℂ), 0 < r ∧ DifferentiableOn ℂ ψ (Metric.ball (fun i => (f i).1 x₀) r) ∧
      ψ (fun i => (f i).1 x₀) = x₀.1 ∧ ∀ v ∈ Metric.ball (fun i => (f i).1 x₀) r,
        ∃ hWitness : ψ v ∈ U, ∀ i, (f i).1 ⟨ψ v, hWitness⟩ = v i := by
  let F : (ι → ℂ) → ι → ℂ := fun x i => holomorphicAlgebra.extend2 (f i) x
  have hContDiff : ContDiffOn ℂ ((⊤ : ℕ∞) : WithTop ℕ∞) F U := contDiffOn_pi.2 fun i => holomorphicAlgebra.cont_diff_on_extend (f i)
  have hContDiffAt : ContDiffAt ℂ 1 F x₀ := (hContDiff.contDiffAt (U.isOpen.mem_nhds x₀.2)).of_le (by exact_mod_cast le_top)
  have hdiff : ∀ i, DifferentiableAt ℂ (holomorphicAlgebra.extend2 (f i)) x₀ :=
    fun i => holomorphicAlgebra.differentiable_at_extend (f i) x₀.2
  have hDetNeZero : LinearMap.det (fderiv ℂ F x₀ : (ι → ℂ) →ₗ[ℂ] ι → ℂ) ≠ 0 := by
    rw [holomorphicAlgebra.jacobian_det_apply] at h
    rw [← LinearMap.det_toMatrix']
    convert h using 2
    ext s t
    simp [LinearMap.toMatrix'_apply, F, fderiv_pi hdiff]
  let e : (ι → ℂ) ≃L[ℂ] ι → ℂ := (LinearMap.equivOfDetNeZero _ hDetNeZero).toContinuousLinearEquiv
  have he : (e : (ι → ℂ) →L[ℂ] ι → ℂ) = fderiv ℂ F x₀ := rfl
  have hF' : HasFDerivAt F (e : (ι → ℂ) →L[ℂ] ι → ℂ) x₀ := by
    rw [he]
    exact (hContDiffAt.differentiableAt one_ne_zero).hasFDerivAt
  have hs : HasStrictFDerivAt F (e : (ι → ℂ) →L[ℂ] ι → ℂ) x₀ := hContDiffAt.hasStrictFDerivAt' hF' one_ne_zero
  have hInvContDiff : ContDiffAt ℂ 1 (hs.localInverse F e x₀) (F x₀) := hContDiffAt.to_localInverse hF' one_ne_zero
  have hx₀ : F x₀ = fun i => (f i).1 x₀ := funext fun i => holomorphicAlgebra.extend_apply2 (f i) x₀
  have hU : hs.localInverse F e x₀ ⁻¹' U ∈ nhds (F x₀) := by
    apply hs.localInverse_continuousAt.preimage_mem_nhds
    rw [hs.localInverse_apply_image]
    exact U.isOpen.mem_nhds x₀.2
  have hInvDiff : ∀ᶠ y in nhds (F x₀), DifferentiableAt ℂ (hs.localInverse F e x₀) y ∧
      hs.localInverse F e x₀ y ∈ U ∧ F (hs.localInverse F e x₀ y) = y := by
    filter_upwards [hInvContDiff.eventually (by simp), hs.eventually_right_inverse, hU] with y h₁ h₂ h₃
    exact ⟨h₁.differentiableAt one_ne_zero, h₃, h₂⟩
  rw [hx₀] at hInvDiff
  obtain ⟨r, hr, hball⟩ := Metric.eventually_nhds_iff_ball.1 hInvDiff
  refine ⟨r, hs.localInverse F e x₀, hr, fun y hy => (hball y hy).1.differentiableWithinAt, ?_,
    fun v hWitness => ⟨(hball v hWitness).2.1, fun i => ?_⟩⟩
  · rw [← hx₀]
    exact hs.localInverse_apply_image
  · rw [← holomorphicAlgebra.extend_apply2]
    exact congrFun (hball v hWitness).2.2 i

end ArithmeticCore.HeightUnderFieldExtension
