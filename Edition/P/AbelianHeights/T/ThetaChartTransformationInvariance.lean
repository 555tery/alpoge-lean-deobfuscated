/- Reading edition
Establishes transformation laws for normalized Jacobians, theta constants, scaled gradient
determinants, and frame determinants under Siegel chart transformations, proves generator
membership in the theta Jacobian algebra, and derives two conditional transfer theorems.
-/

module
public import P.AbelianHeights.T.ThetaJacobianAlgebraProperties

@[expose] public section

noncomputable section

namespace ArithmeticCore.AbelianHeights2

open Matrix Complex

variable {g : ℕ}

open ArithmeticCore.HeightUnderFieldExtension

private theorem smul_apply_eq_mul (c : ℂ) (F : SiegelChartAlgebra g) (x : siegelChartOpen g) : (c • F).1 x = c * F.1 x := rfl

private theorem normalized_jacobian_apply (F : ExtendedSymmetricIndex g → SiegelChartAlgebra g) (x : siegelChartOpen g) :
    (normalizedJacobian F).1 x = ((2 * Real.pi * I) ^ Fintype.card (SymmetricIndex g))⁻¹ *
      (x.1 none ^ (2 * g + 3) * (holomorphicAlgebra.jacobianDet6 F).1 x) := rfl

private theorem ThetaChartTransformation.pullback_apply2 {M : ℕ} (Γ : ThetaChartTransformation g M) (F : SiegelChartAlgebra g) (x : siegelChartOpen g) :
    (Γ.comap7 F).1 x = F.1 ⟨Γ.map x.1, Γ.mapsTo x.2⟩ := rfl

private theorem value_eq_apply (x : siegelChartOpen g) (F : SiegelChartAlgebra g) : holomorphicAlgebra.value2 x F = F.1 x := rfl

private theorem value_aeval {σ : Type} (v : σ → SiegelChartAlgebra g) (P : MvPolynomial σ ℚ) (x : siegelChartOpen g) :
    holomorphicAlgebra.value2 x (MvPolynomial.aeval v P) = MvPolynomial.aeval (fun i => (v i).1 x) P := by
  rw [MvPolynomial.aeval_def, MvPolynomial.aeval_def]
  have h := MvPolynomial.eval₂_comp_left (holomorphicAlgebra.value2 x).toRingHom (algebraMap ℚ (SiegelChartAlgebra g)) v P
  rw [RingHom.ext_rat ((holomorphicAlgebra.value2 x).toRingHom.comp (algebraMap ℚ (SiegelChartAlgebra g))) (algebraMap ℚ ℂ)] at h
  exact h

private theorem aeval_mul_of_is_homogeneous6 {σ A : Type} [CommRing A] [Algebra ℚ A]
    {P : MvPolynomial σ ℚ} {d : ℕ}
    (hP : P.IsHomogeneous d) (a : A) (v : σ → A) :
    MvPolynomial.aeval (fun i => a * v i) P = a ^ d * MvPolynomial.aeval v P := by
  rw [MvPolynomial.aeval_def, MvPolynomial.aeval_def, MvPolynomial.eval₂_eq, MvPolynomial.eval₂_eq,
    Finset.mul_sum]
  refine Finset.sum_congr rfl fun s hs => ?_
  rw [hP.degree_eq_sum_deg_support hs, ← Finset.prod_pow_eq_pow_sum]
  simp_rw [mul_pow, Finset.prod_mul_distrib]
  ring

private theorem norm_discriminant_twist_root (M : ℕ) : ‖thetaRootOfUnity M‖ = 1 := by
  have h : 2 * Real.pi * I / (8 * (M : ℂ) ^ 2) = ((2 * Real.pi / (8 * (M : ℝ) ^ 2) : ℝ) : ℂ) * I := by
    push_cast
    ring
  rw [thetaRootOfUnity, h, norm_exp_ofReal_mul_I]

private theorem normalized_jacobian_smul (c : ExtendedSymmetricIndex g → ℂ) (F : ExtendedSymmetricIndex g → SiegelChartAlgebra g) :
    normalizedJacobian (fun s => c s • F s) = (∏ s, c s) • normalizedJacobian F := by
  have h : holomorphicAlgebra.jacobianDet6 (fun s => c s • F s) =
      algebraMap ℂ (SiegelChartAlgebra g) (∏ s, c s) * holomorphicAlgebra.jacobianDet6 F := by
    unfold holomorphicAlgebra.jacobianDet6
    rw [map_prod, ← Matrix.det_mul_column]
    congr 1
    refine Matrix.ext fun s t => ?_
    simp only [Matrix.of_apply]
    rw [Derivation.map_smul, Algebra.smul_def]
  unfold normalizedJacobian
  rw [h]
  simp only [Algebra.smul_def]
  ring

theorem ThetaChartTransformation.normalized_jacobian_pullback {M : ℕ} (Γ : ThetaChartTransformation g M) (F : ExtendedSymmetricIndex g → SiegelChartAlgebra g) :
    normalizedJacobian (fun s => Γ.comap7 (F s)) =
      thetaRootOfUnity M ^ Γ.slope2 • Γ.comap7 (normalizedJacobian F) := by
  apply Subtype.ext
  funext x
  have hj : (holomorphicAlgebra.jacobianDet6 fun s => Γ.comap7 (F s)).1 x =
      (holomorphicAlgebra.jacobianDet6 F).1 ⟨Γ.map x.1, Γ.mapsTo x.2⟩ *
        LinearMap.det (fderiv ℂ Γ.map x.1 : (ExtendedSymmetricIndex g → ℂ) →ₗ[ℂ] ExtendedSymmetricIndex g → ℂ) :=
    holomorphicAlgebra.jacobian_det_pullback Γ.map Γ.contDiffOn Γ.mapsTo F x
  change (normalizedJacobian fun s => Γ.comap7 (F s)).1 x =
    thetaRootOfUnity M ^ Γ.slope2 * (normalizedJacobian F).1 ⟨Γ.map x.1, Γ.mapsTo x.2⟩
  rw [normalized_jacobian_apply, normalized_jacobian_apply, hj, Γ.fderiv_eq2 x]
  change _ = _ * (_ * (Γ.map x.1 none ^ (2 * g + 3) * _))
  rw [Γ.map_none x]
  ring

theorem ThetaChartTransformation.theta_constants_transform {M : ℕ} (Γ : ThetaChartTransformation g M) (a : ThetaCharacteristic g M) :
    thetaGenerator M a = thetaRootOfUnity M ^ Γ.exponent a • Γ.comap7 (thetaGenerator M (Γ.perm a)) := by
  apply Subtype.ext
  funext x
  have hx : sourceSiegel (symmetricMatrixOfCoordinates x.1) := x.2
  change (thetaGenerator M a).1 x = thetaRootOfUnity M ^ Γ.exponent a * (thetaGenerator M (Γ.perm a)).1 ⟨Γ.map x.1, Γ.mapsTo x.2⟩
  rw [scaledThetaConstant_apply, scaledThetaConstant_apply]
  change _ = _ * (Γ.map x.1 none * thetaConstant M (symmetricMatrixOfCoordinates (Γ.map x.1)) _)
  rw [Γ.map_none x, Γ.map_eq2 x, Γ.hPerm3 _ hx a]
  ring

theorem ThetaChartTransformation.scaled_gradient_det_transform {M : ℕ} (Γ : ThetaChartTransformation g M) (E : Fin g → ThetaCharacteristic g M) :
    scaledGradientDet M E =
      thetaRootOfUnity M ^ (Γ.offset3 + ∑ i, Γ.exponent (E i)) • Γ.comap7 (scaledGradientDet M (Γ.perm ∘ E)) := by
  apply Subtype.ext
  funext x
  have hx : sourceSiegel (symmetricMatrixOfCoordinates x.1) := x.2
  change (scaledGradientDet M E).1 x = thetaRootOfUnity M ^ (Γ.offset3 + ∑ i, Γ.exponent (E i)) *
    (scaledGradientDet M (Γ.perm ∘ E)).1 ⟨Γ.map x.1, Γ.mapsTo x.2⟩
  rw [scaledGradientDet_apply, scaledGradientDet_apply]
  change _ = _ * (Γ.map x.1 none ^ (g + 2) * gradientThetaDet M (symmetricMatrixOfCoordinates (Γ.map x.1)) _)
  rw [Γ.map_none x, Γ.map_eq2 x, Γ.gradientDet_eq_det_mul _ hx E]
  ring

theorem ThetaChartTransformation.theta_frame_transformation {M : ℕ} (Γ : ThetaChartTransformation g M) {τ : Matrix (Fin g) (Fin g) ℂ}
    (hτ : sourceSiegel τ) (f : Frame g M) :
    thetaFrameDeterminant M τ f = thetaRootOfUnity M ^ (Γ.slope2 + ∑ s, Γ.exponent (f s)) *
      Γ.factor τ ^ thetaFrameExponent g * thetaFrameDeterminant M (Γ.act τ) (Γ.perm ∘ f) := by
  obtain ⟨x, hXSpec6, hx1⟩ := exists_siegelChart_point hτ 1
  have key : frameJacobianForm M f = thetaRootOfUnity M ^ (Γ.slope2 + ∑ s, Γ.exponent (f s)) •
      Γ.comap7 (frameJacobianForm M (Γ.perm ∘ f)) := by
    have hθ : (fun s => thetaGenerator M (f s)) =
        fun s => thetaRootOfUnity M ^ Γ.exponent (f s) • Γ.comap7 (thetaGenerator M (Γ.perm (f s))) :=
      funext fun s => Γ.theta_constants_transform (f s)
    rw [frameJacobianForm, hθ, normalized_jacobian_smul, Γ.normalized_jacobian_pullback, smul_smul,
      Finset.prod_pow_eq_pow_sum, ← pow_add, add_comm]
    rfl
  have h := congrArg (fun F : SiegelChartAlgebra g => F.1 x) key
  change (frameJacobianForm M f).1 x = thetaRootOfUnity M ^ (Γ.slope2 + ∑ s, Γ.exponent (f s)) *
    (frameJacobianForm M (Γ.perm ∘ f)).1 ⟨Γ.map x.1, Γ.mapsTo x.2⟩ at h
  rw [frameJacobianForm_apply, frameJacobianForm_apply] at h
  change _ = _ * (Γ.map x.1 none ^ thetaFrameExponent g * thetaFrameDeterminant M (symmetricMatrixOfCoordinates (Γ.map x.1)) _) at h
  rw [Γ.map_none x, Γ.map_eq2 x, hXSpec6, hx1, one_pow, one_mul, one_mul] at h
  rw [h]
  ring

theorem frame_det_reduction_of_uniform (h : UniformThetaChartReduction) : thetaReductionScaling := by
  intro g
  obtain ⟨c, hc, hcSpec⟩ := h g
  refine ⟨c, hc, fun M hM h4 τ hτ => ?_⟩
  obtain ⟨Γ, hΓ⟩ := hcSpec M hM h4 τ hτ
  refine ⟨Γ.act τ, ‖Γ.factor τ‖, Γ.perm, Γ.perm3, hΓ, norm_pos_iff.2 (Γ.hNeZero40 τ hτ),
    Γ.preservesMembership, fun a => ?_, fun f => ?_⟩
  · rw [Γ.hPerm3 τ hτ a, norm_mul, norm_mul, norm_pow, norm_discriminant_twist_root, one_pow, one_mul]
  · rw [Γ.theta_frame_transformation hτ f, norm_mul, norm_mul, norm_pow, norm_pow, norm_discriminant_twist_root, one_pow, one_mul]

theorem theta_constant_mem_jacobian_algebra (M : ℕ) (c : ThetaCharacteristic g M) : thetaGenerator M c ∈ thetaJacobianAlgebra g M := by
  rw [thetaJacobianAlgebra, Algebra.mem_sInf]
  exact fun S hS => hS.2.1 c

theorem scaled_gradient_mem_jacobian_algebra (M : ℕ) (E : Fin g → ThetaCharacteristic g M) :
    scaledGradientDet M E ∈ thetaJacobianAlgebra g M := by
  rw [thetaJacobianAlgebra, Algebra.mem_sInf]
  exact fun S hS => hS.2.2.1 E

theorem twist_root_mem_jacobian_algebra (M : ℕ) : algebraMap ℂ (SiegelChartAlgebra g) (thetaRootOfUnity M) ∈ thetaJacobianAlgebra g M := by
  rw [thetaJacobianAlgebra, Algebra.mem_sInf]
  exact fun S hS => hS.1

theorem normalized_jacobian_mem_algebra {M : ℕ} {F : SiegelChartAlgebra g} (hF : F ∈ thetaJacobianAlgebra g M) (f : Frame g M)
    (i : ExtendedSymmetricIndex g) : normalizedJacobian (Function.update (fun s => thetaGenerator M (f s)) i F) ∈ thetaJacobianAlgebra g M := by
  rw [thetaJacobianAlgebra, Algebra.mem_sInf] at hF ⊢
  exact fun S hS => hS.2.2.2 F (hF S hS) f i

theorem frame_jacobian_form_mem_algebra (M : ℕ) (f : Frame g M) : frameJacobianForm M f ∈ thetaJacobianAlgebra g M := by
  have h := normalized_jacobian_mem_algebra (theta_constant_mem_jacobian_algebra M (f none)) f none
  rwa [Function.update_eq_self] at h

private theorem aeval_theta_constants_mem_algebra (M : ℕ) (P : MvPolynomial (ThetaCharacteristic g M) ℚ) :
    MvPolynomial.aeval (thetaGenerator (g := g) M) P ∈ thetaJacobianAlgebra g M := by
  have h : MvPolynomial.aeval (thetaGenerator (g := g) M) P ∈ Algebra.adjoin ℚ (Set.range (thetaGenerator (g := g) M)) := by
    rw [Algebra.adjoin_range_eq_range_aeval]
    exact ⟨P, rfl⟩
  refine Algebra.adjoin_le ?_ h
  rintro _ ⟨c, rfl⟩
  exact theta_constant_mem_jacobian_algebra M c

private theorem aeval_theta_constants_apply_homog (M : ℕ) {P : MvPolynomial (ThetaCharacteristic g M) ℚ} {d : ℕ}
    (hP : P.IsHomogeneous d) (x : siegelChartOpen g) :
    (MvPolynomial.aeval (thetaGenerator M) P).1 x =
      x.1 none ^ d * MvPolynomial.aeval (thetaConstant M (symmetricMatrixOfCoordinates x.1)) P := by
  rw [← value_eq_apply, value_aeval]
  simp only [scaledThetaConstant_apply]
  exact aeval_mul_of_is_homogeneous6 hP (x.1 none) (thetaConstant M (symmetricMatrixOfCoordinates x.1))

private theorem frame_jacobian_form_apply (M : ℕ) (x : siegelChartOpen g) :
    (fun f => (frameJacobianForm M f).1 x) = (x.1 none ^ thetaFrameExponent g) • thetaFrameDeterminant M (symmetricMatrixOfCoordinates x.1) := by
  funext f
  rw [frameJacobianForm_apply, Pi.smul_apply, smul_eq_mul]

theorem frame_algebra_level_bound_of_hyp (h : eventualThetaJacobianProperties) : frameIntegralDependenceEventually := by
  intro g
  obtain ⟨M₀, hMZeroSpec⟩ := h g
  refine ⟨M₀, fun M hM hMLarge h4 => ?_⟩
  have hB := (hMZeroSpec M hM hMLarge h4).2.2.2.1
  intro T P hP hbound
  obtain ⟨C, hC⟩ := hbound
  have hk : 0 < thetaFrameExponent g := by
    unfold thetaFrameExponent
    positivity
  have hFrameMem : ∀ f : Frame g M,
      frameJacobianForm M f ∈ thetaJacobianAlgebra g M ∧ isHomogeneousInScale (thetaFrameExponent g) (frameJacobianForm M f) :=
    fun f => ⟨frame_jacobian_form_mem_algebra M f, fun τ => thetaFrameDeterminant M τ f, frameJacobianForm_apply M f⟩
  have hEvalWeight : isHomogeneousInScale (thetaFrameExponent g * T) (MvPolynomial.aeval (thetaGenerator M) P) :=
    ⟨fun τ => MvPolynomial.aeval (thetaConstant M τ) P, aeval_theta_constants_apply_homog M hP⟩
  have hEvalNormLe : ∀ x : siegelChartOpen g, ‖(MvPolynomial.aeval (thetaGenerator M) P).1 x‖ ≤
      C * ‖fun f => (frameJacobianForm M f).1 x‖ ^ T := by
    intro x
    have hx : sourceSiegel (symmetricMatrixOfCoordinates x.1) := x.2
    have h0 : 0 ≤ ‖x.1 none‖ ^ (thetaFrameExponent g * T) := by positivity
    calc ‖(MvPolynomial.aeval (thetaGenerator M) P).1 x‖
        = ‖x.1 none‖ ^ (thetaFrameExponent g * T) * ‖MvPolynomial.aeval (thetaConstant M (symmetricMatrixOfCoordinates x.1)) P‖ := by
          rw [aeval_theta_constants_apply_homog M hP x, norm_mul, norm_pow]
      _ ≤ ‖x.1 none‖ ^ (thetaFrameExponent g * T) * (C * ‖thetaFrameDeterminant M (symmetricMatrixOfCoordinates x.1)‖ ^ T) :=
          mul_le_mul_of_nonneg_left (hC _ hx) h0
      _ = C * ‖fun f => (frameJacobianForm M f).1 x‖ ^ T := by
          rw [frame_jacobian_form_apply, norm_smul, norm_pow, mul_pow, ← pow_mul]
          ring
  obtain ⟨m, Q, hQ, heq⟩ := hB (Frame g M) (thetaFrameExponent g) T (frameJacobianForm M) (MvPolynomial.aeval (thetaGenerator M) P)
    hFrameMem hk (aeval_theta_constants_mem_algebra M P) hEvalWeight ⟨C, hEvalNormLe⟩
  refine ⟨m, Q, hQ, fun τ hτ => ?_⟩
  obtain ⟨x, hXSpec6, hx1⟩ := exists_siegelChart_point hτ 1
  have hθ : ∀ c, (thetaGenerator M c).1 x = thetaConstant M τ c := fun c => by
    rw [scaledThetaConstant_apply, hx1, hXSpec6, one_mul]
  have hFrameFst : ∀ f, (frameJacobianForm M f).1 x = thetaFrameDeterminant M τ f := fun f => by
    rw [frameJacobianForm_apply, hx1, hXSpec6, one_pow, one_mul]
  have h0 := congrArg (holomorphicAlgebra.value2 x) heq
  simp only [map_add, map_sum, map_mul, map_pow, map_zero, value_aeval, hθ, hFrameFst] at h0
  exact h0

end ArithmeticCore.AbelianHeights2
