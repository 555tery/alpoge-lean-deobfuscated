/- Reading edition
Differentiates the symplectic action along symmetric directions and uses the theta
constant transformation law with unit phases to derive the frame determinant
transformation.
-/

module
public import P.AbelianHeights.T.ThetaTransformationLawStatements
public import P.AbelianHeights.S.SymmetricCongruenceDeterminant

public section

noncomputable section

namespace ArithmeticCore.AbelianHeights2

open Matrix Complex Filter Topology

variable {g : ℕ}

theorem eventually_pos_def_of_continuous_at {T : Type*} [TopologicalSpace T] {t₀ : T}
    {F : T → Matrix (Fin g) (Fin g) ℝ} (hF : ContinuousAt F t₀) (hsymm : ∀ t, (F t).IsHermitian)
    (h0 : (F t₀).PosDef) : ∀ᶠ t in 𝓝 t₀, (F t).PosDef := by
  obtain ⟨-, hQuadraticFormPos⟩ := posDef_iff_dotProduct_mulVec.mp h0
  have hK : IsCompact (Metric.sphere (0 : Fin g → ℝ) 1) := isCompact_sphere 0 1
  have hcont : Continuous fun p : Matrix (Fin g) (Fin g) ℝ × (Fin g → ℝ) => p.2 ⬝ᵥ p.1 *ᵥ p.2 :=
    continuous_snd.dotProduct (continuous_fst.matrix_mulVec continuous_snd)
  have hloc : ∀ᶠ Z in 𝓝 (F t₀), ∀ u ∈ Metric.sphere (0 : Fin g → ℝ) 1, 0 < u ⬝ᵥ Z *ᵥ u := by
    refine hK.eventually_forall_of_forall_eventually fun u hu => ?_
    have hu0 : u ≠ 0 := by
      rintro rfl
      simp at hu
    have hpos : 0 < u ⬝ᵥ F t₀ *ᵥ u := by simpa using hQuadraticFormPos hu0
    exact (hcont.tendsto (F t₀, u)).eventually (lt_mem_nhds hpos)
  filter_upwards [hF.eventually hloc] with t ht
  refine posDef_iff_dotProduct_mulVec.mpr ⟨hsymm t, fun x hx => ?_⟩
  have hn : 0 < ‖x‖ := norm_pos_iff.mpr hx
  have hu : ‖x‖⁻¹ • x ∈ Metric.sphere (0 : Fin g → ℝ) 1 := by
    simp [norm_smul, hn.ne']
  have h1 := ht _ hu
  have heq : (‖x‖⁻¹ • x) ⬝ᵥ F t *ᵥ (‖x‖⁻¹ • x) = ‖x‖⁻¹ ^ 2 * (x ⬝ᵥ F t *ᵥ x) := by
    simp only [Matrix.mulVec_smul, smul_dotProduct, dotProduct_smul, smul_eq_mul]
    ring
  rw [heq] at h1
  have h2 : 0 < x ⬝ᵥ F t *ᵥ x := pos_of_mul_pos_right h1 (by positivity)
  simpa using h2

theorem imag_add_transpose_is_hermitian (x : Matrix (Fin g) (Fin g) ℂ) :
    ((x + xᵀ).map Complex.im).IsHermitian :=
  Matrix.IsHermitian.ext fun i j => by simp [add_comm]

theorem source_siegel_mem_positive_imag {τ : Matrix (Fin g) (Fin g) ℂ} (h : sourceSiegel τ) :
    τ ∈ positiveImaginarySymmetricPart g := by
  have hs : τᵀ = τ := h.1
  show ((τ + τᵀ).map Complex.im).PosDef
  rw [hs, Matrix.map_add _ Complex.add_im]
  exact h.2.add h.2

theorem is_open_positive_imag_symmetric_part : IsOpen {x : Fin g → Fin g → ℂ | Matrix.of x ∈ positiveImaginarySymmetricPart g} := by
  refine isOpen_iff_mem_nhds.mpr fun x hx => ?_
  have hc : Continuous fun y : Fin g → Fin g → ℂ =>
      ((Matrix.of y + (Matrix.of y)ᵀ).map Complex.im) := by
    refine continuous_pi fun i => continuous_pi fun j => ?_
    simp only [Matrix.map_apply, Matrix.add_apply, Matrix.transpose_apply, Matrix.of_apply]
    fun_prop
  exact eventually_pos_def_of_continuous_at hc.continuousAt (fun y => imag_add_transpose_is_hermitian _) hx

theorem eventually_source_siegel_add_smul {τ X : Matrix (Fin g) (Fin g) ℂ} (hτ : sourceSiegel τ) (hX : X.IsSymm) :
    ∀ᶠ t : ℂ in 𝓝 0, sourceSiegel (τ + t • X) := by
  have hc : Continuous fun t : ℂ => (τ + t • X).map Complex.im := by
    refine continuous_pi fun i => continuous_pi fun j => ?_
    simp only [Matrix.map_apply, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
    fun_prop
  have hsymm : ∀ t : ℂ, ((τ + t • X).map Complex.im).IsHermitian := fun t =>
    Matrix.IsHermitian.ext fun i j => by
      simp [hτ.1.apply i j, hX.apply i j]
  have h0 : ((τ + (0 : ℂ) • X).map Complex.im).PosDef := by simpa using hτ.2
  filter_upwards [eventually_pos_def_of_continuous_at hc.continuousAt hsymm h0] with t ht
  exact ⟨hτ.1.add (hX.smul t), ht⟩


private theorem symplectic_complex_block_identities {γ : Matrix (Fin g ⊕ Fin g) (Fin g ⊕ Fin g) ℤ}
    (hγ : γ ∈ symplecticGroup (Fin g) ℤ) :
    (γ.toBlocks₂₁.map (Int.cast : ℤ → ℂ))ᵀ * γ.toBlocks₁₁.map (Int.cast : ℤ → ℂ) =
        (γ.toBlocks₁₁.map (Int.cast : ℤ → ℂ))ᵀ * γ.toBlocks₂₁.map (Int.cast : ℤ → ℂ) ∧
      (γ.toBlocks₁₁.map (Int.cast : ℤ → ℂ))ᵀ * γ.toBlocks₂₂.map (Int.cast : ℤ → ℂ) -
          (γ.toBlocks₂₁.map (Int.cast : ℤ → ℂ))ᵀ * γ.toBlocks₁₂.map (Int.cast : ℤ → ℂ) = 1 ∧
      (γ.toBlocks₂₂.map (Int.cast : ℤ → ℂ))ᵀ * γ.toBlocks₁₁.map (Int.cast : ℤ → ℂ) -
          (γ.toBlocks₁₂.map (Int.cast : ℤ → ℂ))ᵀ * γ.toBlocks₂₁.map (Int.cast : ℤ → ℂ) = 1 ∧
      (γ.toBlocks₂₂.map (Int.cast : ℤ → ℂ))ᵀ * γ.toBlocks₁₂.map (Int.cast : ℤ → ℂ) =
        (γ.toBlocks₁₂.map (Int.cast : ℤ → ℂ))ᵀ * γ.toBlocks₂₂.map (Int.cast : ℤ → ℂ) := by
  have h := (SymplecticGroup.mem_iff').1 hγ
  rw [← fromBlocks_toBlocks γ, fromBlocks_transpose, J, fromBlocks_multiply,
    fromBlocks_multiply] at h
  simp only [Matrix.mul_zero, Matrix.mul_one, Matrix.mul_neg, zero_add, add_zero,
    Matrix.neg_mul] at h
  obtain ⟨h1, h2, h3, h4⟩ := fromBlocks_inj.1 h
  have hFirstMatrixCast := congrArg (Int.castRingHom ℂ).mapMatrix h1
  have hSecondMatrixCast := congrArg (Int.castRingHom ℂ).mapMatrix h2
  have hThirdMatrixCast := congrArg (Int.castRingHom ℂ).mapMatrix h3
  have hFourthMatrixCast := congrArg (Int.castRingHom ℂ).mapMatrix h4
  simp only [map_add, map_neg, map_mul, map_zero, map_one, RingHom.mapMatrix_apply,
    Int.coe_castRingHom] at hFirstMatrixCast hSecondMatrixCast hThirdMatrixCast hFourthMatrixCast
  refine ⟨add_neg_eq_zero.1 hFirstMatrixCast, ?_, ?_, add_neg_eq_zero.1 hFourthMatrixCast⟩
  · rw [← neg_inj, neg_sub, sub_eq_add_neg]
    exact hSecondMatrixCast
  · rw [sub_eq_add_neg]
    exact hThirdMatrixCast

theorem symplectic_action_sub {γ : Matrix (Fin g ⊕ Fin g) (Fin g ⊕ Fin g) ℤ}
    (hγ : γ ∈ symplecticGroup (Fin g) ℤ) {τ τ' : Matrix (Fin g) (Fin g) ℂ} (hτ' : τ'.IsSymm)
    (hQ : IsUnit (symplecticDenominator γ τ).det) (hQ' : IsUnit (symplecticDenominator γ τ').det)
    (hs : (symplecticAction2 γ τ').IsSymm) :
    symplecticAction2 γ τ' - symplecticAction2 γ τ =
      ((symplecticDenominator γ τ')⁻¹)ᵀ * (τ' - τ) * (symplecticDenominator γ τ)⁻¹ := by
  obtain ⟨h1, h2, h3, h4⟩ := symplectic_complex_block_identities hγ
  set A := γ.toBlocks₁₁.map (Int.cast : ℤ → ℂ)
  set B := γ.toBlocks₁₂.map (Int.cast : ℤ → ℂ)
  set C := γ.toBlocks₂₁.map (Int.cast : ℤ → ℂ)
  set D := γ.toBlocks₂₂.map (Int.cast : ℤ → ℂ)
  have hDenomTau : symplecticDenominator γ τ = C * τ + D := rfl
  have hDenomTauPrime : symplecticDenominator γ τ' = C * τ' + D := rfl
  have hNumerTau : symplecticNumerator γ τ = A * τ + B := rfl
  have hNumerTauPrime : symplecticNumerator γ τ' = A * τ' + B := rfl
  unfold symplecticAction2 at hs ⊢
  set Q := symplecticDenominator γ τ
  set Q' := symplecticDenominator γ τ'
  set N := symplecticNumerator γ τ
  set N' := symplecticNumerator γ τ'
  have hs' : N' * Q'⁻¹ = (Q'⁻¹)ᵀ * N'ᵀ := by
    have := hs
    unfold Matrix.IsSymm at this
    rw [transpose_mul] at this
    exact this.symm
  have hTransposeMulInvTranspose : Q'ᵀ * (Q'⁻¹)ᵀ = 1 := by
    rw [← transpose_mul, nonsing_inv_mul _ hQ', transpose_one]
  have e1 : Q'ᵀ * ((Q'⁻¹)ᵀ * N'ᵀ) * Q = N'ᵀ * Q := by
    rw [← Matrix.mul_assoc Q'ᵀ, hTransposeMulInvTranspose, Matrix.one_mul]
  have e2 : Q'ᵀ * (N * Q⁻¹) * Q = Q'ᵀ * N := by
    rw [Matrix.mul_assoc, Matrix.mul_assoc, nonsing_inv_mul _ hQ, Matrix.mul_one]
  have key : Q'ᵀ * (N' * Q'⁻¹ - N * Q⁻¹) * Q = τ' - τ := by
    rw [hs', Matrix.mul_sub, Matrix.sub_mul, e1, e2, hDenomTau, hDenomTauPrime, hNumerTauPrime, hNumerTau, transpose_add,
      transpose_add, transpose_mul, transpose_mul, hτ'.eq]
    have expand : (τ' * Aᵀ + Bᵀ) * (C * τ + D) - (τ' * Cᵀ + Dᵀ) * (A * τ + B) =
        τ' * (Aᵀ * C - Cᵀ * A) * τ + τ' * (Aᵀ * D - Cᵀ * B) + (Bᵀ * C - Dᵀ * A) * τ +
          (Bᵀ * D - Dᵀ * B) := by
      noncomm_ring
    have hTransposeDiffNegOne : Bᵀ * C - Dᵀ * A = -1 := by rw [← h3]; abel
    rw [expand, h1, sub_self, h2, hTransposeDiffNegOne, h4, sub_self]
    simp [sub_eq_add_neg]
  have hDetTransposeUnit : IsUnit Q'ᵀ.det := by rwa [det_transpose]
  have back : N' * Q'⁻¹ - N * Q⁻¹ =
      (Q'ᵀ)⁻¹ * (Q'ᵀ * (N' * Q'⁻¹ - N * Q⁻¹) * Q) * Q⁻¹ := by
    rw [Matrix.mul_assoc Q'ᵀ _ Q, nonsing_inv_mul_cancel_left _ _ hDetTransposeUnit,
      mul_nonsing_inv_cancel_right _ _ hQ]
  rw [back, key, transpose_nonsing_inv]

theorem has_deriv_at_symplectic_action {γ : Matrix (Fin g ⊕ Fin g) (Fin g ⊕ Fin g) ℤ}
    (hγ : γ ∈ symplecticGroup (Fin g) ℤ) {τ X : Matrix (Fin g) (Fin g) ℂ} (hX : X.IsSymm)
    (hτ : τ.IsSymm) (hQ : IsUnit (symplecticDenominator γ τ).det)
    (homogeneousEvaluation : ∀ᶠ t : ℂ in 𝓝 0, IsUnit (symplecticDenominator γ (τ + t • X)).det ∧
      (symplecticAction2 γ (τ + t • X)).IsSymm) :
    HasDerivAt (fun t : ℂ => Matrix.of.symm (symplecticAction2 γ (τ + t • X)))
      (Matrix.of.symm (((symplecticDenominator γ τ)⁻¹)ᵀ * X * (symplecticDenominator γ τ)⁻¹))
      0 := by
  set Q := symplecticDenominator γ τ
  have hEventuallySlopeEq : ∀ᶠ t : ℂ in 𝓝[≠] 0,
      slope (fun t : ℂ => Matrix.of.symm (symplecticAction2 γ (τ + t • X))) 0 t =
        Matrix.of.symm (((symplecticDenominator γ (τ + t • X))⁻¹)ᵀ * X * Q⁻¹) := by
    filter_upwards [eventually_nhdsWithin_of_eventually_nhds homogeneousEvaluation, self_mem_nhdsWithin]
      with t ht hPos12
    have hsub := symplectic_action_sub hγ (τ := τ) (τ' := τ + t • X) (hτ.add (hX.smul t)) hQ
      ht.1 ht.2
    rw [slope_def_module, sub_zero, zero_smul, add_zero]
    change t⁻¹ • (symplecticAction2 γ (τ + t • X) - symplecticAction2 γ τ) =
      ((symplecticDenominator γ (τ + t • X))⁻¹)ᵀ * X * Q⁻¹
    rw [hsub, add_sub_cancel_left, Matrix.mul_smul, Matrix.smul_mul,
      inv_smul_smul₀ (Set.mem_compl_singleton_iff.1 hPos12)]
  rw [hasDerivAt_iff_tendsto_slope]
  refine Tendsto.congr'
    (f₁ := fun t : ℂ => Matrix.of.symm (((symplecticDenominator γ (τ + t • X))⁻¹)ᵀ * X * Q⁻¹))
    (hEventuallySlopeEq.mono fun t ht => ht.symm) ?_
  have hden : Continuous fun t : ℂ => symplecticDenominator γ (τ + t • X) := by
    unfold symplecticDenominator
    exact (continuous_const.matrix_mul (continuous_const.add
      (continuous_id.smul continuous_const))).add continuous_const
  have hinv : ContinuousAt Inv.inv (symplecticDenominator γ (τ + (0 : ℂ) • X)) := by
    rw [zero_smul, add_zero]
    refine continuousAt_matrix_inv _ ?_
    rw [Ring.inverse_eq_inv']
    exact continuousAt_inv₀ hQ.ne_zero
  have hc : ContinuousAt
      (fun t : ℂ => ((symplecticDenominator γ (τ + t • X))⁻¹)ᵀ * X * Q⁻¹) 0 :=
    ((continuous_id.matrix_transpose.matrix_mul continuous_const).matrix_mul
      continuous_const).continuousAt.comp
      (ContinuousAt.comp (g := Inv.inv)
        (f := fun t : ℂ => symplecticDenominator γ (τ + t • X)) hinv hden.continuousAt)
  have := hc.tendsto.mono_left (nhdsWithin_le_nhds (s := ({0}ᶜ : Set ℂ)))
  simp only [zero_smul, add_zero] at this
  exact this


private def thetaConstantOnEntries (M : ℕ) (c : ThetaCharacteristic g M) (x : Fin g → Fin g → ℂ) : ℂ :=
  thetaConstant M (Matrix.of x) c

private theorem differentiable_at_theta_constant (hThetaDiff3 : weightedThetaDifferentiability)
    (hThetaSeries2 : thetaWeightedSeriesIdentities) {M : ℕ} (c : ThetaCharacteristic g M) {τ : Matrix (Fin g) (Fin g) ℂ}
    (hτ : sourceSiegel τ) : DifferentiableAt ℂ (thetaConstantOnEntries M c) (Matrix.of.symm τ) := by
  have hFunctionEq : thetaConstantOnEntries M c = fun x => weightedThetaSeries M 1 (Matrix.of x) c :=
    funext fun x => (hThetaSeries2 g M _ c).1
  rw [hFunctionEq]
  exact ((hThetaDiff3 g M 1 c).2.2.1).differentiableAt
    (is_open_positive_imag_symmetric_part.mem_nhds (by simpa using source_siegel_mem_positive_imag hτ))

private theorem has_deriv_at_along_line {F : (Fin g → Fin g → ℂ) → ℂ} {x : Fin g → Fin g → ℂ}
    (hF : DifferentiableAt ℂ F x) (D : Fin g → Fin g → ℂ) :
    HasDerivAt (fun t : ℂ => F (x + t • D)) (fderiv ℂ F x D) 0 := by
  have hl : HasDerivAt (fun t : ℂ => x + t • D) D 0 := by
    simpa using ((hasDerivAt_id (0 : ℂ)).smul_const D).const_add x
  have hF' : HasFDerivAt F (fderiv ℂ F x) (x + (0 : ℂ) • D) := by simpa using hF.hasFDerivAt
  exact hF'.comp_hasDerivAt (0 : ℂ) hl

private theorem normalized_theta_derivative_eq_fderiv_div2 (hThetaDiff3 : weightedThetaDifferentiability) (hThetaSeries2 : thetaWeightedSeriesIdentities)
    {M : ℕ} (c : ThetaCharacteristic g M) {τ : Matrix (Fin g) (Fin g) ℂ} (hτ : sourceSiegel τ)
    (p : SymmetricIndex g) :
    normalizedThetaDerivative M τ c p = fderiv ℂ (thetaConstantOnEntries M c) (Matrix.of.symm τ)
        (Matrix.of.symm (symmetricDirection p)) / (2 * Real.pi * I) := by
  unfold normalizedThetaDerivative
  congr 1
  exact (has_deriv_at_along_line (differentiable_at_theta_constant hThetaDiff3 hThetaSeries2 c hτ) _).deriv


private theorem theta_transform_cross_derivative (hThetaDiff3 : weightedThetaDifferentiability) (hThetaSeries2 : thetaWeightedSeriesIdentities)
    (hReduction40 : symplecticActionWellDefined2) {M : ℕ}
    {γ : Matrix (Fin g ⊕ Fin g) (Fin g ⊕ Fin g) ℤ} (hγ : γ ∈ symplecticGroup (Fin g) ℤ)
    {σ : ThetaCharacteristic g M ≃ ThetaCharacteristic g M} {ζ : ThetaCharacteristic g M → ℂ}
    (hTransform15 : ∀ τ : Matrix (Fin g) (Fin g) ℂ, sourceSiegel τ → ∃ h : ℂ,
      h ^ 2 = (symplecticDenominator γ τ).det ∧
        ∀ c, thetaConstant M (symplecticAction2 γ τ) c = h * ζ c * thetaConstant M τ (σ c))
    {τ X : Matrix (Fin g) (Fin g) ℂ} (hτ : sourceSiegel τ) (hX : X.IsSymm)
    (c c₀ : ThetaCharacteristic g M) :
    fderiv ℂ (thetaConstantOnEntries M c) (Matrix.of.symm (symplecticAction2 γ τ))
          (Matrix.of.symm (((symplecticDenominator γ τ)⁻¹)ᵀ * X * (symplecticDenominator γ τ)⁻¹)) *
        (ζ c₀ * thetaConstant M τ (σ c₀)) +
      thetaConstant M (symplecticAction2 γ τ) c *
        (ζ c₀ * fderiv ℂ (thetaConstantOnEntries M (σ c₀)) (Matrix.of.symm τ) (Matrix.of.symm X)) =
    fderiv ℂ (thetaConstantOnEntries M c₀) (Matrix.of.symm (symplecticAction2 γ τ))
          (Matrix.of.symm (((symplecticDenominator γ τ)⁻¹)ᵀ * X * (symplecticDenominator γ τ)⁻¹)) *
        (ζ c * thetaConstant M τ (σ c)) +
      thetaConstant M (symplecticAction2 γ τ) c₀ *
        (ζ c * fderiv ℂ (thetaConstantOnEntries M (σ c)) (Matrix.of.symm τ) (Matrix.of.symm X)) := by
  have homogeneousEvaluation := eventually_source_siegel_add_smul hτ hX
  have hActionLineProp := has_deriv_at_symplectic_action hγ hX hτ.1 (hReduction40 g γ hγ τ hτ).1
    (homogeneousEvaluation.mono fun t ht => ⟨(hReduction40 g γ hγ _ ht).1, (hReduction40 g γ hγ _ ht).2.1.1⟩)
  have hA : ∀ c, HasDerivAt
      (fun t : ℂ => thetaConstantOnEntries M c (Matrix.of.symm (symplecticAction2 γ (τ + t • X))))
      (fderiv ℂ (thetaConstantOnEntries M c) (Matrix.of.symm (symplecticAction2 γ τ))
        (Matrix.of.symm (((symplecticDenominator γ τ)⁻¹)ᵀ * X * (symplecticDenominator γ τ)⁻¹)))
      0 := by
    intro c
    have hd := differentiable_at_theta_constant hThetaDiff3 hThetaSeries2 c (hReduction40 g γ hγ τ hτ).2.1
    have hd' : HasFDerivAt (thetaConstantOnEntries M c)
        (fderiv ℂ (thetaConstantOnEntries M c) (Matrix.of.symm (symplecticAction2 γ τ)))
        (Matrix.of.symm (symplecticAction2 γ (τ + (0 : ℂ) • X))) := by
      simpa using hd.hasFDerivAt
    exact hd'.comp_hasDerivAt (0 : ℂ) hActionLineProp
  have hB : ∀ c, HasDerivAt
      (fun t : ℂ => thetaConstantOnEntries M c (Matrix.of.symm τ + t • Matrix.of.symm X))
      (fderiv ℂ (thetaConstantOnEntries M c) (Matrix.of.symm τ) (Matrix.of.symm X)) 0 :=
    fun c => has_deriv_at_along_line (differentiable_at_theta_constant hThetaDiff3 hThetaSeries2 c hτ) _
  have h1 := (hA c).mul ((hB (σ c₀)).const_mul (ζ c₀))
  have h2 := (hA c₀).mul ((hB (σ c)).const_mul (ζ c))
  have heq : (fun t : ℂ => thetaConstantOnEntries M c (Matrix.of.symm (symplecticAction2 γ (τ + t • X))) *
        (ζ c₀ * thetaConstantOnEntries M (σ c₀) (Matrix.of.symm τ + t • Matrix.of.symm X))) =ᶠ[𝓝 0]
      fun t : ℂ => thetaConstantOnEntries M c₀ (Matrix.of.symm (symplecticAction2 γ (τ + t • X))) *
        (ζ c * thetaConstantOnEntries M (σ c) (Matrix.of.symm τ + t • Matrix.of.symm X)) := by
    filter_upwards [homogeneousEvaluation] with t ht
    obtain ⟨h', -, hPerturbedProp⟩ := hTransform15 _ ht
    change thetaConstant M (symplecticAction2 γ (τ + t • X)) c *
        (ζ c₀ * thetaConstant M (τ + t • X) (σ c₀)) =
      thetaConstant M (symplecticAction2 γ (τ + t • X)) c₀ *
        (ζ c * thetaConstant M (τ + t • X) (σ c))
    rw [hPerturbedProp, hPerturbedProp]
    ring
  have := h1.unique (h2.congr_of_eventuallyEq heq)
  simpa [thetaConstantOnEntries] using this

private theorem theta_frame_det_transform (hThetaDiff3 : weightedThetaDifferentiability) (hThetaSeries2 : thetaWeightedSeriesIdentities)
    (hReduction40 : symplecticActionWellDefined2) {M : ℕ}
    {γ : Matrix (Fin g ⊕ Fin g) (Fin g ⊕ Fin g) ℤ} (hγ : γ ∈ symplecticGroup (Fin g) ℤ)
    {σ : ThetaCharacteristic g M ≃ ThetaCharacteristic g M} {ζ : ThetaCharacteristic g M → ℂ}
    (hζ : ∀ c, ‖ζ c‖ = 1)
    (hTransform15 : ∀ τ : Matrix (Fin g) (Fin g) ℂ, sourceSiegel τ → ∃ h : ℂ,
      h ^ 2 = (symplecticDenominator γ τ).det ∧
        ∀ c, thetaConstant M (symplecticAction2 γ τ) c = h * ζ c * thetaConstant M τ (σ c))
    {τ : Matrix (Fin g) (Fin g) ℂ} (hτ : sourceSiegel τ) {c₁ : ThetaCharacteristic g M}
    (hc₁ : thetaConstant M τ c₁ ≠ 0) {h : ℂ} (hSqDet : h ^ 2 = (symplecticDenominator γ τ).det)
    (hθ : ∀ c, thetaConstant M (symplecticAction2 γ τ) c = h * ζ c * thetaConstant M τ (σ c))
    (f : Frame g M) :
    thetaFrameDeterminant M (symplecticAction2 γ τ) f =
      h ^ thetaFrameExponent g * (∏ s, ζ (f s)) * thetaFrameDeterminant M τ (fun s => σ (f s)) := by
  have hQ : IsUnit (symplecticDenominator γ τ).det := (hReduction40 g γ hγ τ hτ).1
  have hActionProp : sourceSiegel (symplecticAction2 γ τ) := (hReduction40 g γ hγ τ hτ).2.1
  have hSigmaSymmApply : σ (σ.symm c₁) = c₁ := σ.apply_symm_apply c₁
  have hZetaNeZero : ∀ c, ζ c ≠ 0 := fun c h0 => by simpa [h0] using hζ c
  have hu0 : ζ (σ.symm c₁) * thetaConstant M τ (σ (σ.symm c₁)) ≠ 0 :=
    mul_ne_zero (hZetaNeZero _) (by rwa [hSigmaSymmApply])
  obtain ⟨Q, hQDef⟩ : ∃ Q, Q = symplecticDenominator γ τ := ⟨_, rfl⟩
  rw [← hQDef] at hQ hSqDet
  let a : SymmetricIndex g → ℂ := fun p =>
    (fderiv ℂ (thetaConstantOnEntries M (σ.symm c₁)) (Matrix.of.symm (symplecticAction2 γ τ))
        (Matrix.of.symm (symmetricDirection p)) -
      h * ζ (σ.symm c₁) * fderiv ℂ (thetaConstantOnEntries M (σ (σ.symm c₁))) (Matrix.of.symm τ)
        (Matrix.of.symm (Qᵀ * symmetricDirection p * Q))) /
      (ζ (σ.symm c₁) * thetaConstant M τ (σ (σ.symm c₁)))
  have hcol : ∀ c p, fderiv ℂ (thetaConstantOnEntries M c) (Matrix.of.symm (symplecticAction2 γ τ))
      (Matrix.of.symm (symmetricDirection p)) =
      ζ c * (h * ∑ q, symmetricCongruenceMatrix Q q p *
          fderiv ℂ (thetaConstantOnEntries M (σ c)) (Matrix.of.symm τ)
            (Matrix.of.symm (symmetricDirection q)) +
        thetaConstant M τ (σ c) * a p) := by
    intro c p
    have hXs : (Qᵀ * symmetricDirection p * Q).IsSymm := by
      simp [Matrix.IsSymm, Matrix.transpose_mul, Matrix.mul_assoc, (symmetricDirection_isSymm2 p).eq]
    have hK : (Q⁻¹)ᵀ * (Qᵀ * symmetricDirection p * Q) * Q⁻¹ = symmetricDirection p := by
      have e1 : (Q⁻¹)ᵀ * Qᵀ = 1 := by
        rw [← Matrix.transpose_mul, Matrix.mul_nonsing_inv _ hQ, Matrix.transpose_one]
      have e2 : Q * Q⁻¹ = 1 := Matrix.mul_nonsing_inv _ hQ
      calc (Q⁻¹)ᵀ * (Qᵀ * symmetricDirection p * Q) * Q⁻¹
          = ((Q⁻¹)ᵀ * Qᵀ) * symmetricDirection p * (Q * Q⁻¹) := by simp only [Matrix.mul_assoc]
        _ = symmetricDirection p := by rw [e1, e2, Matrix.one_mul, Matrix.mul_one]
    have hrel := theta_transform_cross_derivative hThetaDiff3 hThetaSeries2 hReduction40 hγ hTransform15 hτ hXs c (σ.symm c₁)
    rw [← hQDef, hK, hθ, hθ] at hrel
    have hsum : Matrix.of.symm (Qᵀ * symmetricDirection p * Q) =
        ∑ q, symmetricCongruenceMatrix Q q p • Matrix.of.symm (symmetricDirection q) := by
      conv_lhs => rw [← sum_coord_smul_symmetricDirection2 hXs]
      simp only [symmetricCongruenceMatrix_apply]
      rfl
    have hψ : ∀ c', fderiv ℂ (thetaConstantOnEntries M c') (Matrix.of.symm τ)
        (Matrix.of.symm (Qᵀ * symmetricDirection p * Q)) = ∑ q, symmetricCongruenceMatrix Q q p *
          fderiv ℂ (thetaConstantOnEntries M c') (Matrix.of.symm τ)
            (Matrix.of.symm (symmetricDirection q)) := by
      intro c'
      rw [hsum, map_sum]
      simp
    rw [← hψ]
    simp only [a]
    have hz : ζ (σ.symm c₁) ≠ 0 := hZetaNeZero _
    have ht : thetaConstant M τ (σ (σ.symm c₁)) ≠ 0 := by rwa [hSigmaSymmApply]
    field_simp
    linear_combination hrel
  let W : Matrix (Option (SymmetricIndex g)) (Option (SymmetricIndex g)) ℂ :=
    Matrix.of fun s t => t.elim (thetaConstant M τ (σ (f s)))
      fun q => normalizedThetaDerivative M τ (σ (f s)) q
  let T : Matrix (Option (SymmetricIndex g)) (Option (SymmetricIndex g)) ℂ :=
    Matrix.of fun r t => t.elim (r.elim h fun _ => 0)
      fun p => r.elim (a p / (2 * Real.pi * I)) fun q => h * symmetricCongruenceMatrix Q q p
  have hOptionMatrixEq : (Matrix.of fun s t : Option (SymmetricIndex g) =>
      t.elim (thetaConstant M (symplecticAction2 γ τ) (f s))
        fun p => normalizedThetaDerivative M (symplecticAction2 γ τ) (f s) p) =
      Matrix.diagonal (fun s => ζ (f s)) * W * T := by
    rw [Matrix.mul_assoc]
    ext s t
    rw [Matrix.diagonal_mul]
    cases t with
    | none =>
      simp [Matrix.mul_apply, Fintype.sum_option, T, W, hθ]
      ring
    | some p =>
      simp only [Matrix.mul_apply, Fintype.sum_option, T, W, Matrix.of_apply,
        Option.elim_none, Option.elim_some, normalized_theta_derivative_eq_fderiv_div2 hThetaDiff3 hThetaSeries2 _ hActionProp,
        normalized_theta_derivative_eq_fderiv_div2 hThetaDiff3 hThetaSeries2 _ hτ, hcol]
      have hs : ∑ i, fderiv ℂ (thetaConstantOnEntries M (σ (f s))) (Matrix.of.symm τ)
            (Matrix.of.symm (symmetricDirection i)) / (2 * Real.pi * I) * (h * symmetricCongruenceMatrix Q i p) =
          h * (∑ q, symmetricCongruenceMatrix Q q p * fderiv ℂ (thetaConstantOnEntries M (σ (f s))) (Matrix.of.symm τ)
            (Matrix.of.symm (symmetricDirection q))) / (2 * Real.pi * I) := by
        rw [Finset.mul_sum, Finset.sum_div]
        exact Finset.sum_congr rfl fun i _ => by ring
      rw [hs]
      ring
  have hT : T.det = h ^ (Fintype.card (SymmetricIndex g) + 1) * Q.det ^ (g + 1) := by
    rw [← Matrix.det_reindex_self (Equiv.optionEquivSumPUnit.{0, 0} (SymmetricIndex g)) T]
    have hReindexEq : Matrix.reindex (Equiv.optionEquivSumPUnit.{0, 0} (SymmetricIndex g))
        (Equiv.optionEquivSumPUnit.{0, 0} (SymmetricIndex g)) T =
        Matrix.fromBlocks (h • symmetricCongruenceMatrix Q) 0 (Matrix.of fun _ p => a p / (2 * Real.pi * I))
          (Matrix.of fun _ _ => h) := by
      ext (i | i) (j | j) <;> simp [T]
    rw [hReindexEq, Matrix.det_fromBlocks_zero₁₂, Matrix.det_smul, det_symmetricCongruenceMatrix]
    simp only [Matrix.det_unique, Matrix.of_apply]
    ring
  change (Matrix.of fun s t : Option (SymmetricIndex g) =>
      t.elim (thetaConstant M (symplecticAction2 γ τ) (f s))
        fun p => normalizedThetaDerivative M (symplecticAction2 γ τ) (f s) p).det = _ * _ * W.det
  rw [hOptionMatrixEq, Matrix.det_mul, Matrix.det_mul, Matrix.det_diagonal, hT, ← hSqDet, card_symmetricIndex,
    thetaFrameExponent]
  ring

theorem frame_transformation_from_constants : frameTransformationFromConstants := by
  intro hInitialInput hThetaDiff3 hThetaSeries2 hReduction40 hNAux g M h2 hM γ hγ
  obtain ⟨σ, ζ, hζ, hTransform15⟩ := hInitialInput g M h2 hM γ hγ
  refine ⟨σ, ζ, hζ, fun τ hτ => ?_⟩
  obtain ⟨h, hSqDet, hθ⟩ := hTransform15 τ hτ
  obtain ⟨c₁, hc₁⟩ := hNAux g M h2 hM τ hτ
  exact ⟨h, hSqDet, hθ, theta_frame_det_transform hThetaDiff3 hThetaSeries2 hReduction40 hγ hζ hTransform15 hτ hc₁ hSqDet hθ⟩

end ArithmeticCore.AbelianHeights2
