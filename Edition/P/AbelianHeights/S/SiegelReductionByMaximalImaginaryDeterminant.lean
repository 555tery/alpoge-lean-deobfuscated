/- Reading edition
Studies how det Im τ changes under the integral symplectic action and uses shear and
coordinate inversion matrices to show that maximizing τ have Im τ00 ≥ 1/2 when |Re τ00| ≤
1/2.
-/

module
public import P.AbelianHeights.T.ThetaProductSurjectivityStatements

@[expose] public section

noncomputable section

namespace ArithmeticCore.AbelianHeights2

open Matrix Complex ComplexConjugate

variable {g : ℕ}

private lemma symplectic_block_relations {γ : Matrix (Fin g ⊕ Fin g) (Fin g ⊕ Fin g) ℤ}
    (hγ : γ ∈ symplecticGroup (Fin g) ℤ) :
    γ.toBlocks₂₁ᵀ * γ.toBlocks₁₁ - γ.toBlocks₁₁ᵀ * γ.toBlocks₂₁ = 0 ∧
    γ.toBlocks₂₁ᵀ * γ.toBlocks₁₂ - γ.toBlocks₁₁ᵀ * γ.toBlocks₂₂ = -1 ∧
    γ.toBlocks₂₂ᵀ * γ.toBlocks₁₁ - γ.toBlocks₁₂ᵀ * γ.toBlocks₂₁ = 1 ∧
    γ.toBlocks₂₂ᵀ * γ.toBlocks₁₂ - γ.toBlocks₁₂ᵀ * γ.toBlocks₂₂ = 0 := by
  have h := SymplecticGroup.mem_iff'.mp hγ
  rw [← fromBlocks_toBlocks γ, fromBlocks_transpose, J, fromBlocks_multiply,
    fromBlocks_multiply] at h
  obtain ⟨h1, h2, h3, h4⟩ := fromBlocks_inj.mp h
  simp only [Matrix.mul_zero, Matrix.mul_one, Matrix.mul_neg, zero_add, add_zero,
    Matrix.neg_mul] at h1 h2 h3 h4
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [sub_eq_add_neg]; simpa using h1
  · rw [sub_eq_add_neg]; simpa using h2
  · rw [sub_eq_add_neg]; simpa using h3
  · rw [sub_eq_add_neg]; simpa using h4

private abbrev intCastMatrix4 (P : Matrix (Fin g) (Fin g) ℤ) : Matrix (Fin g) (Fin g) ℂ :=
  P.map (Int.cast : ℤ → ℂ)

private lemma intCastMatrix_mul3 (P Q : Matrix (Fin g) (Fin g) ℤ) :
    intCastMatrix4 (P * Q) = intCastMatrix4 P * intCastMatrix4 Q := by
  ext i j; simp [Matrix.mul_apply]

private lemma intCastMatrix_block_relation {P Q R S Z : Matrix (Fin g) (Fin g) ℤ}
    (h : Pᵀ * Q - Rᵀ * S = Z) : (intCastMatrix4 P)ᵀ * intCastMatrix4 Q - (intCastMatrix4 R)ᵀ * intCastMatrix4 S = intCastMatrix4 Z := by
  subst h; ext i j; simp [Matrix.mul_apply]

private lemma intCastMatrix_conjTranspose (P : Matrix (Fin g) (Fin g) ℤ) :
    (intCastMatrix4 P)ᴴ = (intCastMatrix4 P)ᵀ := by
  ext i j; simp [conjTranspose_apply]

private lemma sub_conj_transpose_eq_two_I_smul_im {X : Matrix (Fin g) (Fin g) ℂ} (hX : X.IsSymm) :
    X - Xᴴ = (2 * I) • (X.map Complex.im).map (Complex.ofReal) := by
  ext i j
  simp only [Matrix.sub_apply, conjTranspose_apply, hX.apply, Matrix.smul_apply, map_apply,
    smul_eq_mul]
  rw [Complex.star_def, Complex.sub_conj]
  push_cast; ring

private lemma im_det_symplectic_action {γ : Matrix (Fin g ⊕ Fin g) (Fin g ⊕ Fin g) ℤ}
    (hγ : γ ∈ symplecticGroup (Fin g) ℤ) {τ : Matrix (Fin g) (Fin g) ℂ} (hτ : τ.IsSymm)
    (hM : IsUnit (symplecticDenominator γ τ).det) (hW : (symplecticAction2 γ τ).IsSymm) :
    ((symplecticAction2 γ τ).map Complex.im).det *
      Complex.normSq (symplecticDenominator γ τ).det = (τ.map Complex.im).det := by
  obtain ⟨r1, r2, hThirdBlockRelation, hFourthBlockRelation⟩ := symplectic_block_relations hγ
  have c1 := intCastMatrix_block_relation r1
  have c2 := intCastMatrix_block_relation r2
  have hThirdRelationCast := intCastMatrix_block_relation hThirdBlockRelation
  have hFourthRelationCast := intCastMatrix_block_relation hFourthBlockRelation
  set M := symplecticDenominator γ τ with hMDef
  set N := symplecticNumerator γ τ with hNSpec
  set W := symplecticAction2 γ τ with hCast2
  have hWMEqualsN : W * M = N := by
    rw [hCast2, symplecticAction2, Matrix.mul_assoc, Matrix.nonsing_inv_mul _ hM, Matrix.mul_one]
  have hMN : Mᴴ * N - Nᴴ * M = τ - τᴴ := by
    have e1 : Mᴴ = τᴴ * (intCastMatrix4 γ.toBlocks₂₁)ᵀ + (intCastMatrix4 γ.toBlocks₂₂)ᵀ := by
      rw [hMDef, symplecticDenominator, conjTranspose_add, conjTranspose_mul,
        intCastMatrix_conjTranspose, intCastMatrix_conjTranspose]
    have e2 : Nᴴ = τᴴ * (intCastMatrix4 γ.toBlocks₁₁)ᵀ + (intCastMatrix4 γ.toBlocks₁₂)ᵀ := by
      rw [hNSpec, symplecticNumerator, conjTranspose_add, conjTranspose_mul,
        intCastMatrix_conjTranspose, intCastMatrix_conjTranspose]
    have hAdjointDiffExpansion : Mᴴ * N - Nᴴ * M =
        τᴴ * ((intCastMatrix4 γ.toBlocks₂₁)ᵀ * intCastMatrix4 γ.toBlocks₁₁ -
          (intCastMatrix4 γ.toBlocks₁₁)ᵀ * intCastMatrix4 γ.toBlocks₂₁) * τ +
        τᴴ * ((intCastMatrix4 γ.toBlocks₂₁)ᵀ * intCastMatrix4 γ.toBlocks₁₂ -
          (intCastMatrix4 γ.toBlocks₁₁)ᵀ * intCastMatrix4 γ.toBlocks₂₂) +
        ((intCastMatrix4 γ.toBlocks₂₂)ᵀ * intCastMatrix4 γ.toBlocks₁₁ -
          (intCastMatrix4 γ.toBlocks₁₂)ᵀ * intCastMatrix4 γ.toBlocks₂₁) * τ +
        ((intCastMatrix4 γ.toBlocks₂₂)ᵀ * intCastMatrix4 γ.toBlocks₁₂ -
          (intCastMatrix4 γ.toBlocks₁₂)ᵀ * intCastMatrix4 γ.toBlocks₂₂) := by
      rw [e1, e2, hMDef, hNSpec, symplecticDenominator, symplecticNumerator]
      noncomm_ring
    rw [hAdjointDiffExpansion, c1, c2, hThirdRelationCast, hFourthRelationCast]
    have z : intCastMatrix4 (0 : Matrix (Fin g) (Fin g) ℤ) = 0 := by ext; simp
    have o : intCastMatrix4 (1 : Matrix (Fin g) (Fin g) ℤ) = 1 := by ext i j; simp [one_apply]
    have n : intCastMatrix4 (-1 : Matrix (Fin g) (Fin g) ℤ) = -1 := by ext i j; simp [one_apply]
    rw [z, o, n]
    noncomm_ring
  have key : Mᴴ * ((W.map Complex.im).map Complex.ofReal) * M =
      (τ.map Complex.im).map Complex.ofReal := by
    have hTwoINeZero : (2 * I : ℂ) ≠ 0 := by simp
    have : (2 * I) • (Mᴴ * ((W.map Complex.im).map Complex.ofReal) * M) =
        (2 * I) • ((τ.map Complex.im).map Complex.ofReal) := by
      calc (2 * I) • (Mᴴ * ((W.map Complex.im).map Complex.ofReal) * M)
          = Mᴴ * ((2 * I) • (W.map Complex.im).map Complex.ofReal) * M := by
            rw [Matrix.mul_smul, Matrix.smul_mul]
        _ = Mᴴ * (W - Wᴴ) * M := by rw [sub_conj_transpose_eq_two_I_smul_im hW]
        _ = Mᴴ * N - Nᴴ * M := by
            rw [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_assoc Mᴴ W, hWMEqualsN,
              ← conjTranspose_mul, hWMEqualsN]
        _ = τ - τᴴ := hMN
        _ = (2 * I) • ((τ.map Complex.im).map Complex.ofReal) := sub_conj_transpose_eq_two_I_smul_im hτ
    exact smul_right_injective _ hTwoINeZero this
  have hDetOne5 := congrArg Matrix.det key
  rw [det_mul, det_mul, det_conjTranspose] at hDetOne5
  have hImWDetCast : ((W.map Complex.im).map Complex.ofReal).det = ((W.map Complex.im).det : ℂ) :=
    (RingHom.map_det Complex.ofRealHom _).symm
  have hImTauDetCast : ((τ.map Complex.im).map Complex.ofReal).det = ((τ.map Complex.im).det : ℂ) :=
    (RingHom.map_det Complex.ofRealHom _).symm
  rw [hImWDetCast, hImTauDetCast] at hDetOne5
  apply Complex.ofReal_injective
  push_cast
  rw [← hDetOne5, Complex.normSq_eq_conj_mul_self, Complex.star_def]
  ring

private def unimodularShearMatrix (U V S : Matrix (Fin g) (Fin g) ℤ) :
    Matrix (Fin g ⊕ Fin g) (Fin g ⊕ Fin g) ℤ :=
  fromBlocks Uᵀ (S * V) 0 V

private lemma unimodularShear_mem_symplectic {U V S : Matrix (Fin g) (Fin g) ℤ} (hVU : V * U = 1)
    (hS : Sᵀ = S) : unimodularShearMatrix U V S ∈ symplecticGroup (Fin g) ℤ := by
  rw [SymplecticGroup.mem_iff, unimodularShearMatrix, J, fromBlocks_transpose, fromBlocks_multiply,
    fromBlocks_multiply]
  have h1 : (V * U)ᵀ = 1 := by rw [hVU, transpose_one]
  rw [transpose_mul] at h1
  congr 1
  · simp only [Matrix.mul_zero, Matrix.mul_one, Matrix.mul_neg, zero_add, add_zero,
      Matrix.neg_mul, transpose_mul, hS]
    rw [transpose_transpose, Matrix.mul_assoc, hVU, Matrix.mul_one, ← Matrix.mul_assoc, h1,
      Matrix.one_mul]
    simp
  · simp [h1]
  · simp [hVU]
  · simp

private lemma symplecticAction_unimodularShear {U V S : Matrix (Fin g) (Fin g) ℤ} (hVU : V * U = 1)
    (τ : Matrix (Fin g) (Fin g) ℂ) :
    symplecticAction2 (unimodularShearMatrix U V S) τ = intCastMatrix4 Uᵀ * τ * intCastMatrix4 U + intCastMatrix4 S := by
  have hUV : U * V = 1 := mul_eq_one_comm.mp hVU
  have hinv : (intCastMatrix4 V)⁻¹ = intCastMatrix4 U := by
    apply Matrix.inv_eq_left_inv
    rw [← intCastMatrix_mul3, hUV]; ext i j; simp [one_apply]
  have hVU' : intCastMatrix4 V * intCastMatrix4 U = 1 := by
    rw [← intCastMatrix_mul3, hVU]; ext i j; simp [one_apply]
  have h0 : intCastMatrix4 (0 : Matrix (Fin g) (Fin g) ℤ) = 0 := by ext; simp
  simp only [symplecticAction2, symplecticNumerator, symplecticDenominator, unimodularShearMatrix,
    toBlocks_fromBlocks₁₁, toBlocks_fromBlocks₁₂, toBlocks_fromBlocks₂₁, toBlocks_fromBlocks₂₂]
  change (intCastMatrix4 Uᵀ * τ + intCastMatrix4 (S * V)) * (intCastMatrix4 0 * τ + intCastMatrix4 V)⁻¹ = _
  rw [h0, Matrix.zero_mul, zero_add, hinv, Matrix.add_mul, intCastMatrix_mul3, Matrix.mul_assoc (intCastMatrix4 S),
    hVU', Matrix.mul_one]

private def diagonalIndicator3 (k : Fin g) (a b : ℤ) : Matrix (Fin g) (Fin g) ℤ :=
  diagonal fun i => if i = k then a else b

private def coordinateInversionMatrix (k : Fin g) : Matrix (Fin g ⊕ Fin g) (Fin g ⊕ Fin g) ℤ :=
  fromBlocks (diagonalIndicator3 k 0 1) (diagonalIndicator3 k (-1) 0) (diagonalIndicator3 k 1 0) (diagonalIndicator3 k 0 1)

private lemma coordinateInversion_mem_symplectic (k : Fin g) :
    coordinateInversionMatrix k ∈ symplecticGroup (Fin g) ℤ := by
  rw [SymplecticGroup.mem_iff, coordinateInversionMatrix, J, fromBlocks_transpose, fromBlocks_multiply,
    fromBlocks_multiply]
  simp only [diagonalIndicator3, diagonal_transpose, Matrix.mul_zero, Matrix.mul_one, Matrix.mul_neg,
    zero_add, add_zero, Matrix.neg_mul, diagonal_mul_diagonal]
  congr 1 <;> ext i j <;> simp [diagonal_apply, one_apply] <;> split_ifs <;> simp_all

private lemma det_denominator_coordinateInversion (k : Fin g) (hk : k.val = 0)
    (τ : Matrix (Fin g) (Fin g) ℂ) :
    (symplecticDenominator (coordinateInversionMatrix k) τ).det = τ k k := by
  have entry : ∀ i j, symplecticDenominator (coordinateInversionMatrix k) τ i j =
      (if i = k then τ i j else 0) + (if i = j ∧ i ≠ k then 1 else 0) := by
    intro i j
    simp only [symplecticDenominator, coordinateInversionMatrix, toBlocks_fromBlocks₂₁,
      toBlocks_fromBlocks₂₂, diagonalIndicator3]
    by_cases hik : i = k <;> by_cases hij : i = j <;>
      simp [diagonal_apply, Matrix.add_apply, Matrix.diagonal_mul, hik, hij]
  rw [det_of_isUpperTriangular]
  · rw [Finset.prod_eq_single k]
    · simp [entry]
    · intro i _ hik; simp [entry, hik]
    · simp
  · intro i j hji
    rw [entry]
    have hik : i ≠ k := by
      rintro rfl
      simp only [id] at hji
      rw [Fin.lt_def, hk] at hji
      omega
    have hij : i ≠ j := by rintro rfl; exact lt_irrefl _ hji
    simp [hik, hij]

private lemma im_congruence_transform (P : Matrix (Fin g) (Fin g) ℤ) (τ : Matrix (Fin g) (Fin g) ℂ) :
    (intCastMatrix4 Pᵀ * τ * intCastMatrix4 P).map Complex.im =
      (P.map (Int.cast : ℤ → ℝ))ᵀ * τ.map Complex.im * P.map (Int.cast : ℤ → ℝ) := by
  ext i j
  simp [Matrix.mul_apply, Complex.im_sum, Finset.sum_mul]

private lemma im_diag_ge_half_of_maximal (hReduction40 : symplecticActionWellDefined2) {τ : Matrix (Fin g) (Fin g) ℂ}
    (hτ : sourceSiegel τ)
    (hmax : ∀ γ ∈ symplecticGroup (Fin g) ℤ,
      ((symplecticAction2 γ τ).map Complex.im).det ≤ (τ.map Complex.im).det)
    (k : Fin g) (hk : k.val = 0) (hReLe4 : |(τ k k).re| ≤ 1 / 2) : 1 / 2 ≤ (τ k k).im := by
  have hσ := coordinateInversion_mem_symplectic k
  obtain ⟨hunit, hActionSiegel, -⟩ := hReduction40 g _ hσ τ hτ
  have hActionIdentity := im_det_symplectic_action hσ hτ.1 hunit hActionSiegel.1
  rw [det_denominator_coordinateInversion k hk] at hActionIdentity
  have h1 := hmax _ hσ
  have hp1 : 0 < ((symplecticAction2 (coordinateInversionMatrix k) τ).map Complex.im).det :=
    hActionSiegel.2.det_pos
  have hns : 1 ≤ Complex.normSq (τ k k) := by
    by_contra h
    push Not at h
    nlinarith [mul_lt_mul_of_pos_left h hp1]
  have hpos : 0 < (τ k k).im := hτ.2.diag_pos (i := k)
  rw [Complex.normSq_apply] at hns
  have hDiagReSqLeQuarter : (τ k k).re * (τ k k).re ≤ 1 / 4 := by
    have := abs_le.mp hReLe4
    nlinarith
  nlinarith

theorem siegel_reduction_constant_exists : reductionFromMinkowski := by
  intro hReduction40 hMatrixReduction hMax g
  obtain ⟨reductionConstant, hcM, hM⟩ := hMatrixReduction g
  refine ⟨min reductionConstant (1 / 2), lt_min hcM (by norm_num), fun τ hτ => ?_⟩
  obtain ⟨γ₀, hGammaMaxMem, hmax⟩ := hMax g τ hτ
  have hMaxActionSiegel : sourceSiegel (symplecticAction2 γ₀ τ) := (hReduction40 g γ₀ hGammaMaxMem τ hτ).2.1
  obtain ⟨U, hU, hReducedConditions⟩ := hM ((symplecticAction2 γ₀ τ).map Complex.im) hMaxActionSiegel.2
  simp only at hReducedConditions
  obtain ⟨hReducedDiag, hoff, hReducedThirdCond⟩ := hReducedConditions
  have hVU : U⁻¹ * U = 1 := Matrix.nonsing_inv_mul U hU
  set τ₁ := symplecticAction2 γ₀ τ with hτ₁
  set τ' := intCastMatrix4 Uᵀ * τ₁ * intCastMatrix4 U with hτ'
  have hTauSymm : τ'ᵀ = τ' := by
    have e1 : (intCastMatrix4 U)ᵀ = intCastMatrix4 Uᵀ := by ext; simp
    have e2 : (intCastMatrix4 Uᵀ)ᵀ = intCastMatrix4 U := by ext; simp
    rw [hτ', transpose_mul, transpose_mul, hMaxActionSiegel.1.eq, e1, e2, Matrix.mul_assoc]
  set S : Matrix (Fin g) (Fin g) ℤ := fun i j => -round ((τ' i j).re) with hS4
  have hS : Sᵀ = S := by
    ext i j
    have := congrFun (congrFun hTauSymm i) j
    simp only [transpose_apply] at this
    show -round (τ' j i).re = -round (τ' i j).re
    rw [this]
  have hTransformMem := unimodularShear_mem_symplectic hVU hS
  have hγ := mul_mem hTransformMem hGammaMaxMem
  refine ⟨_, hγ, ?_⟩
  have hcomp : symplecticAction2 (unimodularShearMatrix U U⁻¹ S * γ₀) τ = τ' + intCastMatrix4 S := by
    rw [(hReduction40 g γ₀ hGammaMaxMem τ hτ).2.2 _ hTransformMem, symplecticAction_unimodularShear hVU]
  set τ₂ := symplecticAction2 (unimodularShearMatrix U U⁻¹ S * γ₀) τ with hτ₂
  have hTauTwoSiegel : sourceSiegel τ₂ := (hReduction40 g _ hγ τ hτ).2.1
  have hY : τ₂.map Complex.im =
      (U.map (Int.cast : ℤ → ℝ))ᵀ * τ₁.map Complex.im * U.map (Int.cast : ℤ → ℝ) := by
    rw [hcomp, ← im_congruence_transform U τ₁]
    ext i j
    simp [hτ']
  have hDetOne5 : (τ₂.map Complex.im).det = (τ₁.map Complex.im).det := by
    have hdU : (U.map (Int.cast : ℤ → ℝ)).det = (U.det : ℝ) :=
      (RingHom.map_det (Int.castRingHom ℝ) U).symm
    rw [hY, det_mul, det_mul, det_transpose, hdU]
    rcases Int.isUnit_iff.mp hU with h | h <;> simp [h]
  have hImDetMax : ∀ γ ∈ symplecticGroup (Fin g) ℤ,
      ((symplecticAction2 γ τ₂).map Complex.im).det ≤ (τ₂.map Complex.im).det := by
    intro γ' hγ'
    rw [← (hReduction40 g _ hγ τ hτ).2.2 γ' hγ', hDetOne5]
    exact hmax _ (mul_mem hγ' hγ)
  have hReLe4 : ∀ i j, |(τ₂ i j).re| ≤ 1 / 2 := by
    intro i j
    rw [hcomp]
    have := abs_sub_round (τ' i j).re
    have e : intCastMatrix4 S i j = ((-round (τ' i j).re : ℤ) : ℂ) := rfl
    rw [Matrix.add_apply, e, Complex.add_re, Complex.intCast_re]
    push_cast
    simpa [sub_eq_add_neg] using this
  rw [← hY] at hReducedDiag hoff hReducedThirdCond
  simp only [Matrix.map_apply] at hReducedDiag hoff
  have hHalfLeDiagIm : ∀ i : Fin g, 1 / 2 ≤ (τ₂ i i).im := by
    intro i
    have hk : (⟨0, i.pos⟩ : Fin g).val = 0 := rfl
    have := im_diag_ge_half_of_maximal hReduction40 hTauTwoSiegel hImDetMax ⟨0, i.pos⟩ hk (hReLe4 _ _)
    exact this.trans (hReducedDiag _ _ (by rw [Fin.le_def]; exact Nat.zero_le _))
  have hsym : ∀ i j, (τ₂ j i).im = (τ₂ i j).im := fun i j => by rw [hTauTwoSiegel.1.apply]
  have hc1 : min reductionConstant (1 / 2) ≤ 1 := (min_le_right _ _).trans (by norm_num)
  refine ⟨fun i => (min_le_right _ _).trans (hHalfLeDiagIm i), fun i j => ?_, fun m => ?_, hReLe4⟩
  · have key : |(τ₂ i j).im| ≤ min (τ₂ i i).im (τ₂ j j).im := by
      rcases lt_trichotomy i j with h | h | h
      · have h1 := hoff i j h
        have h2 := hReducedDiag i j h.le
        have h3 := hHalfLeDiagIm i
        exact le_min (by linarith [abs_nonneg (τ₂ i j).im]) (by linarith [abs_nonneg (τ₂ i j).im])
      · subst h
        rw [abs_of_pos (by linarith [hHalfLeDiagIm i]), min_self]
      · have h1 := hoff j i h
        have h2 := hReducedDiag j i h.le
        have h3 := hHalfLeDiagIm j
        rw [hsym] at h1
        exact le_min (by linarith [abs_nonneg (τ₂ i j).im]) (by linarith [abs_nonneg (τ₂ i j).im])
    exact (mul_le_of_le_one_left (abs_nonneg _) hc1).trans key
  · have hs : 0 ≤ ∑ i, (τ₂ i i).im * m i ^ 2 :=
      Finset.sum_nonneg fun i _ => mul_nonneg (by linarith [hHalfLeDiagIm i]) (sq_nonneg _)
    exact (mul_le_mul_of_nonneg_right (min_le_left _ _) hs).trans (hReducedThirdCond m)

end ArithmeticCore.AbelianHeights2
