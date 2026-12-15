/- Reading edition
Writes the complex structure of a Siegel point in real and imaginary blocks and proves it
squares to −1, is infinitesimally symplectic, gives a positive definite unimodular metric,
and varies injectively and continuously.
-/

import Mathlib
import P.Siegel.S.SiegelDomainLieStructureInputs
set_option autoImplicit false

noncomputable section
namespace Siegel2
open Matrix Complex

variable {g : ℕ}

private abbrev realPartMatrix (τ : CoordinateFamily g) : Matrix (Fin g) (Fin g) ℝ := τ.map re
private abbrev imPart (τ : CoordinateFamily g) : Matrix (Fin g) (Fin g) ℝ := τ.map im

private lemma complexStructure_eq_blocks (τ : CoordinateFamily g) : hcLe2 τ = fromBlocks (realPartMatrix τ * (imPart τ)⁻¹)
    (-(imPart τ + realPartMatrix τ * (imPart τ)⁻¹ * realPartMatrix τ)) (imPart τ)⁻¹
    (-((imPart τ)⁻¹ * realPartMatrix τ)) := rfl

private lemma isUnit_det_imPart {τ : CoordinateFamily g} (h : τ ∈ siegelProof g) : IsUnit (imPart τ).det :=
  (Matrix.isUnit_iff_isUnit_det _).mp h.2.isUnit

private lemma re_im_symm {τ : CoordinateFamily g} (h : τ.IsSymm) : (realPartMatrix τ).IsSymm ∧ (imPart τ).IsSymm :=
  ⟨h.map _, h.map _⟩

private lemma complexStructure_sq {τ : CoordinateFamily g} (h : τ ∈ siegelProof g) : hcLe2 τ * hcLe2 τ = -1 := by
  have hu := isUnit_det_imPart h
  have h1 : imPart τ * (imPart τ)⁻¹ = 1 := mul_nonsing_inv _ hu
  have h2 : (imPart τ)⁻¹ * imPart τ = 1 := nonsing_inv_mul _ hu
  have hMulInvMul (M : Matrix (Fin g) (Fin g) ℝ) : imPart τ * ((imPart τ)⁻¹ * M) = M := by
    rw [← Matrix.mul_assoc, h1, Matrix.one_mul]
  have h2' (M : Matrix (Fin g) (Fin g) ℝ) : (imPart τ)⁻¹ * (imPart τ * M) = M := by
    rw [← Matrix.mul_assoc, h2, Matrix.one_mul]
  rw [complexStructure_eq_blocks, fromBlocks_multiply, ← fromBlocks_one, fromBlocks_neg, neg_zero]
  congr 1
  · simp only [Matrix.add_mul, Matrix.neg_mul, Matrix.mul_assoc, h1]
    abel
  · simp only [Matrix.mul_add, Matrix.add_mul, Matrix.mul_neg, Matrix.neg_mul, Matrix.mul_assoc,
      hMulInvMul, h2, Matrix.mul_one, neg_neg]
    abel
  · simp only [Matrix.neg_mul, Matrix.mul_assoc]
    abel
  · simp only [Matrix.mul_add, Matrix.mul_neg, Matrix.neg_mul, Matrix.mul_assoc, h2, neg_neg]
    abel

private lemma complexStructure_isInfSymplectic {τ : CoordinateFamily g} (h : τ ∈ siegelProof g) : IsInfinitesimallySymplectic (hcLe2 τ) := by
  obtain ⟨hx, hy⟩ := re_im_symm h.1
  have hw : ((imPart τ)⁻¹)ᵀ = (imPart τ)⁻¹ := by rw [transpose_nonsing_inv, hy.eq]
  rw [IsInfinitesimallySymplectic, complexStructure_eq_blocks, fromBlocks_transpose, J, fromBlocks_multiply, fromBlocks_multiply,
    fromBlocks_add, ← fromBlocks_zero]
  simp only [transpose_mul, transpose_add, transpose_neg, hw, hx.eq, hy.eq, Matrix.mul_assoc,
    Matrix.mul_zero, Matrix.zero_mul, Matrix.mul_one, Matrix.one_mul, Matrix.mul_neg,
    Matrix.neg_mul]
  congr 1 <;> abel

private lemma extendModuli_eq_fromBlocks_conj {τ : CoordinateFamily g} (h : τ ∈ siegelProof g) : extendModuli τ =
    (fromBlocks 1 (-realPartMatrix τ) 0 1)ᵀ * fromBlocks (imPart τ)⁻¹ 0 0 (imPart τ) *
      fromBlocks 1 (-realPartMatrix τ) 0 1 := by
  obtain ⟨hx, -⟩ := re_im_symm h.1
  rw [extendModuli, complexStructure_eq_blocks, J, fromBlocks_transpose, fromBlocks_multiply, fromBlocks_multiply,
    fromBlocks_multiply, fromBlocks_neg]
  simp only [transpose_one, transpose_zero, transpose_neg, hx.eq, Matrix.mul_add,
    Matrix.mul_neg, Matrix.neg_mul, Matrix.mul_assoc, Matrix.mul_one, Matrix.one_mul,
    Matrix.mul_zero,
    Matrix.zero_mul, add_zero, zero_add, neg_neg, neg_zero]
  congr 1
  abel

private lemma posDef_fromBlocks_diag2 {m n : Type} [Fintype m] [Fintype n]
    {A : Matrix m m ℝ} {D : Matrix n n ℝ} (hA : A.PosDef) (hD : D.PosDef) :
    (fromBlocks A 0 0 D).PosDef := by
  rw [posDef_iff_dotProduct_mulVec]
  refine ⟨hA.1.fromBlocks (by simp) hD.1, fun v hvNeZero => ?_⟩
  have hv' : v ∘ Sum.inl ≠ 0 ∨ v ∘ Sum.inr ≠ 0 := by
    by_contra! hc
    exact hvNeZero (funext fun i => by
      cases i with
      | inl i => exact congrFun hc.1 i
      | inr i => exact congrFun hc.2 i)
  have key : star v ⬝ᵥ (fromBlocks A 0 0 D) *ᵥ v =
      star (v ∘ Sum.inl) ⬝ᵥ A *ᵥ (v ∘ Sum.inl) + star (v ∘ Sum.inr) ⬝ᵥ D *ᵥ (v ∘ Sum.inr) := by
    rw [fromBlocks_mulVec]
    simp [dotProduct, Fintype.sum_sum_type]
  rw [key]
  rcases hv' with hv' | hv'
  · exact add_pos_of_pos_of_nonneg (hA.dotProduct_mulVec_pos hv')
      (hD.posSemidef.dotProduct_mulVec_nonneg _)
  · exact add_pos_of_nonneg_of_pos (hA.posSemidef.dotProduct_mulVec_nonneg _)
      (hD.dotProduct_mulVec_pos hv')

private lemma hodgeMetric_posDef {τ : CoordinateFamily g} (h : τ ∈ siegelProof g) : (extendModuli τ).PosDef := by
  have hP : IsUnit (fromBlocks (1 : Matrix (Fin g) (Fin g) ℝ) (-realPartMatrix τ) 0
      (1 : Matrix (Fin g) (Fin g) ℝ)) := by
    rw [isUnit_iff_isUnit_det, det_fromBlocks_zero₂₁, det_one, mul_one]
    exact isUnit_one
  rw [extendModuli_eq_fromBlocks_conj h, ← conjTranspose_eq_transpose_of_trivial]
  exact (posDef_fromBlocks_diag2 h.2.inv h.2).conjTranspose_mul_mul_same
    (mulVec_injective_iff_isUnit.mpr hP)

private lemma hodgeMetric_det {τ : CoordinateFamily g} (h : τ ∈ siegelProof g) : (extendModuli τ).det = 1 := by
  rw [extendModuli_eq_fromBlocks_conj h, det_mul, det_mul, det_transpose, det_fromBlocks_zero₂₁, det_fromBlocks_zero₂₁,
    det_one, det_nonsing_inv_mul_det _ (isUnit_det_imPart h), mul_one, one_mul, mul_one]

private lemma isComplexStructure_iff_blocks (τ : CoordinateFamily g) (A : MatrixFamily g ℝ) :
    isComplexStructureAt τ A ↔
      A * fromBlocks (imPart τ) (realPartMatrix τ) 0 1 = fromBlocks (realPartMatrix τ) (-imPart τ) 1 0 := by
  have hReEq8 : ∀ {k : Type} (M : Matrix (Fin g ⊕ Fin g) k ℂ),
      (A.map ofReal * M).map re = A * M.map re :=
    fun M => by ext i j; simp [Matrix.mul_apply, Complex.re_sum]
  have hImEq4 : ∀ {k : Type} (M : Matrix (Fin g ⊕ Fin g) k ℂ),
      (A.map ofReal * M).map im = A * M.map im :=
    fun M => by ext i j; simp [Matrix.mul_apply, Complex.im_sum]
  have hMatrixPair : ∀ {k : Type} (M N : Matrix (Fin g ⊕ Fin g) k ℂ),
      M = N ↔ M.map re = N.map re ∧ M.map im = N.map im := fun M N => by
    refine ⟨fun h => by rw [h]; exact ⟨rfl, rfl⟩, fun ⟨h1, h2⟩ => ?_⟩
    ext i j
    exact Complex.ext (congrFun (congrFun h1 i) j) (congrFun (congrFun h2 i) j)
  have hFromRowsRe : (fromRows τ (1 : CoordinateFamily g)).map re = fromRows (realPartMatrix τ) 1 := by
    ext i j; rcases i with i | i <;> simp [Matrix.one_apply, apply_ite]
  have hMapIm : (fromRows τ (1 : CoordinateFamily g)).map im = fromRows (imPart τ) 0 := by
    ext i j; rcases i with i | i <;> simp [Matrix.one_apply, apply_ite]
  have hK : fromBlocks (imPart τ) (realPartMatrix τ) 0 (1 : Matrix (Fin g) (Fin g) ℝ) =
      fromCols (fromRows (imPart τ) 0) (fromRows (realPartMatrix τ) 1) := by
    ext i j; rcases i with i | i <;> rcases j with j | j <;> rfl
  have hR : fromBlocks (realPartMatrix τ) (-imPart τ) 1 (0 : Matrix (Fin g) (Fin g) ℝ) =
      fromCols (fromRows (realPartMatrix τ) 1) (-fromRows (imPart τ) 0) := by
    ext i j; rcases i with i | i <;> rcases j with j | j <;> simp
  have hSmulRe : (I • fromRows τ (1 : CoordinateFamily g)).map re = -(fromRows τ (1 : CoordinateFamily g)).map im := by
    ext i j; simp
  have hSmulIm : (I • fromRows τ (1 : CoordinateFamily g)).map im = (fromRows τ (1 : CoordinateFamily g)).map re := by
    ext i j; simp
  rw [isComplexStructureAt, hMatrixPair, hReEq8, hImEq4, hSmulRe, hSmulIm, hFromRowsRe, hMapIm, hK, hR, mul_fromCols, fromCols_inj.eq_iff]
  exact and_comm

private lemma complexStructure_mul_blocks {τ : CoordinateFamily g} (h : τ ∈ siegelProof g) :
    hcLe2 τ * fromBlocks (imPart τ) (realPartMatrix τ) 0 1 =
      fromBlocks (realPartMatrix τ) (-imPart τ) 1 0 := by
  have h2 : (imPart τ)⁻¹ * imPart τ = 1 := nonsing_inv_mul _ (isUnit_det_imPart h)
  rw [complexStructure_eq_blocks, fromBlocks_multiply]
  simp only [Matrix.mul_assoc, Matrix.mul_one, Matrix.mul_zero, add_zero, h2]
  congr 1 <;> abel

private lemma isComplexStructure_iff_eq {τ : CoordinateFamily g} (h : τ ∈ siegelProof g) (A : MatrixFamily g ℝ) : isComplexStructureAt τ A ↔ A = hcLe2 τ := by
  have hK : IsUnit (fromBlocks (imPart τ) (realPartMatrix τ) 0 (1 : Matrix (Fin g) (Fin g) ℝ)) := by
    rw [isUnit_iff_isUnit_det, det_fromBlocks_zero₂₁, det_one, mul_one]
    exact isUnit_det_imPart h
  rw [isComplexStructure_iff_blocks, ← complexStructure_mul_blocks h]
  exact ⟨fun hA => hK.mul_left_injective hA, fun hA => hA ▸ rfl⟩

private lemma injOn_complexStructure : Set.InjOn hcLe2 (siegelProof g) := by
  intro τ₁ h₁ τ₂ h₂ he
  rw [complexStructure_eq_blocks, complexStructure_eq_blocks, fromBlocks_inj] at he
  obtain ⟨hA, -, hC, -⟩ := he
  have hImEq4 : imPart τ₁ = imPart τ₂ := by
    rw [← nonsing_inv_nonsing_inv _ (isUnit_det_imPart h₁), hC,
      nonsing_inv_nonsing_inv _ (isUnit_det_imPart h₂)]
  have hReEq8 : realPartMatrix τ₁ = realPartMatrix τ₂ := by
    have e1 : realPartMatrix τ₁ = realPartMatrix τ₁ * (imPart τ₁)⁻¹ * imPart τ₁ := by
      rw [Matrix.mul_assoc, nonsing_inv_mul _ (isUnit_det_imPart h₁), Matrix.mul_one]
    have e2 : realPartMatrix τ₂ = realPartMatrix τ₂ * (imPart τ₂)⁻¹ * imPart τ₂ := by
      rw [Matrix.mul_assoc, nonsing_inv_mul _ (isUnit_det_imPart h₂), Matrix.mul_one]
    rw [e1, e2, hA, hImEq4]
  ext i j
  exact Complex.ext (congrFun (congrFun hReEq8 i) j) (congrFun (congrFun hImEq4 i) j)

private lemma continuousOn_complexStructure : ContinuousOn hcLe2 (siegelProof g) := by
  have hReEq8 : Continuous (realPartMatrix : CoordinateFamily g → _) := continuous_id.matrix_map continuous_re
  have hImEq4 : Continuous (imPart : CoordinateFamily g → _) := continuous_id.matrix_map continuous_im
  have hinv : ContinuousOn (fun τ : CoordinateFamily g => (imPart τ)⁻¹) (siegelProof g) := by
    have hInvDetContinuousOn : ContinuousOn (fun τ : CoordinateFamily g => ((imPart τ).det)⁻¹) (siegelProof g) :=
      (hImEq4.matrix_det.continuousOn).inv₀ fun τ h => (isUnit_det_imPart h).ne_zero
    have := hInvDetContinuousOn.smul (hImEq4.matrix_adjugate.continuousOn)
    refine this.congr fun τ _ => ?_
    show (τ.map im)⁻¹ = _
    rw [Matrix.inv_def, Ring.inverse_eq_inv']
    rfl
  rw [continuousOn_iff_continuous_domRestrict] at hinv ⊢
  have hReRestrictContinuous : Continuous ((siegelProof g).domRestrict (realPartMatrix : CoordinateFamily g → _)) :=
    hReEq8.comp continuous_subtype_val
  have hImRestrictContinuous : Continuous ((siegelProof g).domRestrict (imPart : CoordinateFamily g → _)) :=
    hImEq4.comp continuous_subtype_val
  show Continuous fun τ : siegelProof g => fromBlocks (realPartMatrix τ.1 * (imPart τ.1)⁻¹)
    (-(imPart τ.1 + realPartMatrix τ.1 * (imPart τ.1)⁻¹ * realPartMatrix τ.1)) (imPart τ.1)⁻¹
    (-((imPart τ.1)⁻¹ * realPartMatrix τ.1))
  exact Continuous.matrix_fromBlocks (hReRestrictContinuous.matrix_mul hinv)
    ((hImRestrictContinuous.add ((hReRestrictContinuous.matrix_mul hinv).matrix_mul hReRestrictContinuous)).neg) hinv (hinv.matrix_mul hReRestrictContinuous).neg

private lemma siegel_nonempty : (siegelProof g).Nonempty := by
  refine ⟨I • (1 : CoordinateFamily g), (isSymm_one (α := ℂ)).smul I, ?_⟩
  have : (I • (1 : CoordinateFamily g)).map im = 1 := by
    ext i j; by_cases hij : i = j <;> simp [Matrix.one_apply, hij]
  rw [this]
  exact PosDef.one

theorem complex_structure_properties : coefficientNorm2 := fun _ =>
  ⟨fun _ h => ⟨complexStructure_sq h, complexStructure_isInfSymplectic h, hodgeMetric_posDef h, hodgeMetric_det h, isComplexStructure_iff_eq h⟩,
    injOn_complexStructure, continuousOn_complexStructure, siegel_nonempty⟩

end Siegel2
