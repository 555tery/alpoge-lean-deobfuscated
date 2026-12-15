/- Reading edition
Defines the action τ ↦ (Aτ + B)(Cτ + D)⁻¹ of integral symplectic matrices and proves it
preserves Siegel space, with nonzero automorphy determinant and det Im transforming by
|det(Cτ + D)|⁻².
-/

module
public import P.AbelianHeights.T.ThetaFramesAndRelativeHeights
public import Mathlib.LinearAlgebra.SymplecticGroup

@[expose] public section

noncomputable section

namespace ArithmeticCore.AbelianHeights2

open Matrix Complex

variable {g : ℕ}

def automorphyFactor3 (γ : Matrix (Fin g ⊕ Fin g) (Fin g ⊕ Fin g) ℤ) (τ : Matrix (Fin g) (Fin g) ℂ) :
    Matrix (Fin g) (Fin g) ℂ :=
  γ.toBlocks₂₁.map ((↑) : ℤ → ℂ) * τ + γ.toBlocks₂₂.map ((↑) : ℤ → ℂ)

def symplecticMobius (γ : Matrix (Fin g ⊕ Fin g) (Fin g ⊕ Fin g) ℤ) (τ : Matrix (Fin g) (Fin g) ℂ) :
    Matrix (Fin g) (Fin g) ℂ :=
  (γ.toBlocks₁₁.map ((↑) : ℤ → ℂ) * τ + γ.toBlocks₁₂.map ((↑) : ℤ → ℂ)) * (automorphyFactor3 γ τ)⁻¹

private def symplecticNumerator2 (γ : Matrix (Fin g ⊕ Fin g) (Fin g ⊕ Fin g) ℤ) (τ : Matrix (Fin g) (Fin g) ℂ) :
    Matrix (Fin g) (Fin g) ℂ :=
  γ.toBlocks₁₁.map ((↑) : ℤ → ℂ) * τ + γ.toBlocks₁₂.map ((↑) : ℤ → ℂ)

private lemma symplecticMobius_eq_num_mul_inv (γ : Matrix (Fin g ⊕ Fin g) (Fin g ⊕ Fin g) ℤ) (τ : Matrix (Fin g) (Fin g) ℂ) :
    symplecticMobius γ τ = symplecticNumerator2 γ τ * (automorphyFactor3 γ τ)⁻¹ := rfl

private def imC (Z : Matrix (Fin g) (Fin g) ℂ) : Matrix (Fin g) (Fin g) ℂ :=
  (Z.map Complex.im).map ((↑) : ℝ → ℂ)

private lemma symplectic_block_cross_identity {R : Type*} [CommRing R] {A B C D σ τ : Matrix (Fin g) (Fin g) R}
    (h₁ : Aᵀ * C = Cᵀ * A) (h₂ : Bᵀ * D = Dᵀ * B) (h₃ : Aᵀ * D - Cᵀ * B = 1) :
    (σ * Cᵀ + Dᵀ) * (A * τ + B) - (σ * Aᵀ + Bᵀ) * (C * τ + D) = τ - σ := by
  have h₄ : Dᵀ * A - Bᵀ * C = 1 := by
    simpa [transpose_sub, transpose_mul] using congrArg transpose h₃
  calc _ = σ * (Cᵀ * A - Aᵀ * C) * τ - σ * (Aᵀ * D - Cᵀ * B) + (Dᵀ * A - Bᵀ * C) * τ
        + (Dᵀ * B - Bᵀ * D) := by noncomm_ring
    _ = τ - σ := by rw [h₁, h₂, h₃, h₄, sub_self, sub_self]; noncomm_ring

private lemma symplectic_block_relations2 {γ : Matrix (Fin g ⊕ Fin g) (Fin g ⊕ Fin g) ℤ}
    (hγ : γ ∈ symplecticGroup (Fin g) ℤ) :
    (γ.toBlocks₁₁.map ((↑) : ℤ → ℂ))ᵀ * γ.toBlocks₂₁.map ((↑) : ℤ → ℂ) =
        (γ.toBlocks₂₁.map ((↑) : ℤ → ℂ))ᵀ * γ.toBlocks₁₁.map ((↑) : ℤ → ℂ) ∧
      (γ.toBlocks₁₂.map ((↑) : ℤ → ℂ))ᵀ * γ.toBlocks₂₂.map ((↑) : ℤ → ℂ) =
        (γ.toBlocks₂₂.map ((↑) : ℤ → ℂ))ᵀ * γ.toBlocks₁₂.map ((↑) : ℤ → ℂ) ∧
      (γ.toBlocks₁₁.map ((↑) : ℤ → ℂ))ᵀ * γ.toBlocks₂₂.map ((↑) : ℤ → ℂ) -
        (γ.toBlocks₂₁.map ((↑) : ℤ → ℂ))ᵀ * γ.toBlocks₁₂.map ((↑) : ℤ → ℂ) = 1 := by
  rw [← fromBlocks_toBlocks γ, SymplecticGroup.fromBlocks_mem_iff] at hγ
  obtain ⟨h₁, h₂, h₃⟩ := hγ
  have e : ∀ X Y : Matrix (Fin g) (Fin g) ℤ,
      (X.map ((↑) : ℤ → ℂ))ᵀ * Y.map ((↑) : ℤ → ℂ) = (Int.castRingHom ℂ).mapMatrix (Xᵀ * Y) := by
    intro X Y
    rw [map_mul, RingHom.mapMatrix_apply, RingHom.mapMatrix_apply, transpose_map]
    rfl
  refine ⟨?_, ?_, ?_⟩
  · rw [e, e, h₁]
  · rw [e, e, h₂]
  · rw [e, e, ← map_sub, h₃, map_one]

private lemma intCast_conjTranspose_eq_transpose (X : Matrix (Fin g) (Fin g) ℤ) :
    (X.map ((↑) : ℤ → ℂ))ᴴ = (X.map ((↑) : ℤ → ℂ))ᵀ := by
  ext i j
  simp [conjTranspose_apply]

private lemma sub_conjTranspose_eq_two_I_imPart {Z : Matrix (Fin g) (Fin g) ℂ} (hDataZ : Z.IsSymm) :
    Z - Zᴴ = (2 * I) • imC Z := by
  ext i j
  rw [Matrix.sub_apply, Matrix.smul_apply, conjTranspose_apply, hDataZ.apply i j]
  apply Complex.ext
  · simp [imC]
  · simp [imC]; ring

private lemma re_star_dot_imPart_mulVec (Z : Matrix (Fin g) (Fin g) ℂ) (w : Fin g → ℂ) :
    (star w ⬝ᵥ (imC Z *ᵥ w)).re =
      (fun i => (w i).re) ⬝ᵥ ((Z.map Complex.im) *ᵥ fun i => (w i).re) +
        (fun i => (w i).im) ⬝ᵥ ((Z.map Complex.im) *ᵥ fun i => (w i).im) := by
  simp only [dotProduct, mulVec, imC, Complex.re_sum, map_apply, Pi.star_apply, Finset.mul_sum,
    ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  simp

private lemma re_quadratic_imPart_pos {Z : Matrix (Fin g) (Fin g) ℂ} (hDataZ : (Z.map Complex.im).PosDef)
    {w : Fin g → ℂ} (hw : w ≠ 0) : 0 < (star w ⬝ᵥ (imC Z *ᵥ w)).re := by
  rw [re_star_dot_imPart_mulVec]
  have q : ∀ x : Fin g → ℝ, 0 ≤ x ⬝ᵥ ((Z.map Complex.im) *ᵥ x) := fun x => by
    by_cases hx : x = 0
    · simp [hx]
    · simpa using (hDataZ.dotProduct_mulVec_pos hx).le
  by_cases ha : (fun i => (w i).re) = 0
  · have hb : (fun i => (w i).im) ≠ 0 := by
      intro hb
      apply hw
      funext i
      exact Complex.ext (congrFun ha i) (congrFun hb i)
    have := hDataZ.dotProduct_mulVec_pos hb
    simp only [star_trivial] at this
    linarith [q (fun i => (w i).re)]
  · have := hDataZ.dotProduct_mulVec_pos ha
    simp only [star_trivial] at this
    linarith [q (fun i => (w i).im)]

private lemma denom_num_hermitian_cross {γ : Matrix (Fin g ⊕ Fin g) (Fin g ⊕ Fin g) ℤ}
    (hγ : γ ∈ symplecticGroup (Fin g) ℤ) (τ : Matrix (Fin g) (Fin g) ℂ) :
    (automorphyFactor3 γ τ)ᴴ * symplecticNumerator2 γ τ - (symplecticNumerator2 γ τ)ᴴ * automorphyFactor3 γ τ = τ - τᴴ := by
  obtain ⟨h₁, h₂, h₃⟩ := symplectic_block_relations2 hγ
  simp only [automorphyFactor3, symplecticNumerator2, conjTranspose_add, conjTranspose_mul, intCast_conjTranspose_eq_transpose]
  exact symplectic_block_cross_identity h₁ h₂ h₃

private lemma denom_num_transpose_comm {γ : Matrix (Fin g ⊕ Fin g) (Fin g ⊕ Fin g) ℤ}
    (hγ : γ ∈ symplecticGroup (Fin g) ℤ) {τ : Matrix (Fin g) (Fin g) ℂ} (hτ : τ.IsSymm) :
    (automorphyFactor3 γ τ)ᵀ * symplecticNumerator2 γ τ = (symplecticNumerator2 γ τ)ᵀ * automorphyFactor3 γ τ := by
  obtain ⟨h₁, h₂, h₃⟩ := symplectic_block_relations2 hγ
  have := symplectic_block_cross_identity (σ := τ) (τ := τ) h₁ h₂ h₃
  rw [sub_self, sub_eq_zero] at this
  simpa only [automorphyFactor3, symplecticNumerator2, transpose_add, transpose_mul, hτ.eq] using this

theorem det_automorphyFactor_ne_zero {γ : Matrix (Fin g ⊕ Fin g) (Fin g ⊕ Fin g) ℤ}
    (hγ : γ ∈ symplecticGroup (Fin g) ℤ) {τ : Matrix (Fin g) (Fin g) ℂ} (hτ : sourceSiegel τ) :
    (automorphyFactor3 γ τ).det ≠ 0 := by
  intro hDetIm2
  obtain ⟨v, hVNeZero, hMulVecZero⟩ := exists_mulVec_eq_zero_iff.2 hDetIm2
  have key := denom_num_hermitian_cross hγ τ
  rw [sub_conjTranspose_eq_two_I_imPart hτ.1] at key
  have h0 : star v ⬝ᵥ (((automorphyFactor3 γ τ)ᴴ * symplecticNumerator2 γ τ - (symplecticNumerator2 γ τ)ᴴ * automorphyFactor3 γ τ) *ᵥ v)
      = 0 := by
    rw [sub_mulVec, dotProduct_sub, ← mulVec_mulVec, ← mulVec_mulVec, hMulVecZero, mulVec_zero,
      dotProduct_zero, sub_zero, dotProduct_mulVec, ← star_mulVec, hMulVecZero, star_zero, zero_dotProduct]
  rw [key, smul_mulVec, dotProduct_smul, smul_eq_mul, mul_eq_zero] at h0
  rcases h0 with h0 | h0
  · simp at h0
  · have := re_quadratic_imPart_pos hτ.2 hVNeZero
    rw [h0] at this
    simp at this

private lemma symplecticMobius_isSymm {γ : Matrix (Fin g ⊕ Fin g) (Fin g ⊕ Fin g) ℤ}
    (hγ : γ ∈ symplecticGroup (Fin g) ℤ) {τ : Matrix (Fin g) (Fin g) ℂ} (hτ : sourceSiegel τ) :
    (symplecticMobius γ τ).IsSymm := by
  have hM : IsUnit (automorphyFactor3 γ τ).det := isUnit_iff_ne_zero.2 (det_automorphyFactor_ne_zero hγ hτ)
  have hDetUnit : IsUnit (automorphyFactor3 γ τ)ᵀ.det := by rwa [det_transpose]
  have h := denom_num_transpose_comm hγ hτ.1
  rw [IsSymm, symplecticMobius_eq_num_mul_inv, transpose_mul, transpose_nonsing_inv]
  calc ((automorphyFactor3 γ τ)ᵀ)⁻¹ * (symplecticNumerator2 γ τ)ᵀ
      = ((automorphyFactor3 γ τ)ᵀ)⁻¹ * ((symplecticNumerator2 γ τ)ᵀ * automorphyFactor3 γ τ) * (automorphyFactor3 γ τ)⁻¹ := by
        rw [Matrix.mul_assoc, Matrix.mul_assoc, mul_nonsing_inv _ hM, Matrix.mul_one]
    _ = ((automorphyFactor3 γ τ)ᵀ)⁻¹ * ((automorphyFactor3 γ τ)ᵀ * symplecticNumerator2 γ τ) * (automorphyFactor3 γ τ)⁻¹ := by
        rw [h]
    _ = symplecticNumerator2 γ τ * (automorphyFactor3 γ τ)⁻¹ := by
        rw [← Matrix.mul_assoc, nonsing_inv_mul _ hDetUnit, Matrix.one_mul]

private lemma imPart_symplecticMobius {γ : Matrix (Fin g ⊕ Fin g) (Fin g ⊕ Fin g) ℤ}
    (hγ : γ ∈ symplecticGroup (Fin g) ℤ) {τ : Matrix (Fin g) (Fin g) ℂ} (hτ : sourceSiegel τ) :
    imC (symplecticMobius γ τ) = ((automorphyFactor3 γ τ)⁻¹)ᴴ * imC τ * (automorphyFactor3 γ τ)⁻¹ := by
  have hM : IsUnit (automorphyFactor3 γ τ).det := isUnit_iff_ne_zero.2 (det_automorphyFactor_ne_zero hγ hτ)
  have h1 : ∀ X : Matrix (Fin g) (Fin g) ℂ,
      ((automorphyFactor3 γ τ)⁻¹)ᴴ * ((automorphyFactor3 γ τ)ᴴ * X) = X := fun X => by
    rw [← Matrix.mul_assoc, ← conjTranspose_mul, mul_nonsing_inv _ hM, conjTranspose_one,
      Matrix.one_mul]
  have key := denom_num_hermitian_cross hγ τ
  rw [sub_conjTranspose_eq_two_I_imPart hτ.1] at key
  have e : (2 * I) • imC (symplecticMobius γ τ) =
      (2 * I) • (((automorphyFactor3 γ τ)⁻¹)ᴴ * imC τ * (automorphyFactor3 γ τ)⁻¹) := by
    calc (2 * I) • imC (symplecticMobius γ τ) = symplecticMobius γ τ - (symplecticMobius γ τ)ᴴ :=
          (sub_conjTranspose_eq_two_I_imPart (symplecticMobius_isSymm hγ hτ)).symm
      _ = ((automorphyFactor3 γ τ)⁻¹)ᴴ * ((automorphyFactor3 γ τ)ᴴ * symplecticNumerator2 γ τ -
            (symplecticNumerator2 γ τ)ᴴ * automorphyFactor3 γ τ) * (automorphyFactor3 γ τ)⁻¹ := by
          simp only [symplecticMobius_eq_num_mul_inv, conjTranspose_mul, Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_assoc,
            mul_nonsing_inv _ hM, Matrix.mul_one, h1]
      _ = (2 * I) • (((automorphyFactor3 γ τ)⁻¹)ᴴ * imC τ * (automorphyFactor3 γ τ)⁻¹) := by
          rw [key, Matrix.mul_smul, Matrix.smul_mul]
  exact smul_right_injective _ (by simp) e

theorem symplecticMobius_mem_siegel {γ : Matrix (Fin g ⊕ Fin g) (Fin g ⊕ Fin g) ℤ} (hγ : γ ∈ symplecticGroup (Fin g) ℤ)
    {τ : Matrix (Fin g) (Fin g) ℂ} (hτ : sourceSiegel τ) : sourceSiegel (symplecticMobius γ τ) := by
  refine ⟨symplecticMobius_isSymm hγ hτ, PosDef.of_dotProduct_mulVec_pos ?_ fun x hx => ?_⟩
  · rw [IsHermitian, conjTranspose_eq_transpose_of_trivial]
    exact (symplecticMobius_isSymm hγ hτ).map _
  · have hM : IsUnit (automorphyFactor3 γ τ).det :=
      isUnit_iff_ne_zero.2 (det_automorphyFactor_ne_zero hγ hτ)
    have hw : (automorphyFactor3 γ τ)⁻¹ *ᵥ (fun i => (x i : ℂ)) ≠ 0 := by
      intro h0
      apply hx
      have h2 := congrArg (automorphyFactor3 γ τ *ᵥ ·) h0
      simp only [mulVec_mulVec, mul_nonsing_inv _ hM, one_mulVec, mulVec_zero] at h2
      funext i
      simpa using congrFun h2 i
    have hpos := re_quadratic_imPart_pos hτ.2 hw
    have e := re_star_dot_imPart_mulVec (symplecticMobius γ τ) (fun i => (x i : ℂ))
    rw [imPart_symplecticMobius hγ hτ, ← mulVec_mulVec, ← mulVec_mulVec, dotProduct_mulVec, ← star_mulVec] at e
    simp only [Complex.ofReal_re, Complex.ofReal_im] at e
    rw [e] at hpos
    rw [star_trivial]
    simpa using hpos

theorem det_im_symplecticMobius_mul_normSq {γ : Matrix (Fin g ⊕ Fin g) (Fin g ⊕ Fin g) ℤ} (hγ : γ ∈ symplecticGroup (Fin g) ℤ)
    {τ : Matrix (Fin g) (Fin g) ℂ} (hτ : sourceSiegel τ) :
    ((symplecticMobius γ τ).map Complex.im).det * ‖(automorphyFactor3 γ τ).det‖ ^ 2 = (τ.map Complex.im).det := by
  have hM : IsUnit (automorphyFactor3 γ τ).det := isUnit_iff_ne_zero.2 (det_automorphyFactor_ne_zero hγ hτ)
  have hDetIm2 : ∀ Z : Matrix (Fin g) (Fin g) ℂ, ((Z.map Complex.im).det : ℂ) = (imC Z).det :=
    fun Z => Complex.ofRealHom.map_det _
  have hinv : (automorphyFactor3 γ τ)⁻¹.det * (automorphyFactor3 γ τ).det = 1 := by
    rw [← det_mul, nonsing_inv_mul _ hM, det_one]
  have hs : starRingEnd ℂ (automorphyFactor3 γ τ)⁻¹.det * starRingEnd ℂ (automorphyFactor3 γ τ).det = 1 := by
    rw [← map_mul, hinv, map_one]
  apply Complex.ofReal_injective
  push_cast
  rw [hDetIm2, hDetIm2, imPart_symplecticMobius hγ hτ, det_mul, det_mul, det_conjTranspose, ← Complex.mul_conj',
    Complex.star_def]
  linear_combination (imC τ).det * (starRingEnd ℂ (automorphyFactor3 γ τ)⁻¹.det *
    starRingEnd ℂ (automorphyFactor3 γ τ).det) * hinv + (imC τ).det * hs

end ArithmeticCore.AbelianHeights2
