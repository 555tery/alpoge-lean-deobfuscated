/- Reading edition
Factors the determinant of a column-scaled block matrix product, computes its two families
of rows, and bounds nonarchimedean determinants by products of row bounds.
-/

import P.Vojta.S.ScaledTangentGeneratorsAndPlaceBounds

namespace ArithmeticCore.V.AtlasAssembly.TangentMinorPlaceSumAssembly
open Matrix

variable {F : Type} [Field F]

def sigmaMatrices {ρ σ X : Type} (x : X → F) (R : Matrix ρ X F) (I : σ → X) : Matrix ρ σ F :=
  Matrix.of fun i t => R i (I t) / x (I t)

private lemma sigmaMatrices_mul_left {ρ τ σ X : Type} [Fintype τ] (x : X → F) (M : Matrix ρ τ F) (N : Matrix τ X F)
    (I : σ → X) : sigmaMatrices x (M * N) I = M * sigmaMatrices x N I := by
  ext i t
  simp [sigmaMatrices, Matrix.mul_apply, Finset.sum_div, mul_div_assoc]

theorem nonarchimedean_det_le_prod2 {ι : Type} [Fintype ι] [DecidableEq ι] (w : AbsoluteValue F ℝ) (hw : IsNonarchimedean w)
    (M : Matrix ι ι F) (R : ι → ℝ) (h : ∀ i j, w (M i j) ≤ R i) : w M.det ≤ ∏ i, R i := by
  rw [Matrix.det_apply]
  obtain ⟨p, -, hp⟩ := hw.finset_image_add_of_nonempty
    (fun p : Equiv.Perm ι => Equiv.Perm.sign p • ∏ i, M (p i) i) Finset.univ_nonempty
  refine hp.trans ?_
  have hs : w (Equiv.Perm.sign p • ∏ i, M (p i) i) = w (∏ i, M (p i) i) := by
    rcases Int.units_eq_one_or (Equiv.Perm.sign p) with h | h <;> simp [h]
  rw [hs, map_prod]
  calc ∏ i, w (M (p i) i) ≤ ∏ i, R (p i) :=
        Finset.prod_le_prod₀ (fun i _ => w.nonneg _) fun i _ => h _ _
    _ = ∏ i, R i := Equiv.prod_comp p R

theorem det_scaled_block_product {σ X κ : Type} [Fintype σ] [DecidableEq σ] [Fintype κ] [DecidableEq κ] {s : ℕ} (x : X → F)
    (V : Matrix σ X F) (T : Matrix (Fin s ⊕ κ) σ F) (D : Matrix (Fin s) (Fin s) F) (Y : Matrix κ (Fin s) F)
    (e : σ ≃ Fin s ⊕ κ) (I : σ → X) :
    ((sigmaMatrices x ((Matrix.fromBlocks 1 0 Y 1 : Matrix (Fin s ⊕ κ) (Fin s ⊕ κ) F) *
      ((Matrix.fromBlocks D 0 0 1 : Matrix (Fin s ⊕ κ) (Fin s ⊕ κ) F) * T * V)) I).submatrix e id).det =
      D.det * (T.submatrix e id).det * ArithmeticCore.V.Vojta.tangentLogMinor x V I := by
  have hsub : ∀ (A : Matrix (Fin s ⊕ κ) σ F) (C : Matrix σ σ F),
      (A * C).submatrix e id = A.submatrix e id * C := fun A C => by
    ext i j; simp [Matrix.mul_apply]
  rw [sigmaMatrices_mul_left, Matrix.mul_assoc, sigmaMatrices_mul_left, sigmaMatrices_mul_left, ← Matrix.mul_assoc,
      ← Matrix.mul_assoc, hsub,
    Matrix.det_mul, ← Matrix.submatrix_mul_equiv _ _ e e id, Matrix.det_mul, Matrix.det_submatrix_equiv_self, Matrix.det_mul,
    Matrix.det_fromBlocks_zero₁₂, Matrix.det_fromBlocks_zero₁₂]
  simp [ArithmeticCore.V.Vojta.tangentLogMinor, sigmaMatrices]

theorem block_product_inl_row {σ X κ : Type} [Fintype σ] [Fintype κ] [DecidableEq κ] {s : ℕ} (V : Matrix σ X F)
    (T : Matrix (Fin s ⊕ κ) σ F) (D : Matrix (Fin s) (Fin s) F) (Y : Matrix κ (Fin s) F) (a : Fin s) :
    ((Matrix.fromBlocks 1 0 Y 1 : Matrix (Fin s ⊕ κ) (Fin s ⊕ κ) F) *
      ((Matrix.fromBlocks D 0 0 1 : Matrix (Fin s ⊕ κ) (Fin s ⊕ κ) F) * T * V)) (.inl a) = (D * (T.submatrix .inl id * V)) a := by
  rw [Matrix.mul_assoc (Matrix.fromBlocks D 0 0 1)]
  ext j
  simp [Matrix.mul_apply, Fintype.sum_sum_type, Matrix.one_apply]

theorem block_product_inr_row {σ X κ : Type} [Fintype σ] [Fintype κ] [DecidableEq κ] {s : ℕ} (V : Matrix σ X F)
    (T : Matrix (Fin s ⊕ κ) σ F) (D : Matrix (Fin s) (Fin s) F) (Y : Matrix κ (Fin s) F) (c : κ) :
    ((Matrix.fromBlocks 1 0 Y 1 : Matrix (Fin s ⊕ κ) (Fin s ⊕ κ) F) *
      ((Matrix.fromBlocks D 0 0 1 : Matrix (Fin s ⊕ κ) (Fin s ⊕ κ) F) * T * V)) (.inr c) =
      (T * V) (.inr c) + Y c ᵥ* (D * (T.submatrix .inl id * V)) := by
  rw [Matrix.mul_assoc (Matrix.fromBlocks D 0 0 1)]
  ext j
  simp [Matrix.mul_apply, Matrix.vecMul, dotProduct, Fintype.sum_sum_type, Matrix.one_apply, add_comm]

end ArithmeticCore.V.AtlasAssembly.TangentMinorPlaceSumAssembly
