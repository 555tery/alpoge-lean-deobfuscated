/- Reading edition
Diagonalizes multiplication by a number field element using the invertible embedding
matrix to factor its characteristic polynomial over the complex embeddings.
-/

module
public import P.Arithmetic.A.AlgebraicModelAndDescentReductions

@[expose] public section

namespace ArithmeticCore.UniformSelection.PolyNorms
open Polynomial

theorem charpoly_diagonal_eq_prod {R : Type} [CommRing R] {n : ℕ} (v : Fin n → R) :
    (Matrix.diagonal v).charpoly = ∏ i, (X - C (v i)) := by
  rw [Matrix.charpoly_of_upperTriangular _ (Matrix.blockTriangular_diagonal v)]
  simp

theorem embedding_matrix_mul_left_mul_matrix2 {F : Type} [Field F] [NumberField F] {d : ℕ} (σ : Fin d → (F →ₐ[ℚ] ℂ))
    (e : Module.Basis (Fin d) ℚ F) (x : F) :
    (Matrix.of fun i j => σ i (e j)) * (Algebra.leftMulMatrix e x).map (algebraMap ℚ ℂ) =
      Matrix.diagonal (fun i => σ i x) * Matrix.of fun i j => σ i (e j) := by
  ext i j
  have h : σ i (x * e j) = ∑ k, σ i (e k) * algebraMap ℚ ℂ (e.repr (x * e j) k) := by
    conv_lhs => rw [← e.sum_repr (x * e j)]
    rw [map_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [Algebra.smul_def, map_mul, AlgHom.commutes, mul_comm]
  rw [Matrix.mul_apply, Matrix.diagonal_mul, Matrix.of_apply, ← map_mul, h]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [Matrix.of_apply, Matrix.map_apply, Algebra.leftMulMatrix_apply, LinearMap.toMatrix_apply] <;> rfl

theorem embedding_matrix_det_ne_zero {F : Type} [Field F] [NumberField F] {d : ℕ} (σ : Fin d ≃ (F →ₐ[ℚ] ℂ))
    (e : Module.Basis (Fin d) ℚ F) : (Matrix.of fun i j => σ i (e j)).det ≠ 0 := by
  have hT : (Matrix.of fun i j => σ i (e j)) = (Algebra.embeddingsMatrixReindex ℚ ℂ e σ).transpose := by
    ext i j
    rfl
  rw [hT, Matrix.det_transpose]
  intro h0
  have h := Algebra.discr_eq_det_embeddingsMatrixReindex_pow_two ℚ ℂ e σ
  rw [h0, zero_pow two_ne_zero, ← map_zero (algebraMap ℚ ℂ)] at h
  exact Algebra.discr_not_zero_of_basis ℚ e ((algebraMap ℚ ℂ).injective h)

theorem charpoly_splits_over_embeddings : EmbeddingHeightEstimate := by
  intro F _ _ d σ x hd
  let e : Module.Basis (Fin d) ℚ F := Module.finBasisOfFinrankEq ℚ F hd
  have hQ : IsUnit (Matrix.of fun i j => σ i (e j)).det := (embedding_matrix_det_ne_zero σ e).isUnit
  have hM : (Algebra.leftMulMatrix e x).map (algebraMap ℚ ℂ) =
      (Matrix.of fun i j => σ i (e j))⁻¹ *
        (Matrix.diagonal (fun i => σ i x) * Matrix.of fun i j => σ i (e j)) := by
    rw [← embedding_matrix_mul_left_mul_matrix2 (fun i => σ i) e x, ← Matrix.mul_assoc,
      Matrix.nonsing_inv_mul _ hQ, Matrix.one_mul]
  rw [← LinearMap.charpoly_toMatrix (Algebra.lmul ℚ F x) e, ← Algebra.leftMulMatrix_apply,
    ← Matrix.charpoly_map, hM, Matrix.charpoly_mul_comm, Matrix.mul_assoc, Matrix.mul_nonsing_inv _ hQ,
    Matrix.mul_one, charpoly_diagonal_eq_prod]

end ArithmeticCore.UniformSelection.PolyNorms
