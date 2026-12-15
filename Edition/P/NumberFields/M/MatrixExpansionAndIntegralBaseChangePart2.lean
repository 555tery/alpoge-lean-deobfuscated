/- Reading edition
Proves that matrix expansion preserves addition and multiplication, describes expanded
integer matrices, and compares integral and rational expansions in compatible bases.
-/

import P.NumberFields.A.ArithmeticModelsByRestrictionOfScalarsPart2

open scoped BigOperators
noncomputable section
namespace ArithmeticCore.NumberFields
open AuxiliaryTheory NumberField Module HeightElimination

variable {n ι κ μ : Type} [Fintype n] [DecidableEq n]

theorem restrict_scalars_int_matrix_cast {R S : Type} [CommRing R] [CommRing S] [Algebra R S] (b : Basis n R S) (t : Matrix κ ι ℤ) :
    restrictScalarsMatrix b (intMatrixCast S t) = intMatrixCast R (matrixTensorIdentity n t) := by
  ext k i
  simp only [restrictScalarsMatrix, matrixTensorIdentity, intMatrixCast, Matrix.of_apply, Matrix.map_apply, map_intCast]
  rw [← Matrix.diagonal_intCast', Matrix.diagonal_apply]
  split_ifs <;> simp

theorem blockLeftMul_mul {R S : Type} [CommRing R] [CommRing S] [Algebra R S] [Fintype κ] (b : Basis n R S)
    (t : Matrix μ κ S) (s : Matrix κ ι S) : restrictScalarsMatrix b (t * s) = restrictScalarsMatrix b t * restrictScalarsMatrix b s := by
  ext k i
  simp only [restrictScalarsMatrix, Matrix.of_apply, Matrix.mul_apply, map_sum, map_mul, Matrix.sum_apply,
    Fintype.sum_prod_type]

theorem blockLeftMul_add {R S : Type} [CommRing R] [CommRing S] [Algebra R S] (b : Basis n R S) (t t' : Matrix κ ι S) :
    restrictScalarsMatrix b (t + t') = restrictScalarsMatrix b t + restrictScalarsMatrix b t' := by
  ext k i
  simp [restrictScalarsMatrix]

omit [Fintype n] in
theorem matrix_tensor_identity_selection (f : κ → ι) : matrixTensorIdentity n (selectionMatrix ℤ f) =
    selectionMatrix ℤ (Prod.map f (id : n → n)) := by
  ext ⟨k, a⟩ ⟨i, c⟩
  simp only [matrixTensorIdentity, selectionMatrix, Matrix.of_apply, Prod.map, id, Prod.ext_iff]
  by_cases h : c = a <;> by_cases h' : i = f k <;> simp [h, h', eq_comm]

omit [Fintype n] in
theorem blockDiag_scalar_one [DecidableEq ι] (q : ℤ) : matrixTensorIdentity n (q • (1 : Matrix ι ι ℤ)) =
    q • (1 : Matrix (ι × n) (ι × n) ℤ) := by
  ext ⟨k, a⟩ ⟨i, c⟩
  simp only [matrixTensorIdentity, Matrix.of_apply, Matrix.smul_apply, Matrix.one_apply, Prod.ext_iff]
  by_cases h : a = c <;> by_cases h' : k = i <;> simp [h, h']

private theorem basis_repr_eq_integral_repr {𝔽 : Type} [Field 𝔽] [NumberField 𝔽] {ω : Basis (Fin (finrank ℚ 𝔽)) ℤ (𝓞 𝔽)}
    {b : Basis (Fin (finrank ℚ 𝔽)) ℚ 𝔽} (b_eq : ∀ j, b j = ω j) (y : 𝓞 𝔽) (i : Fin (finrank ℚ 𝔽)) :
    b.repr (y : 𝔽) i = (ω.repr y i : ℚ) := by
  have hy : (y : 𝔽) = b.equivFun.symm (fun j => (ω.repr y j : ℚ)) := by
    rw [Basis.equivFun_symm_apply]
    conv_lhs => rw [← ω.sum_repr y]
    change algebraMap (𝓞 𝔽) 𝔽 _ = _
    simp [map_sum, b_eq, Int.cast_smul_eq_zsmul]
  rw [hy, ← Basis.equivFun_apply, LinearEquiv.apply_symm_apply]

theorem restrict_scalars_matrix_to_field {𝔽 : Type} [Field 𝔽] [NumberField 𝔽] {ω : Basis (Fin (finrank ℚ 𝔽)) ℤ (𝓞 𝔽)}
    {b : Basis (Fin (finrank ℚ 𝔽)) ℚ 𝔽} (b_eq : ∀ j, b j = ω j) (t : Matrix κ ι (𝓞 𝔽)) :
    restrictScalarsMatrix b (toFieldMatrix t) = intMatrixCast ℚ (restrictScalarsMatrix ω t) := by
  ext k i
  simp only [restrictScalarsMatrix, toFieldMatrix, intMatrixCast, Matrix.of_apply, Matrix.map_apply,
      Algebra.leftMulMatrix_eq_repr_mul, b_eq]
  rw [← basis_repr_eq_integral_repr b_eq]
  rfl

end ArithmeticCore.NumberFields
