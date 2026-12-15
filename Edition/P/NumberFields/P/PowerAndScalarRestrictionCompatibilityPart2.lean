/- Reading edition
Shows how power equivalences and restriction of scalars transport saturation, growth
rates, p-adic scaling, block sums and integer matrix operations.
-/

import P.NumberFields.M.MatrixExpansionAndIntegralBaseChangePart2

open scoped BigOperators ENNReal
noncomputable section
namespace ArithmeticCore.NumberFields
open AuxiliaryTheory NumberField Module HeightElimination

section MatrixAux3
variable {n ι κ : Type} [Fintype n] [DecidableEq n]

private theorem blockLeftMul_selectionMatrix {𝔽 : Type} [Field 𝔽] [Algebra ℚ 𝔽] (b : Basis n ℚ 𝔽) (f : κ → ι) :
    restrictScalarsMatrix b (selectionMatrix 𝔽 f) = selectionMatrix ℚ (Prod.map f (id : n → n)) := by
  ext k i
  by_cases h1 : i.1 = f k.1 <;> by_cases h2 : k.2 = i.2 <;>
    simp [restrictScalarsMatrix, selectionMatrix, Matrix.one_apply, Prod.ext_iff, h1, h2, eq_comm]

end MatrixAux3

namespace TensorIdentityEquivalence
variable {T T' : Closed2} {n : Type} [Fintype n] [DecidableEq n] (h : TensorIdentityEquivalence T T' n) {ι κ : Type} [Fintype ι] [Fintype κ]

theorem isIntegralSaturated_transport_iff (S : T'.Sub ι) : T'.isIntegralSaturated S ↔ T.isIntegralSaturated (h.e ι S) := by
  unfold Closed2.isIntegralSaturated
  rw [← h.mem, ← h.o ι, (h.e ι).le_iff_le]
  refine and_congr Iff.rfl (and_congr Iff.rfl (forall_congr' fun t => imp_congr_right fun _ => ?_))
  rw [← h.scale2, ← h.scale2, ← (h.e ι).map_inf, (h.e ι).injective.eq_iff]

theorem growthRate_transport (S : T'.Sub ι) : T.growthRate (h.e ι S) = Fintype.card n * T'.growthRate S := by
  unfold Closed2.growthRate
  rw [← h.o ι, ← h.scale2, ← h.rel, ENNReal.toReal_mul, ENNReal.toReal_natCast]

include h in
theorem place_tree_compatible {ℓ : ℕ} (hT : T.isPadicScaling ℓ) : T'.isPadicScaling ℓ := by
  intro ι _ _ S hS q hq
  apply (h.e ι).injective
  rw [h.map, blockDiag_scalar_one, h.scale2]
  exact hT _ ((h.mem S).1 hS) q hq

theorem embed_block_sum (S : T'.Sub ι) (S' : T'.Sub κ) :
    h.e (ι ⊕ κ) (S.blockSum S') = (h.e ι S).comap2 (selectionMatrix ℤ (Prod.map Sum.inl (id : n → n))) ⊓
      (h.e κ S').comap2 (selectionMatrix ℤ (Prod.map Sum.inr (id : n → n))) := by
  rw [SubmoduleModel.Sub.prod_eq_inf_comap, (h.e _).map_inf, h.comap, h.comap, matrix_tensor_identity_selection, matrix_tensor_identity_selection]

theorem transport_unit_object : h.e Unit T'.o = T.o.pow (Unit × n) := by
  simpa only [SubmoduleModel.Sub.pow_unit] using h.o Unit

end TensorIdentityEquivalence

namespace RestrictionOfScalars
variable {𝔽 n : Type} [Field 𝔽] [Algebra ℚ 𝔽] [Fintype n] [DecidableEq n] {b : Basis n ℚ 𝔽} {M : FiniteRankModel.{0} ℚ}
  {N : FiniteRankModel.{0} 𝔽} (st : RestrictionOfScalars b M N) {ι κ : Type} [Fintype ι] [Fintype κ]

theorem embed_block_sum (S : N.Sub ι) (S' : N.Sub κ) :
    st.e (ι ⊕ κ) (S.blockSum S') = (st.e ι S).comap2 (selectionMatrix ℚ (Prod.map Sum.inl (id : n → n))) ⊓
      (st.e κ S').comap2 (selectionMatrix ℚ (Prod.map Sum.inr (id : n → n))) := by
  rw [SubmoduleModel.Sub.prod_eq_inf_comap, map_inf, st.comap, st.comap, blockLeftMul_selectionMatrix, blockLeftMul_selectionMatrix]

theorem transport_map_intMatrix (t : Matrix κ ι ℤ) (S : N.Sub ι) :
    st.e κ (S.map (intMatrixCast 𝔽 t)) = (st.e ι S).map (intMatrixCast ℚ (matrixTensorIdentity n t)) := by
  rw [st.map, restrict_scalars_int_matrix_cast]

theorem transport_comap_intMatrix (t : Matrix κ ι ℤ) (S : N.Sub κ) :
    st.e ι (S.comap2 (intMatrixCast 𝔽 t)) = (st.e κ S).comap2 (intMatrixCast ℚ (matrixTensorIdentity n t)) := by
  rw [st.comap, restrict_scalars_int_matrix_cast]

end RestrictionOfScalars

theorem map_nonzero_scalar_eq {K : Type} [Field K] {M : FiniteRankModel.{0} K} {ι : Type} [Fintype ι] [DecidableEq ι] {a : K}
    (ha : a ≠ 0) (S : M.Sub ι) : S.map (a • (1 : Matrix ι ι K)) = S := by
  apply Subtype.ext
  rw [SubmoduleModel.Sub.val_map, arithmeticAction_smul, arithmeticAction_one, Submodule.map_smul _ _ _ ha, Submodule.map_id]

end ArithmeticCore.NumberFields
