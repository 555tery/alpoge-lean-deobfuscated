/- Reading edition
Chooses a full-rank square minor of maximal absolute determinant and uses Cramer's rule to
show every coefficient expressing the remaining rows through it has absolute value at most
one.
-/

module
public import P.Vojta.B.BlockDeterminantBoundInterfaces

@[expose] public section

noncomputable section
namespace ArithmeticCore.V.AtlasAssembly.MatrixMinors.RelativeTangentHeightAdditivityBound
open Matrix Module

namespace MaximalMinorFactorization

variable {F ι β : Type} [Field F]

theorem exists_submatrix_det_ne_zero_of_rank [Fintype ι] [Fintype β] [DecidableEq β] (A : Matrix ι β F)
    (hA : A.rank = Fintype.card β) : ∃ f : β → ι, (A.submatrix f id).det ≠ 0 := by
  have htop : Submodule.span F (Set.range A.row) = ⊤ := Submodule.eq_top_of_finrank_eq (by
    rw [← rank_eq_finrank_span_row, hA, Module.finrank_fintype_fun_eq_card])
  obtain ⟨κ, a, -, hSpan, hli⟩ := exists_linearIndependent' F A.row
  let b : Basis κ F (β → F) := Basis.mk hli (hSpan.trans htop).ge
  let e : κ ≃ β := b.indexEquiv (Pi.basisFun F β)
  refine ⟨a ∘ e.symm, ?_⟩
  have hLinIndep : LinearIndependent F fun i => (A.submatrix (a ∘ e.symm) id) i :=
    hli.comp e.symm e.symm.injective
  exact ((isUnit_iff_isUnit_det _).mp (linearIndependent_rows_iff_isUnit.mp hLinIndep)).ne_zero

theorem injective_of_submatrix_det_ne_zero [Fintype β] [DecidableEq β] (A : Matrix ι β F) (f : β → ι)
    (hf : (A.submatrix f id).det ≠ 0) : Function.Injective f := by
  intro j k hjk
  by_contra hNonzero
  exact hf (det_zero_of_row_eq hNonzero (by ext l; simp [hjk]))

theorem mul_inv_apply_eq_updateRow_det [Fintype β] [DecidableEq β] (A : Matrix ι β F) (M : Matrix β β F) (i : ι) (j : β) :
    (A * M⁻¹) i j = (M.updateRow j (A i)).det / M.det := by
  have h1 : (A * M.adjugate) i j = (M.updateRow j (A i)).det := by
    rw [← cramer_transpose_apply, cramer_eq_adjugate_mulVec, ← adjugate_transpose, mulVec_transpose]
    rfl
  rw [inv_def, Ring.inverse_eq_inv', Matrix.mul_smul, Matrix.smul_apply, smul_eq_mul, h1, div_eq_inv_mul]

theorem cramer_entry_le_one_of_max_minor [Fintype β] [DecidableEq β] (w : AbsoluteValue F ℝ) (A : Matrix ι β F) (f : β → ι)
    (hmax : ∀ g : β → ι, w (A.submatrix g id).det ≤ w (A.submatrix f id).det)
    (hNonzero : (A.submatrix f id).det ≠ 0) (i : ι) (j : β) : w ((A * (A.submatrix f id)⁻¹) i j) ≤ 1 := by
  have hInd2 : (A.submatrix f id).updateRow j (A i) = A.submatrix (Function.update f j i) id := by
    ext k l
    simp only [updateRow_apply, submatrix_apply, Function.update_apply, id_eq]
    split_ifs <;> rfl
  rw [mul_inv_apply_eq_updateRow_det, map_div₀, hInd2, div_le_one (w.pos hNonzero)]
  exact hmax _

end MaximalMinorFactorization

open MaximalMinorFactorization in
theorem exists_bounded_minor_factorization : MaximalMinorFactorization := by
  intro F ι β _ _ _ _ _ w A hA
  obtain ⟨f₀, hf₀⟩ := exists_submatrix_det_ne_zero_of_rank A hA
  have : Nonempty (β → ι) := ⟨f₀⟩
  obtain ⟨f, hf⟩ := Finite.exists_max fun f : β → ι => w (A.submatrix f id).det
  have hNonzero : (A.submatrix f id).det ≠ 0 := w.pos_iff.mp ((w.pos hf₀).trans_le (hf f₀))
  refine ⟨⟨f, injective_of_submatrix_det_ne_zero A f hNonzero⟩, A * (A.submatrix f id)⁻¹, hNonzero, ?_,
    cramer_entry_le_one_of_max_minor w A f hf hNonzero⟩
  change A = A * (A.submatrix f id)⁻¹ * A.submatrix f id
  rw [Matrix.mul_assoc, nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr hNonzero), Matrix.mul_one]

end ArithmeticCore.V.AtlasAssembly.MatrixMinors.RelativeTangentHeightAdditivityBound
