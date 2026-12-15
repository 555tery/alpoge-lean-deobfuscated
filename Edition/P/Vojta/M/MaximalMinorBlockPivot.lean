/- Reading edition
Uses maximal minors and determinant ratios to bound normalized matrix entries and
construct block transformations with controlled determinants.
-/

module
public import P.Vojta.R.RationalPlacesVolumeExcessReduction
public import P.Vojta.D.DeterminantVolumeAndDerivationAlgebra

@[expose] public section

noncomputable section
namespace ArithmeticCore.V.AbcCriteria.stages2.BlockPivot
open Matrix Module

theorem abs_minor_le_volume {F ι κ : Type} [Field F] [Fintype ι] [Fintype κ] [DecidableEq κ]
    (w : AbsoluteValue F ℝ) (X : Matrix ι κ F) (f : κ → ι) : w (X.submatrix f id).det ≤ determinantValue w X :=
  le_ciSup (f := fun f : κ → ι => w (Matrix.of fun b a => X (f b) a).det) (Set.finite_range _).bddAbove f

theorem exists_nonzero_minor_of_volume_pos {F ι κ : Type} [Field F] [Fintype ι] [Fintype κ]
    [DecidableEq κ] (w : AbsoluteValue F ℝ) (X : Matrix ι κ F) (h : 0 < determinantValue w X) :
    ∃ f : κ → ι, (X.submatrix f id).det ≠ 0 := by
  by_contra hc
  push Not at hc
  have h0 : determinantValue w X = 0 := by
    have hf : ∀ f : κ → ι, w (Matrix.of fun b a => X (f b) a).det = 0 := fun f => by
      rw [show (Matrix.of fun b a => X (f b) a) = X.submatrix f id from rfl, hc f, map_zero]
    simp only [determinantValue, hf, Real.iSup_const_zero]
  linarith

theorem exists_det_submatrix_ne_zero_of_mul_vec2 {F ι μ : Type} [Field F] [Fintype ι] [Fintype μ] [DecidableEq μ]
    (X : Matrix ι μ F) (hX : ∀ x, X *ᵥ x = 0 → x = 0) : ∃ f : μ → ι, (X.submatrix f id).det ≠ 0 := by
  have hinj : Function.Injective X.mulVecLin :=
    (injective_iff_map_eq_zero X.mulVecLin).mpr fun x hx => hX x hx
  have hrank : finrank F (Submodule.span F (Set.range X.row)) = finrank F (μ → F) := by
    rw [← rank_eq_finrank_span_row, Matrix.rank, LinearMap.finrank_range_of_inj hinj]
  have htop : Submodule.span F (Set.range X.row) = ⊤ := Submodule.eq_top_of_finrank_eq hrank
  obtain ⟨κ', a, -, hSpan, hli⟩ := exists_linearIndependent' F X.row
  let b : Basis κ' F (μ → F) := Basis.mk hli (hSpan.trans htop).ge
  let e : κ' ≃ μ := b.indexEquiv (Pi.basisFun F μ)
  refine ⟨a ∘ e.symm, ?_⟩
  have hLinIndep : LinearIndependent F fun i => (X.submatrix (a ∘ e.symm) id) i := hli.comp e.symm e.symm.injective
  exact ((Matrix.isUnit_iff_isUnit_det _).mp (Matrix.linearIndependent_rows_iff_isUnit.mp hLinIndep)).ne_zero

theorem mul_inv_apply_eq_det_update_row_div {F ι κ : Type} [Field F] [Fintype κ] [DecidableEq κ] (X : Matrix ι κ F)
    (M : Matrix κ κ F) (α : ι) (a : κ) : (X * M⁻¹) α a = (M.updateRow a (X α)).det / M.det := by
  have h1 : (X * M.adjugate) α a = (M.updateRow a (X α)).det := by
    rw [← cramer_transpose_apply, cramer_eq_adjugate_mulVec, ← adjugate_transpose, mulVec_transpose]
    rfl
  rw [Matrix.inv_def, Ring.inverse_eq_inv', Matrix.mul_smul, Matrix.smul_apply, smul_eq_mul, h1,
    div_eq_inv_mul]

theorem mul_inv_max_minor_apply_le_one {F ι κ : Type} [Field F] [Fintype κ] [DecidableEq κ]
    (w : AbsoluteValue F ℝ) (X : Matrix ι κ F) (f : κ → ι)
    (hmax : ∀ g : κ → ι, w (X.submatrix g id).det ≤ w (X.submatrix f id).det)
    (hNonzero : (X.submatrix f id).det ≠ 0) (α : ι) (a : κ) : w ((X * (X.submatrix f id)⁻¹) α a) ≤ 1 := by
  have hInd2 : (X.submatrix f id).updateRow a (X α) = X.submatrix (Function.update f a α) id := by
    ext i j
    simp only [updateRow_apply, submatrix_apply, Function.update_apply, id_eq]
    split_ifs <;> rfl
  rw [mul_inv_apply_eq_det_update_row_div, map_div₀, hInd2, div_le_one (w.pos hNonzero)]
  exact hmax _

theorem submatrix_rows_mul2 {F ι κ μ ν : Type} [Field F] [Fintype κ] (X : Matrix ι κ F) (Y : Matrix κ μ F)
    (f : ν → ι) : (X * Y).submatrix f id = X.submatrix f id * Y := by
  ext i j
  rfl

theorem submatrix_rows_from_cols {F ι κ μ ν : Type} (X : Matrix ι κ F) (Y : Matrix ι μ F) (f : ν → ι) :
    (fromCols X Y).submatrix f id = fromCols (X.submatrix f id) (Y.submatrix f id) := by
  ext i (j | j) <;> rfl

def rowSelectionMatrix (F : Type) {ι ν : Type} [Field F] [DecidableEq ι] (f : ν → ι) : Matrix ν ι F :=
  Matrix.of fun i α => if α = f i then 1 else 0

theorem row_selection_matrix_mul {F ι κ ν : Type} [Field F] [Fintype ι] [DecidableEq ι] (f : ν → ι)
    (Y : Matrix ι κ F) : rowSelectionMatrix F f * Y = Y.submatrix f id := by
  ext i j
  simp [rowSelectionMatrix, Matrix.mul_apply, ite_mul]

end ArithmeticCore.V.AbcCriteria.stages2.BlockPivot

namespace ArithmeticCore.V.AbcCriteria.stages2
open Matrix Module ArithmeticCore.V.AbcCriteria.stages2.BlockPivot

theorem exists_bounded_block_pivot : PivotNormalization := by
  intro ι κ μ _ _ _ _ _
  refine ⟨Fintype.card κ + 1, ?_⟩
  intro F _ w A hvol
  classical
  let subA : Matrix ι κ F := Matrix.of fun α a => A α (.inl a)
  let rightBlock : Matrix ι μ F := Matrix.of fun α b => A α (.inr b)
  have hX : Matrix.of A = fromCols subA rightBlock := by ext α (a | b) <;> rfl
  obtain ⟨g, hg⟩ := exists_nonzero_minor_of_volume_pos w (Matrix.of A) hvol
  have hA : ∀ x, Matrix.of A *ᵥ x = 0 → x = 0 := fun x hx =>
    eq_zero_of_mulVec_eq_zero hg (by ext i; exact congrFun hx (g i))
  have hκ : ∀ y, subA *ᵥ y = 0 → y = 0 := fun y hy => by
    have h0 := hA (Sum.elim y 0) (by rw [hX, fromCols_mulVec_sumElim, hy, mulVec_zero, add_zero])
    funext a
    exact congrFun h0 (.inl a)
  obtain ⟨hAtZero3, hfNeZero2⟩ := exists_det_submatrix_ne_zero_of_mul_vec2 subA hκ
  have : Nonempty (κ → ι) := ⟨hAtZero3⟩
  obtain ⟨f1, hf1⟩ := Finite.exists_max fun f : κ → ι => w (subA.submatrix f id).det
  have hM1 : (subA.submatrix f1 id).det ≠ 0 := w.pos_iff.mp ((w.pos hfNeZero2).trans_le (hf1 hAtZero3))
  set P := (subA.submatrix f1 id)⁻¹ with hPEq
  have hP : ∀ α a, w ((subA * P) α a) ≤ 1 := mul_inv_max_minor_apply_le_one w subA f1 hf1 hM1
  have hI1 : (subA * P).submatrix f1 id = 1 := by
    rw [submatrix_rows_mul2, mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr hM1)]
  set C := rightBlock.submatrix f1 id with hSum14
  set B := rightBlock - subA * P * C with hBDef
  have hB : ∀ x, B *ᵥ x = 0 → x = 0 := fun x hx => by
    have h0 := hA (Sum.elim (-((P * C) *ᵥ x)) x) (by
      rw [hX, fromCols_mulVec_sumElim, mulVec_neg, mulVec_mulVec, neg_add_eq_sub, ← Matrix.mul_assoc,
        ← sub_mulVec]
      exact hx)
    funext b
    exact congrFun h0 (.inr b)
  have hB1 : B.submatrix f1 id = 0 := by
    have hsplit : B.submatrix f1 id = C - (subA * P).submatrix f1 id * C := by
      ext i j
      rfl
    rw [hsplit, hI1, Matrix.one_mul, sub_self]
  obtain ⟨hCalc, hf2'⟩ := exists_det_submatrix_ne_zero_of_mul_vec2 B hB
  have : Nonempty (μ → ι) := ⟨hCalc⟩
  obtain ⟨f2, hf2⟩ := Finite.exists_max fun f : μ → ι => w (B.submatrix f id).det
  have hM2 : (B.submatrix f2 id).det ≠ 0 := w.pos_iff.mp ((w.pos hf2').trans_le (hf2 hCalc))
  set R := (B.submatrix f2 id)⁻¹ with hRDef
  have hR : ∀ α b, w ((B * R) α b) ≤ 1 := mul_inv_max_minor_apply_le_one w B f2 hf2 hM2
  have hI2 : (B * R).submatrix f2 id = 1 := by
    rw [submatrix_rows_mul2, mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr hM2)]
  have hOneLeZ : (B * R).submatrix f1 id = 0 := by rw [submatrix_rows_mul2, hB1, Matrix.zero_mul]
  have hU : Matrix.of A * fromBlocks P (-(P * C * R)) 0 R = fromCols (subA * P) (B * R) := by
    rw [hX, fromCols_mul_fromBlocks, Matrix.mul_zero, add_zero, hBDef, Matrix.sub_mul, Matrix.mul_neg,
      Matrix.mul_assoc (subA * P) C R, Matrix.mul_assoc subA P (C * R), Matrix.mul_assoc P C R]
    abel_nf
  let c : Matrix μ ι F := rowSelectionMatrix F f2 - (subA * P).submatrix f2 id * rowSelectionMatrix F f1
  refine ⟨P, -(P * C * R), R, c, ?_, ?_, ?_, ?_, ?_⟩
  · intro α a
    rw [hU]
    rcases a with a | b
    · exact hP α a
    · exact hR α b
  · intro b α
    have hRep : ∀ (ν : Type) (f : ν → ι) i, w (rowSelectionMatrix F f i α) ≤ 1 := fun ν f i => by
      simp only [rowSelectionMatrix, Matrix.of_apply]
      split_ifs <;> simp
    have ht : ∀ a, w ((subA * P) (f2 b) a * rowSelectionMatrix F f1 a α) ≤ 1 := fun a => by
      rw [map_mul]
      exact (mul_le_mul (hP _ _) (hRep _ _ _) (w.nonneg _) zero_le_one).trans (le_of_eq (one_mul 1))
    have hc : c b α = rowSelectionMatrix F f2 b α - ∑ a, (subA * P) (f2 b) a * rowSelectionMatrix F f1 a α := by
      simp only [c, Matrix.sub_apply, Matrix.mul_apply, submatrix_apply, id_eq]
    rw [hc, sub_eq_add_neg]
    unfold archimedeanFactor2
    split_ifs with hna
    · refine (hna _ _).trans (max_le (hRep _ _ _) ?_)
      rw [w.map_neg]
      rcases (Finset.univ : Finset κ).eq_empty_or_nonempty with h | h
      · simp [h]
      · exact (hna.apply_sum_le_sup h).trans (Finset.sup'_le h _ fun a _ => ht a)
    · refine (w.add_le _ _).trans ?_
      rw [w.map_neg]
      have hs : w (∑ a, (subA * P) (f2 b) a * rowSelectionMatrix F f1 a α) ≤ Fintype.card κ :=
        (w.sum_le _ _).trans ((Finset.sum_le_sum fun a _ => ht a).trans (by simp))
      linarith [hRep _ f2 b]
  · rw [hU, Matrix.sub_mul, Matrix.mul_assoc, row_selection_matrix_mul, row_selection_matrix_mul, submatrix_rows_from_cols,
      submatrix_rows_from_cols, hI1, hOneLeZ, hI2, mul_fromCols, Matrix.mul_one, Matrix.mul_zero]
    ext b (a | a) <;> simp
  · have hWitness := abs_minor_le_volume w subA f1
    have hpos := w.pos hM1
    rw [hPEq, det_nonsing_inv, Ring.inverse_eq_inv', map_inv₀, ← div_eq_mul_inv, one_le_div hpos]
    exact hWitness
  · have hUniform2 : (Matrix.of A).submatrix (Sum.elim f1 f2) id * fromBlocks P (-(P * C * R)) 0 R =
        fromBlocks 1 0 ((subA * P).submatrix f2 id) 1 := by
      rw [← submatrix_rows_mul2, hU, ← hI1, ← hOneLeZ, ← hI2]
      ext (i | i) (j | j) <;> rfl
    have hDetAux4 := congrArg (fun M => w M.det) hUniform2
    simp only [det_mul, det_fromBlocks_zero₂₁, det_fromBlocks_zero₁₂, det_one, mul_one, map_mul, map_one]
      at hDetAux4
    have hWitness : w ((Matrix.of A).submatrix (Sum.elim f1 f2) id).det ≤ determinantValue w A :=
      abs_minor_le_volume w (Matrix.of A) _
    rw [← hDetAux4]
    exact mul_le_mul_of_nonneg_right hWitness (mul_nonneg (w.nonneg _) (w.nonneg _))

end ArithmeticCore.V.AbcCriteria.stages2
