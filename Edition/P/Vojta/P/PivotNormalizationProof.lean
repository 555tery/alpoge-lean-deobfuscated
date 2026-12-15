/- Reading edition
Proves the pivot normalization statement by applying an explicit block-triangular
normalization with entry bound depending on the column count and showing that bound is
dominated by the lifted growth function.
-/

module
public import P.Vojta.E.ExplicitIntermediateStatements
public import P.Vojta.M.MaximalMinorBlockPivot

@[expose] public section

noncomputable section
namespace ArithmeticCore.V.Main7.stages2
open Matrix Module ArithmeticCore.V.Vojta ArithmeticCore.V.AbcCriteria ArithmeticCore.V.AbcCriteria.stages2.BlockPivot

private theorem pivot_normalization_explicit (ι κ μ : Type) [Fintype ι] [Fintype κ] [Fintype μ] [DecidableEq κ]
    [DecidableEq μ] (F : Type) [Field F] (w : AbsoluteValue F ℝ) (A : ι → κ ⊕ μ → F)
    (hvol : 0 < determinantValue w A) :
    ∃ (P : Matrix κ κ F) (Q : Matrix κ μ F) (R : Matrix μ μ F) (c : Matrix μ ι F),
      (∀ α a, w ((Matrix.of A * Matrix.fromBlocks P Q 0 R) α a) ≤ 1) ∧
      (∀ b α, w (c b α) ≤ archimedeanFactor2 w ((Fintype.card κ : ℝ) + 1)) ∧
      c * (Matrix.of A * Matrix.fromBlocks P Q 0 R) = Matrix.fromCols 0 1 ∧
      1 ≤ determinantValue w (fun α => A α ∘ .inl) * w P.det ∧ 1 ≤ determinantValue w A * (w P.det * w R.det) := by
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

private theorem componentEntropy_mono {F : Type} [Field F] (w : AbsoluteValue F ℝ) {N N' : ℝ} (h : N ≤ N') :
    archimedeanFactor2 w N ≤ archimedeanFactor2 w N' := by
  unfold archimedeanFactor2
  split_ifs
  · exact le_rfl
  · exact h

private theorem succ_le_lift {G G' : ℕ → ℕ} (hL : Lift G G') (b : ℕ) : b + 1 ≤ G' b := by
  have hG : ∀ x, x + 2 ≤ G x := fun x => (Nat.le_self_pow (by omega) (x + 2)).trans (hL.1.2 x)
  have CanMatch : ∀ n, b ≤ G^[n] b := by
    intro n
    induction n with
    | zero => exact le_rfl
    | succ n ih =>
      rw [Function.iterate_succ_apply']
      have := hG (G^[n] b)
      omega
  have hIterate2 : G^[99] b = G (G^[98] b) := Function.iterate_succ_apply' G 98 b
  have := hG (G^[98] b)
  have := CanMatch 98
  have := hL.2 b
  omega

theorem pivot_normalization_holds : PivotNormalizationStatement := by
  intro G G' hL ι κ μ _ _ _ _ _ F _ w A hvol
  obtain ⟨P, Q, R, c, h1, h2, h3, h4, h5⟩ := pivot_normalization_explicit ι κ μ F w A hvol
  refine ⟨P, Q, R, c, h1, fun b α => (h2 b α).trans (componentEntropy_mono w ?_), h3, h4, h5⟩
  have := succ_le_lift hL (Fintype.card ι + Fintype.card κ + Fintype.card μ)
  have hk : Fintype.card κ + 1 ≤ G' (Fintype.card ι + Fintype.card κ + Fintype.card μ) := by omega
  exact_mod_cast hk

end ArithmeticCore.V.Main7.stages2
