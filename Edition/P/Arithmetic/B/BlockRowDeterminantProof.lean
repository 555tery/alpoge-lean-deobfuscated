/- Reading edition
Proves the block-matrix determinant factorization by combining row-addition invariance of
determinants with expansion along a row whose off-diagonal entries vanish.
-/

import P.Arithmetic.T.TangentBoundsPipelineStatements

namespace ArithmeticCore.TangentBounds

open Matrix

namespace BlockRowDetFormula

variable {F : Type} [Field F] {m s : ℕ}

lemma nat_add_ne_cast_add2 (b : Fin s) (i : Fin m) : Fin.natAdd m b ≠ Fin.castAdd s i := by
  intro h
  have h' := congrArg Fin.val h
  simp only [Fin.coe_natAdd, Fin.coe_castAdd] at h'
  have := i.isLt
  omega

def constraintCoeffs (k : Fin m) (c : Fin s → F) : Fin (m + s) → F :=
  Fin.addCases (fun i => if i = k then 1 else 0) c

lemma sum_constraint_smul_row (k : Fin m) (c : Fin s → F) (M : Matrix (Fin (m + s)) (Fin (m + s)) F) :
    ∑ j, constraintCoeffs k c j • M j = M (Fin.castAdd s k) + ∑ a, c a • M (Fin.natAdd m a) := by
  rw [Fin.sum_univ_add]
  simp [constraintCoeffs, ite_smul, Finset.sum_ite_eq']

lemma constraint_coeffs_cast_add_self (k : Fin m) (c : Fin s → F) : constraintCoeffs k c (Fin.castAdd s k) = 1 := by
  simp [constraintCoeffs]

lemma det_update_row_add_lower (k : Fin m) (c : Fin s → F) (M : Matrix (Fin (m + s)) (Fin (m + s)) F) :
    (M.updateRow (Fin.castAdd s k) (M (Fin.castAdd s k) + ∑ a, c a • M (Fin.natAdd m a))).det = M.det := by
  rw [← sum_constraint_smul_row, det_updateRow_sum, constraint_coeffs_cast_add_self, one_smul]

lemma det_eq_diag_mul_update_col {n : Type} [Fintype n] [DecidableEq n] (M : Matrix n n F) (i : n)
    (h : ∀ j, j ≠ i → M i j = 0) : M.det = M i i * (M.updateCol i (Pi.single i 1)).det := by
  set v : n → F := fun r => if r = i then 0 else M r i
  have hM : M.det = (M.updateCol i (Pi.single i (M i i) + v)).det := by
    congr 1
    ext r j
    by_cases hj : j = i
    · subst hj
      by_cases hr : r = j
      · subst hr; simp [v]
      · simp [v, hr, Pi.single_apply]
    · simp [updateCol_ne hj]
  have h0 : (M.updateCol i v).det = 0 := by
    refine det_eq_zero_of_row_eq_zero i fun j => ?_
    by_cases hj : j = i
    · subst hj; simp [v]
    · simp [updateCol_ne hj, h j hj]
  have hs : Pi.single i (M i i) = M i i • (Pi.single i 1 : n → F) := by
    ext r; by_cases hr : r = i <;> simp [Pi.single_apply, hr]
  rw [hM, det_updateCol_add, h0, add_zero, hs, det_updateCol_smul]

end BlockRowDetFormula

open BlockRowDetFormula in
theorem block_row_det_formula : BlockRowDetFormula := by
  intro F _ m s k d M c hd hAction4
  set replaceActivityBit := Fin.castAdd s k
  set M' := M.updateRow replaceActivityBit (M replaceActivityBit + ∑ a, c a • M (Fin.natAdd m a))
  have hcol : ∀ i ≠ k, ∀ r, M' r (Fin.castAdd s i) = if r = Fin.castAdd s i then d i else 0 := by
    intro i hi r
    by_cases hr : r = replaceActivityBit
    · subst hr
      have hNonzero : replaceActivityBit ≠ Fin.castAdd s i := fun h => hi (Fin.castAdd_injective _ _ h).symm
      simp only [M', updateRow_self, Pi.add_apply, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, hd i hi, hNonzero,
        if_false]
      simp [nat_add_ne_cast_add2]
    · simp [M', updateRow_ne hr, hd i hi]
  have hOffDiag2 : ∀ j, j ≠ replaceActivityBit → M' replaceActivityBit j = 0 := by
    intro j hj
    refine Fin.addCases (fun i hi => ?_) (fun b _ => ?_) j hj
    · have hik : i ≠ k := fun h => hi (by rw [h])
      rw [hcol i hik, if_neg hi.symm]
    · simpa [M', Finset.sum_apply] using hAction4 b
  have hKLe : M' replaceActivityBit replaceActivityBit = M replaceActivityBit replaceActivityBit + ∑ a,
      c a * M (Fin.natAdd m a) replaceActivityBit := by
    simp [M', Finset.sum_apply]
  rw [← det_update_row_add_lower k c M, det_eq_diag_mul_update_col M' replaceActivityBit hOffDiag2, hKLe]
  set M'' := M'.updateCol replaceActivityBit (Pi.single replaceActivityBit 1)
  rw [← det_submatrix_equiv_self finSumFinEquiv M'', ← fromBlocks_toBlocks (M''.submatrix _ _)]
  have h21 : (M''.submatrix finSumFinEquiv finSumFinEquiv).toBlocks₂₁ = 0 := by
    ext b i
    by_cases hi : i = k
    · subst hi; simp [M'', toBlocks₂₁, replaceActivityBit, Pi.single_apply, nat_add_ne_cast_add2]
    · have hNonzero : Fin.castAdd s i ≠ replaceActivityBit := fun h => hi (Fin.castAdd_injective _ _ h)
      simp [M'', toBlocks₂₁, updateCol_ne hNonzero, hcol i hi, nat_add_ne_cast_add2]
  have hEleven : (M''.submatrix finSumFinEquiv finSumFinEquiv).toBlocks₁₁ =
      diagonal fun i => if i = k then 1 else d i := by
    ext r i
    by_cases hi : i = k
    · subst hi; by_cases hr : r = i <;> simp [M'', toBlocks₁₁, replaceActivityBit, Pi.single_apply, hr, diagonal_apply]
    · have hNonzero : Fin.castAdd s i ≠ replaceActivityBit := fun h => hi (Fin.castAdd_injective _ _ h)
      by_cases hr : r = i
      · subst hr; simp [M'', toBlocks₁₁, updateCol_ne hNonzero, hcol r hi, diagonal_apply, hi]
      · simp [M'', toBlocks₁₁, updateCol_ne hNonzero, hcol i hi, diagonal_apply, hr]
  have hPowTwentyTwo : (M''.submatrix finSumFinEquiv finSumFinEquiv).toBlocks₂₂ = M.submatrix (Fin.natAdd m) (Fin.natAdd m) := by
    ext a b
    have hb : Fin.natAdd m b ≠ replaceActivityBit := nat_add_ne_cast_add2 _ _
    have ha : Fin.natAdd m a ≠ replaceActivityBit := nat_add_ne_cast_add2 _ _
    simp [M'', M', toBlocks₂₂, updateCol_ne hb, updateRow_ne ha]
  rw [h21, det_fromBlocks_zero₂₁, hEleven, hPowTwentyTwo, det_diagonal,
    ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ k), if_pos rfl, one_mul,
    Finset.prod_congr rfl fun i hi => if_neg (Finset.ne_of_mem_erase hi)]
  ring

end ArithmeticCore.TangentBounds
