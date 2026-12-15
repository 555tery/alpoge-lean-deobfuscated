/- Reading edition
Proves that every block-respecting matrix over a field factors as block-respecting
unimodular matrices over a valuation subring around a diagonal matrix, by row elimination
with a valuation-maximal pivot.
-/

import P.Varieties.A.AdelicSlopesAndInvariants
set_option autoImplicit false

open Matrix
namespace ProjectiveVarieties2.K

namespace ValuationMatrix
variable {K ι Λ R : Type} [Field K] [CommRing R] [Fintype ι] [DecidableEq ι] {O : ValuationSubring K} {κ : ι → Λ}

omit [DecidableEq ι] in
theorem mul33 {a b : Matrix ι ι R} (p : IsBlockDiagonal κ a) (q : IsBlockDiagonal κ b) : IsBlockDiagonal κ (a * b) := fun i j h => Finset.sum_eq_zero fun l _ => by
  by_cases e : κ i = κ l
  · exact mul_eq_zero_of_right _ (q l j (e ▸ h))
  · exact mul_eq_zero_of_left (p i l e) _
omit [Fintype ι] in
theorem isBlockDiagonal_one : IsBlockDiagonal κ (1 : Matrix ι ι R) := fun _ _ h => one_apply_ne fun e => h (congrArg κ e)

theorem pivot_column_elimination (i₀ : ι) (x : ι → R) (M : Matrix ι ι R) (i j : ι) :
    ((1 : Matrix ι ι R).updateCol i₀ x * M) i j = x i * M i₀ j + if i = i₀ then 0 else M i j := by
  rw [mul_apply, ← Finset.add_sum_erase _ _ (Finset.mem_univ i₀), updateCol_self,
    Finset.sum_congr rfl fun l m => by rw [updateCol_ne (Finset.ne_of_mem_erase m), one_apply, ite_mul, one_mul, zero_mul]]
  simp

variable (O κ) in
def Q (g : Matrix ι ι K) : Prop := ∃ (k k' : Matrix ι ι O) (c : ι → K), IsBlockDiagonal κ k ∧ IsBlockDiagonal κ k' ∧ IsUnit k.det ∧ IsUnit k'.det ∧
  g = k.map O.subtype * diagonal c * k'.map O.subtype

theorem Q.mul {g : Matrix ι ι K} (h : Q O κ g) {a : Matrix ι ι O} (p : IsBlockDiagonal κ a) (u : IsUnit a.det) : Q O κ (a.map O.subtype * g) := by
  obtain ⟨k, k', c, b, b', v, v', rfl⟩ := h
  exact ⟨a * k, k', c, mul33 p b, b', by rw [det_mul]; exact u.mul v, v', by simp only [Matrix.map_mul, mul_assoc]⟩
theorem Q.translateWitt {g : Matrix ι ι K} (h : Q O κ gᵀ) : Q O κ g := by
  obtain ⟨k, k', c, b, b', v, v', e⟩ := h
  refine ⟨k'ᵀ, kᵀ, c, fun i j n => b' j i n.symm, fun i j n => b j i n.symm, by rwa [det_transpose], by rwa [det_transpose], ?_⟩
  rw [← transpose_transpose g, e, transpose_mul, transpose_mul, diagonal_transpose, transpose_map, transpose_map, mul_assoc]

theorem Q.pivot_column_elimination {g : Matrix ι ι K} (b : IsBlockDiagonal κ g) {i₀ : ι} (z : g i₀ i₀ ≠ 0) (l : ∀ i, O.valuation (g i i₀) ≤ O.valuation (g i₀ i₀))
    (h : Q O κ (of fun i j => if i = i₀ then g i j else g i j - g i i₀ / g i₀ i₀ * g i₀ j)) : Q O κ g := by
  have m : ∀ i, g i i₀ / g i₀ i₀ ∈ O := fun i => by
    rw [← O.valuation_le_one_iff, map_div₀, div_le_one₀ (O.valuation.pos_iff.2 z)]; exact l i
  have := h.mul (a := (1 : Matrix ι ι O).updateCol i₀ fun i => ⟨_, m i⟩) (fun i j n => by
    rw [updateCol_apply]
    split_ifs with e
    · exact Subtype.ext (by simp [b i i₀ (e ▸ n)])
    · exact isBlockDiagonal_one i j n) (by
    rw [← cramer_apply, cramer_one]
    exact isUnit_iff_exists_inv.2 ⟨1, Subtype.ext (by simp [z])⟩)
  convert this
  ext i j
  rw [map_updateCol, Matrix.map_one _ (map_zero _) (map_one _), ValuationMatrix.pivot_column_elimination]
  by_cases e : i = i₀
  · simp [e, z]
  · simp [e]

theorem of_offdiag_zero_outside (S : Finset ι) : ∀ g : Matrix ι ι K, IsBlockDiagonal κ g → (∀ i j, i ≠ j → i ∉ S ∨ j ∉ S → g i j = 0) → Q O κ g := by
  induction S using Finset.strongInduction with
  | H S ih =>
  have hMatrixAux8 : ∀ g : Matrix ι ι K, IsBlockDiagonal κ g → (∀ i j, i ≠ j → i ∉ S ∨ j ∉ S → g i j = 0) → ∀ i₀ ∈ S, g i₀ i₀ ≠ 0 →
      (∀ i ∈ S, ∀ j ∈ S, O.valuation (g i j) ≤ O.valuation (g i₀ i₀)) → Q O κ g := fun g b o i₀ m z l => by
    have x : ∀ i j, κ i ≠ κ j → g i i₀ / g i₀ i₀ * g i₀ j = 0 := fun i j n => by
      by_cases e : κ i = κ i₀
      · rw [b i₀ j (e ▸ n), mul_zero]
      · rw [b i i₀ e, zero_div, zero_mul]
    refine Q.pivot_column_elimination b z (fun i => ?_) (Q.translateWitt (Q.pivot_column_elimination (i₀ := i₀) (fun i j n => ?_) (by simpa using z) (fun j => ?_)
      (ih _ (Finset.erase_ssubset m) _ (fun i j n => ?_) fun i j n c => ?_)))
    · by_cases e : i ∈ S
      · exact l i e i₀ m
      · rw [o i i₀ (fun t => e (t ▸ m)) (.inl e), map_zero]; exact zero_le
    · simp [b j i n.symm, x j i n.symm]
    · by_cases e : j ∈ S
      · simpa using l i₀ m j e
      · simp [o i₀ j (fun t => e (t ▸ m)) (.inr e)]
    · by_cases e : i = i₀
      · subst e
        simp [b j i n.symm]
      · by_cases e' : j = i₀
        · simp [e, e', z]
        · simp [e, e', z, b j i n.symm, x j i n.symm]
    · by_cases e : i = i₀
      · subst e
        simp [n.symm, z]
      · by_cases e' : j = i₀
        · simp [e, e', z]
        · rcases c with c | c
          · have c' : i ∉ S := fun t => c (Finset.mem_erase.2 ⟨e, t⟩)
            simp [e, e', o j i n.symm (.inr c'), o i₀ i (Ne.symm e) (.inr c')]
          · have c' : j ∉ S := fun t => c (Finset.mem_erase.2 ⟨e', t⟩)
            simp [e, e', o j i n.symm (.inl c'), o j i₀ e' (.inl c')]
  intro g b o
  by_cases z : ∀ i ∈ S, ∀ j ∈ S, g i j = 0
  · refine ⟨1, 1, fun i => g i i, isBlockDiagonal_one, isBlockDiagonal_one, by simp, by simp, ?_⟩
    rw [Matrix.map_one _ (map_zero _) (map_one _), one_mul, mul_one]
    ext i j
    by_cases e : i = j
    · rw [e, diagonal_apply_eq]
    · rw [diagonal_apply_ne _ e]
      by_contra n
      exact n (z i (by_contra fun c => n (o i j e (.inl c))) j (by_contra fun c => n (o i j e (.inr c))))
  push Not at z
  obtain ⟨i, m768693, j, hjMem11, n⟩ := z
  obtain ⟨⟨a, c⟩, m, l⟩ := (S ×ˢ S).exists_max_image (fun t => O.valuation (g t.1 t.2)) ⟨(i, j), Finset.mk_mem_product m768693 hjMem11⟩
  obtain ⟨hMeasA2, hMem8⟩ := Finset.mem_product.1 m
  have z : g a c ≠ 0 := O.valuation.pos_iff.1 ((O.valuation.pos_iff.2 n).trans_le (l (i, j) (Finset.mk_mem_product m768693 hjMem11)))
  have k : κ a = κ c := by_contra fun n => z (b a c n)
  have k' : ∀ i, κ (Equiv.swap a c i) = κ i := Equiv.apply_swap_eq_self k
  have s' : ∀ i, (Equiv.swap a c i ∈ S) = (i ∈ S) := Equiv.apply_swap_eq_self (v := (· ∈ S)) (propext (iff_of_true hMeasA2 hMem8))
  have fx : ∀ i ∉ S, Equiv.swap a c i = i := fun i h => Equiv.swap_apply_of_ne_of_ne (fun t => h (t ▸ hMeasA2)) fun t => h (t ▸ hMem8)
  have := (hMatrixAux8 (g.submatrix (Equiv.swap a c) id) (fun i j n => b _ j (by rwa [k'])) (fun i j n c => o _ j (fun t => n (c.elim
    (fun c => (fx i c).symm.trans t) fun c => (Equiv.swap a _).injective (t.trans (fx j c).symm))) (by rwa [s'])) c hMem8 (by simpa using z) fun i m768693 j hjMem11 => by
      simpa using l (Equiv.swap a c i, j) (Finset.mk_mem_product (by rwa [s']) hjMem11)).mul (a := (1 : Matrix ι ι O).submatrix (Equiv.swap a c) id)
    (fun i j n => isBlockDiagonal_one (κ := κ) _ j (by rwa [k'])) (by
      rw [det_permute, det_one, mul_one]
      exact (Units.isUnit _).map (Int.castRingHom O))
  convert this
  ext i j
  simp [mul_apply, one_apply, apply_ite]

end ValuationMatrix

theorem block_smith_form : BlockSmithDecomposition := fun _ _ _ _ _ _ _ _ g b =>
  ValuationMatrix.of_offdiag_zero_outside Finset.univ g b fun i j _ c => c.elim (absurd (Finset.mem_univ i)) (absurd (Finset.mem_univ j))

end ProjectiveVarieties2.K
