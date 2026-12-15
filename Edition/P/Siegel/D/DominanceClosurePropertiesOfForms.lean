/- Reading edition
Proves that the dominance relation between quadratic forms and weight vectors is monotone
in its constant and stable under Kronecker products and block diagonal sums, via positive
semidefiniteness of diagonal shifts.
-/

import Mathlib
import P.Siegel.R.ReducedSiegelGeometryAndProjectionBounds
set_option autoImplicit false

namespace Siegel2

open Matrix

private lemma diag_quadratic_form {κ : Type} [Fintype κ] [DecidableEq κ] (w m : κ → ℝ) :
    m ⬝ᵥ diagonal w *ᵥ m = ∑ i, w i * m i ^ 2 := by
  simp only [dotProduct, mulVec_diagonal]
  exact Finset.sum_congr rfl fun i _ => by ring

private lemma isHermitian_of_isSymm {κ : Type} {Q : Matrix κ κ ℝ} (h : Q.IsSymm) :
    Q.IsHermitian := by
  rw [IsHermitian, conjTranspose_eq_transpose_of_trivial]
  exact h

private lemma posSemidef_of_nonneg_form {κ : Type} [Fintype κ] {M : Matrix κ κ ℝ}
    (hM : M.IsHermitian) (h : ∀ m : κ → ℝ, 0 ≤ m ⬝ᵥ M *ᵥ m) : M.PosSemidef :=
  PosSemidef.of_dotProduct_mulVec_nonneg hM fun m => by simpa using h m

private lemma sub_diagonal_posSemidef {κ : Type} [Fintype κ] [DecidableEq κ] {c : ℝ}
    {Q : Matrix κ κ ℝ} {χ : κ → ℝ} (h : LaurentPoly c Q χ) :
    (Q - diagonal fun i => c * χ i).PosSemidef := by
  refine posSemidef_of_nonneg_form ((isHermitian_of_isSymm h.1).sub (isHermitian_diagonal _)) fun m => ?_
  rw [sub_mulVec, dotProduct_sub, diag_quadratic_form, sub_nonneg]
  calc ∑ i, c * χ i * m i ^ 2 = c * ∑ i, χ i * m i ^ 2 := by
        rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun i _ => by ring
    _ ≤ m ⬝ᵥ Q *ᵥ m := h.2.2.2 m

private lemma posSemidef_of_dominates {κ : Type} [Fintype κ] {c : ℝ} {Q : Matrix κ κ ℝ} {χ : κ → ℝ}
    (hc : 0 < c) (h : LaurentPoly c Q χ) : Q.PosSemidef := by
  refine posSemidef_of_nonneg_form (isHermitian_of_isSymm h.1) fun m => le_trans ?_ (h.2.2.2 m)
  exact mul_nonneg hc.le (Finset.sum_nonneg fun i _ => mul_nonneg (h.2.1 i).le (sq_nonneg _))

private lemma laurentPoly_mono {κ : Type} [Fintype κ] {c c' : ℝ} {Q : Matrix κ κ ℝ} {χ : κ → ℝ}
    (h : LaurentPoly c Q χ) (hle : c' ≤ c) : LaurentPoly c' Q χ := by
  obtain ⟨hs, hχ, he, hq⟩ := h
  refine ⟨hs, hχ, fun i j => le_trans ?_ (he i j), fun m => le_trans ?_ (hq m)⟩
  · exact mul_le_mul_of_nonneg_right hle (abs_nonneg _)
  · exact mul_le_mul_of_nonneg_right hle
      (Finset.sum_nonneg fun i _ => mul_nonneg (hχ i).le (sq_nonneg _))

private lemma dominates_kronecker {κ κ' : Type} [Fintype κ] [Fintype κ'] {c : ℝ} {Q : Matrix κ κ ℝ}
    {χ : κ → ℝ} {Q' : Matrix κ' κ' ℝ} {χ' : κ' → ℝ} (hc : 0 < c) (h : LaurentPoly c Q χ)
    (h' : LaurentPoly c Q' χ') :
    LaurentPoly (c ^ 2) (kroneckerMap (· * ·) Q Q') (fun p => χ p.1 * χ' p.2) := by
  classical
  refine ⟨?_, fun p => mul_pos (h.2.1 p.1) (h'.2.1 p.2), fun p q => ?_, fun m => ?_⟩
  · rw [IsSymm, ← kroneckerMap_transpose, h.1.eq, h'.1.eq]
  · rw [kroneckerMap_apply, abs_mul]
    calc c ^ 2 * (|Q p.1 q.1| * |Q' p.2 q.2|) = (c * |Q p.1 q.1|) * (c * |Q' p.2 q.2|) := by ring
      _ ≤ χ p.1 * χ' p.2 :=
        mul_le_mul (h.2.2.1 _ _) (h'.2.2.1 _ _) (mul_nonneg hc.le (abs_nonneg _)) (h.2.1 _).le
  · set D := diagonal fun i => c * χ i
    set D' := diagonal fun k => c * χ' k
    have hsplit : kroneckerMap (· * ·) Q Q' = kroneckerMap (· * ·) (Q - D) Q' +
        kroneckerMap (· * ·) D (Q' - D') + diagonal fun p => c ^ 2 * (χ p.1 * χ' p.2) := by
      ext p q
      simp only [D, D', kroneckerMap_apply, Matrix.add_apply, Matrix.sub_apply, diagonal_apply, Prod.ext_iff]
      split_ifs <;> simp_all <;> ring
    have h1 := (sub_diagonal_posSemidef h).kronecker (posSemidef_of_dominates hc h')
    have h2 := (PosSemidef.diagonal (fun i => (mul_pos hc (h.2.1 i)).le)).kronecker
      (sub_diagonal_posSemidef h')
    have hDot1Nonneg := h1.dotProduct_mulVec_nonneg m
    have hDot2Nonneg := h2.dotProduct_mulVec_nonneg m
    simp only [star_trivial] at hDot1Nonneg hDot2Nonneg
    rw [hsplit, add_mulVec, add_mulVec, dotProduct_add, dotProduct_add,
      diag_quadratic_form, Finset.mul_sum]
    have : ∑ p, c ^ 2 * (χ p.1 * χ' p.2 * m p ^ 2) = ∑ p, c ^ 2 * (χ p.1 * χ' p.2) * m p ^ 2 :=
      Finset.sum_congr rfl fun p _ => by ring
    linarith

private lemma dominates_fromBlocks {κ κ' : Type} [Fintype κ] [Fintype κ'] {c : ℝ} {Q : Matrix κ κ ℝ}
    {χ : κ → ℝ} {Q' : Matrix κ' κ' ℝ} {χ' : κ' → ℝ} (h : LaurentPoly c Q χ)
    (h' : LaurentPoly c Q' χ') : LaurentPoly c (fromBlocks Q 0 0 Q') (Sum.elim χ χ') := by
  refine ⟨?_, ?_, ?_, fun m => ?_⟩
  · rw [IsSymm, fromBlocks_transpose, h.1.eq, h'.1.eq, transpose_zero, transpose_zero]
  · rintro (i | k)
    exacts [h.2.1 i, h'.2.1 k]
  · rintro (i | k) (j | l)
    · exact h.2.2.1 i j
    · simpa using (h.2.1 i).le
    · simpa using (h'.2.1 k).le
    · exact h'.2.2.1 k l
  · have e : m ⬝ᵥ fromBlocks Q 0 0 Q' *ᵥ m =
        (m ∘ Sum.inl) ⬝ᵥ Q *ᵥ (m ∘ Sum.inl) + (m ∘ Sum.inr) ⬝ᵥ Q' *ᵥ (m ∘ Sum.inr) := by
      rw [fromBlocks_mulVec]
      simp [dotProduct, Fintype.sum_sum_type]
    rw [e, Fintype.sum_sum_type, mul_add]
    exact add_le_add (h.2.2.2 _) (h'.2.2.2 _)

theorem dominance_closure_properties : ReducedBoundProperties := by
  intro κ κ' _ _ c Q χ hc h
  exact ⟨fun _ _ hle => laurentPoly_mono h hle,
    fun Q' χ' h' => ⟨dominates_kronecker hc h h', dominates_fromBlocks h h'⟩⟩

end Siegel2
