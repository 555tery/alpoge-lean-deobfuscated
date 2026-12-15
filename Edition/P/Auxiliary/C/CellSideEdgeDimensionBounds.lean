/- Reading edition
Expands universal quantification over the four cell sides and proves explicit
edge-dimension bounds for the full diagonal indicator and any integral tensor on cell
sides.
-/

module

public import P.Auxiliary.E.EdgeDiagonalLocalFactorizations
public import P.Auxiliary.W.WeightedGridEdgePlacementInThePlane

@[expose] public section

open Finset

namespace AuxiliaryTheory

namespace TensorWordExpansion

variable {Y : Type} [Fintype Y] [DecidableEq Y]

theorem forall_cellSide_iff {p : CellSide → Prop} : (∀ l, p l) ↔ p (orderedCellSides 0) ∧ p (orderedCellSides 1) ∧
    p (orderedCellSides 2) ∧ p (orderedCellSides 3) := by
  simp only [orderedCellSides, Prod.forall, Fin.forall_fin_two, Bool.forall_bool]
  tauto

theorem edgeDimensionBound_diagonalIndicator : EdgeDimensionBound pairedCellSide (diagonalIndicator (A :=
    Y) univ) fun i => Fintype.card Y ^ ![1, 1, 1, 0] i := by
  have h : IntRestricts (diagonalIndicator (A := Y) univ) (edgeDiagonal (fun i : Fin 3 => pairedCellSide i.castSucc) fun _ => Y) := by
    refine IntRestricts.sub' (fun _ a _ => a) fun z => ?_
    suffices h : (∀ l ∈ univ, ∀ l' ∈ univ, z l = z l') ↔
        ∀ i : Fin 3, z (pairedCellSide i.castSucc false) = z (pairedCellSide i.castSucc true) by
      simp only [diagonalIndicator, edgeDiagonal, h]
      congr
    refine ⟨fun h e => h _ (mem_univ _) _ (mem_univ _), fun h => ?_⟩
    have h0 : z (orderedCellSides 0) = z (orderedCellSides 1) := h 0
    have h1 : z (orderedCellSides 2) = z (orderedCellSides 3) := h 1
    have h2 : z (orderedCellSides 0) = z (orderedCellSides 3) := h 2
    have h3 : ∀ l, z l = z (orderedCellSides 0) := forall_cellSide_iff.2 ⟨rfl, h0.symm, h1.trans h2.symm, h2.symm⟩
    exact fun l _ l' _ => (h3 l).trans (h3 l').symm
  refine h.trans (edge_diagonal_of_fiber_card_prod_le Fin.castSucc fun e => ?_)
  rw [prod_const, Fintype.card_fin]
  exact (congrArg _ (by revert e; decide)).le

theorem edgeDimensionBound_of_integral [Nonempty Y] {T : (CellSide → Y) → ℚ} (hT : Integral T) :
    EdgeDimensionBound pairedCellSide T fun i => Fintype.card Y ^ ![1, 1, 2, 0] i := by
  choose t ht using hT
  have h : IntRestricts T (edgeDiagonal (fun i : Fin 4 => pairedCellSide (![0, 1, 2, 2] i)) fun _ => Y) := by
    refine IntRestricts.of_local_indexed_factors orderedCellSides (fun v x y =>
      ![t fun l => if l.2 then (if l.1 = 0 then y 2 else y 3) else if l.1 = 0 then x else y 0,
        if y 0 = x then 1 else 0, if y 1 = x then 1 else 0, if y 2 = y 1 ∧ y 3 = x then 1 else 0] v)
      (fun v x y y' hy => ?_) fun z => ?_
    · fin_cases v
      · simp [hy 0 false rfl, hy 2 false rfl, hy 3 false rfl]
      · simp [hy 0 true rfl]
      · simp [hy 1 false rfl]
      · simp [hy 1 true rfl, hy 2 true rfl, hy 3 true rfl]
    · rw [Fintype.sum_eq_single ![z (orderedCellSides 1), z (orderedCellSides 2), z (orderedCellSides 2), z (orderedCellSides 3)], ht]
      · simp only [Fin.prod_univ_four]
        simp only [Matrix.cons_val, and_self, ite_true, Int.cast_one, mul_one]
        exact congrArg (fun w => (t w : ℚ)) (funext (forall_cellSide_iff.2 ⟨rfl, rfl, rfl, rfl⟩))
      · intro y hy
        by_contra h0
        simp only [Fin.prod_univ_four, Matrix.cons_val, Int.cast_ite, Int.cast_one, Int.cast_zero, mul_ite, mul_one,
          mul_zero, ite_eq_right_iff, Classical.not_imp] at h0
        obtain ⟨⟨h2, h3⟩, h1, h0, -⟩ := h0
        refine hy (funext fun i => ?_)
        fin_cases i
        exacts [h0, h1, h2.trans h1, h3]
  refine h.trans (edge_diagonal_of_fiber_card_prod_le _ fun e => ?_)
  rw [prod_const, Fintype.card_fin]
  exact (congrArg _ (by revert e; decide)).le

end TensorWordExpansion

end AuxiliaryTheory
