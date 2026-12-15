/- Reading edition
Proves that valuations of coordinate, special, lifted and slot-cell expressions are
dominated by a maximal expression, which in turn is bounded by the valuation at a single
digit.
-/

import P.Arithmetic.L.LiftedRuleEstimateSpecifications

noncomputable section
namespace ArithmeticCore.E.LiftedConstraints.isWindowWeight
open AuxiliaryTheory
open AuxiliaryTheory.CoordinateModels (LatticeExpression InfiniteDepthScaling)

theorem coordinate_eval_le_max (T : ArithmeticCore.RuleSystem) (s : InfiniteDepthScaling) {𝔏 : Type} [Lattice 𝔏]
    (val : FieldInequalityAt T → 𝔏) :
    (G.InfiniteDepthScaling.CoordPolynomial T.dep s (V := CoordinateFamily T)).eval val ≤
        (G.InfiniteDepthScaling.M T.dep s (V := CoordinateFamily T)).eval val := by
  rw [G.InfiniteDepthScaling.CoordPolynomial, LatticeExpression.eval_inf]
  exact inf_le_left

theorem special_eval_le_max (T : ArithmeticCore.RuleSystem) (s : InfiniteDepthScaling) {𝔏 : Type} [Lattice 𝔏]
    (val : FieldInequalityAt T → 𝔏)
    (a : ArithmeticCore.Constraint T.ι (CoordinateFamily T)) :
    (G.InfiniteDepthScaling.S T.dep s a).eval val ≤ (G.InfiniteDepthScaling.M T.dep s (V := CoordinateFamily T)).eval val := by
  cases a <;>
  · rw [G.InfiniteDepthScaling.S, LatticeExpression.eval_sup, LatticeExpression.eval_inf]
    exact sup_le inf_le_left (coordinate_eval_le_max T s val)

theorem up_eval_le_max : liftedEvalLeM := by
  intro T s 𝔏 _ val b x
  rw [up, LatticeExpression.eval_compose]
  induction x with
  | atom a => exact special_eval_le_max T s val _
  | sup x y ih ih' => exact sup_le ih ih'
  | inf x y ih _ => exact inf_le_left.trans ih

theorem slotCell_eval_le_max (T : ArithmeticCore.RuleSystem) (s : InfiniteDepthScaling) {𝔏 : Type} [Lattice 𝔏]
    (val : FieldInequalityAt T → 𝔏)
    (β : G.SignedDigitExpansion T.dep) :
    (G.InfiniteDepthScaling.slotCell T.dep s β (V := CoordinateFamily T)).eval val ≤ val ⟨(0 : CoordinateFamily T),
        0, Pi.single β 1, 0⟩ := by
  rw [G.InfiniteDepthScaling.slotCell, LatticeExpression.eval_inf, LatticeExpression.eval_atom, LatticeExpression.eval_atom]
  exact inf_le_right

theorem max_eval_le_digit_val : evalMLeSingle := by
  intro T s 𝔏 _ val β
  have hβ : β ∈ (Finset.univ : Finset (G.SignedDigitExpansion T.dep)).toList := Finset.mem_toList.2 (Finset.mem_univ β)
  unfold G.InfiniteDepthScaling.M
  split
  · next h =>
    rw [h] at hβ
    exact absurd hβ List.not_mem_nil
  · next β₀ l h =>
    rw [h] at hβ
    have hle := (LatticeExpression.le_infList_eval_iff val).1
      (le_refl ((LatticeExpression.infList (G.InfiniteDepthScaling.slotCell T.dep s β₀ (V :=
          CoordinateFamily T)) (l.map (G.InfiniteDepthScaling.slotCell T.dep s))).eval val))
    rcases List.mem_cons.1 hβ with rfl | hm
    · exact hle.1.trans (slotCell_eval_le_max T s val _)
    · exact (hle.2 _ (List.mem_map_of_mem hm)).trans (slotCell_eval_le_max T s val _)

end ArithmeticCore.E.LiftedConstraints.isWindowWeight
