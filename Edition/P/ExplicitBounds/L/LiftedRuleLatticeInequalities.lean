/- Reading edition
Shows that lifted expressions lie below the scale expression M and that the lifted rule
expression K dominates its constraint and each piecewise meet.
-/

import P.Arithmetic.L.LiftedConstraintLatticeModel

noncomputable section

namespace ArithBounds.LatticeRealization
open AuxiliaryTheory ArithmeticCore ArithmeticCore.E.LiftedConstraints
open AuxiliaryTheory.CoordinateModels (LatticeExpression InfiniteDepthScaling)

private theorem eval_S_le_eval_M (T : ArithmeticCore.RuleSystem) (s : InfiniteDepthScaling) {𝔏 : Type} [Lattice 𝔏]
    (val : FieldInequalityAt T → 𝔏) (a : ArithmeticCore.Constraint T.ι (CoordinateFamily T)) :
    (G.InfiniteDepthScaling.S T.dep s a).eval val ≤ (G.InfiniteDepthScaling.M T.dep s : LatticeExpression
        (FieldInequalityAt T)).eval val := by
  cases a <;>
  · rw [G.InfiniteDepthScaling.S, LatticeExpression.eval_sup, LatticeExpression.eval_inf,
      G.InfiniteDepthScaling.CoordPolynomial, LatticeExpression.eval_inf]
    exact sup_le inf_le_left inf_le_left

theorem eval_up_le_eval_M (T : ArithmeticCore.RuleSystem) (s : InfiniteDepthScaling) {𝔏 : Type} [Lattice 𝔏]
    (val : FieldInequalityAt T → 𝔏) (b : Bool) (x : LatticeExpression (ArithmeticCore.Constraint T.ι T.V)) :
    (up T s b x).eval val ≤ (G.InfiniteDepthScaling.M T.dep s : LatticeExpression (FieldInequalityAt T)).eval val := by
  rw [up, LatticeExpression.eval_compose]
  induction x with
  | atom a => exact eval_S_le_eval_M T s val _
  | sup x y ih ih' => exact sup_le ih ih'
  | inf x y ih _ => exact inf_le_left.trans ih

theorem eval_M_le_single_t (T : ArithmeticCore.RuleSystem) (s : InfiniteDepthScaling) {𝔏 : Type} [Lattice 𝔏]
    (val : FieldInequalityAt T → 𝔏) (β : G.SignedDigitExpansion T.dep) :
    (G.InfiniteDepthScaling.M T.dep s : LatticeExpression (FieldInequalityAt T)).eval val ≤ val ⟨0, 0, Pi.single β 1, 0⟩ := by
  have hβ := Finset.mem_toList.2 (Finset.mem_univ β)
  have hEvalLeVal (β : G.SignedDigitExpansion T.dep) :
      (G.InfiniteDepthScaling.slotCell T.dep s β : LatticeExpression (FieldInequalityAt T)).eval val ≤ val ⟨0, 0, Pi.single β 1, 0⟩ := by
    rw [G.InfiniteDepthScaling.slotCell, LatticeExpression.eval_inf, LatticeExpression.eval_atom, LatticeExpression.eval_atom]
    exact inf_le_right
  unfold G.InfiniteDepthScaling.M
  split
  · next h => simp [h] at hβ
  · next β₀ l h =>
    rw [h] at hβ
    refine le_trans ?_ (hEvalLeVal β)
    rcases List.mem_cons.1 hβ with rfl | hm
    · exact ((LatticeExpression.le_infList_eval_iff val).1 le_rfl).1
    · exact ((LatticeExpression.le_infList_eval_iff val).1 le_rfl).2 _ (List.mem_map_of_mem hm)

theorem rule_terms_le_eval_up_K (T : ArithmeticCore.RuleSystem) (s : InfiniteDepthScaling) {𝔏 : Type} [Lattice 𝔏]
    (val : FieldInequalityAt T → 𝔏) (r : ArithmeticCore.Rule2 T.ι T.V) :
    (up T s false (.atom (.c r.ω r.γ))).eval val ≤
        (up T s false (r.K T.o)).eval val ∧
      ∀ f ∈ r.pl, (up T s false f.P).eval val ⊓
          (up T s false (.atom (.t T.o {f.ϖ} (f.g + r.θ)))).eval val
              ≤
        (up T s false (r.K T.o)).eval val := by
  simp only [up, LatticeExpression.eval_compose]
  refine ⟨((LatticeExpression.supList_eval_le_iff _).1 le_rfl).1, fun f hf => ?_⟩
  rw [← LatticeExpression.eval_inf]
  exact ((LatticeExpression.supList_eval_le_iff _).1 le_rfl).2 _ (List.mem_map_of_mem hf)

end ArithBounds.LatticeRealization
