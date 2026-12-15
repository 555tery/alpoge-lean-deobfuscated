/- Reading edition
Shows that the lifted valuation of a joined lattice expression dominates its base and
every joined member, then uses this to bound rule constants and premises by the rule
conclusion.
-/

import P.Arithmetic.L.LiftedRuleEstimateSpecifications

noncomputable section
namespace ArithmeticCore.E.LiftedConstraints.isWindowWeight
open AuxiliaryTheory
open AuxiliaryTheory.CoordinateModels (LatticeExpression InfiniteDepthScaling)

theorem up_le_up_joinExpressions (T : ArithmeticCore.RuleSystem) (s : InfiniteDepthScaling) {𝔏 : Type} [Lattice 𝔏]
    (val : FieldInequalityAt T → 𝔏)
    (b : Bool) (x₀ : LatticeExpression (ArithmeticCore.Constraint T.ι T.V)) (l : List (LatticeExpression
        (ArithmeticCore.Constraint T.ι T.V))) :
    (up T s b x₀).eval val ≤ (up T s b (LatticeExpression.joinExpressions x₀ l)).eval val ∧
      ∀ x ∈ l, (up T s b x).eval val ≤ (up T s b (LatticeExpression.joinExpressions x₀ l)).eval val := by
  simp only [up, LatticeExpression.eval_compose]
  exact (LatticeExpression.supList_eval_le_iff _).1 (le_refl _)

theorem rule_atoms_le_conclusion : ruleJoinEvalLowerBounds := by
  intro T s 𝔏 _ val r
  obtain ⟨h₀, hl⟩ := up_le_up_joinExpressions T s val false (.atom (.c r.ω r.γ))
    (r.pl.map fun f => f.P ⊓ .atom (.t T.o {f.ϖ} (f.g + r.θ)))
  refine ⟨h₀, fun f hf => ?_⟩
  exact hl _ (List.mem_map.2 ⟨f, hf, rfl⟩)

end ArithmeticCore.E.LiftedConstraints.isWindowWeight
