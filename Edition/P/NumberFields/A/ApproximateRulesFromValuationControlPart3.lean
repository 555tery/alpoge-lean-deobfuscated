/- Reading edition
Transfers valuation estimates weighted by atom counts from a lattice model to scaled Witt
evaluations, yielding approximate rule inequalities with error 1/m.
-/

import P.NumberFields.S.StageRuleRelationApproximationPart3
import P.Arithmetic.W.WeightedRuleInequalityAssemblyPart2
import P.Arithmetic.R.RulePieceFiniteIndexEstimatePart2
import P.Arithmetic.T.ThresholdFiniteIndexEstimatePart2
import P.Arithmetic.E.ExpressionValuationLowerBoundsPart2
import P.Arithmetic.B.BoundedAtomsOfLiftedConstraintsPart2
import P.Arithmetic.A.AtomCountsForLiftedRuleExpressionsPart2
import P.Arithmetic.M.MaximalElementValuationBoundsPart2
import P.Arithmetic.J.JoinedExpressionDominancePart2
import P.Arithmetic.W.WellFormedRuleComponentBoundsPart2
import P.Arithmetic.P.PrimeScalePositivityAndListSumBounds

namespace ArithmeticCore.NumberFields
open AuxiliaryTheory AuxiliaryTheory.EffectiveMixedShimuraModelForm ArithmeticCore.E ArithmeticCore.E.LiftedConstraints
open AuxiliaryTheory.CoordinateModels (InfiniteDepthScaling)
open AuxiliaryTheory.CoordinateModels.AuxiliaryEstimate (atomCount)

variable {T : RuleSystem} {s : InfiniteDepthScaling} {m : ℕ} {dp : T.V → T.ι → ℝ} {p : ℕ} [Fact p.Prime]
  {W : PrimeCoordinates.ResidueClosureModel p} {A : Type} [Fintype A]

theorem approximate_rules_of_valuation_control (L : LatticeModel2 T s m dp (35 * m ^ 3) (1 / (1200 * (m : ℝ) ^ 6)))
    (hH : satisfiesStageHypotheses T s m) (hDpUnit : ∀ r ∈ T.rules, ∀ f ∈ r.pl, 0 ≤ dp r.z f.ϖ ∧ dp r.z f.ϖ ≤ 1)
    (ξ : WittFrameCombination W T.n) (Z : A → SampleDomain → ZMod (p ^ T.n)) (wr : G.IsPlaneNorm T.dep → A → ResidueClosureWittVectors p) (σ : ℝ)
    (Y : T.V → T.ι → ResidueClosureWittVectors p) (hY : Y T.o = 0)
    (hEvalClose : ∀ x ∈ cmFieldPropertiesProof T s, |ValuedLattice.val (x.eval L.val) -
      ValuedLattice.val ((x.map (G.StageDatum.map fun v : CoordinateFamily T => Y v.1)).eval (stageSubmodule2 ξ Z wr σ))| ≤
        atomCount x * (1 / (1200 * (m : ℝ) ^ 6))) :
    E.approximateRuleInequalities T (fun x x' => ValuedLattice.rel (evalScaledStage ξ Z wr σ s Y x) (evalScaledStage ξ Z wr σ s Y x'))
      dp (1 / m) := by
  have hε : (0 : ℝ) ≤ (1 / (1200 * (m : ℝ) ^ 6)) := by positivity
  have hw : 14 * m ^ 3 ≤ 35 * m ^ 3 := Nat.mul_le_mul_right _ (by norm_num)
  have hRuleInput := isWindowWeight.psi_bound_of_lower_bound isWindowWeight.psi_lower_bound_of_size
  have hRuleResult := derive_threshold_finite_index_bound hRuleInput fixed_scale_atom_bounds up_true_t_atom_bounds_and_support up_false_atom_bounds_and_support atomCount_up_le rule_K_atomCount_and_piece_bounds2 isWindowWeight.rule_component_bounds_of_wellFormed
  have hPl := derive_rule_piece_finite_index_bound hRuleInput hRuleResult up_false_atom_bounds_and_support up_true_t_atom_bounds_and_support atomCount_up_le rule_K_atomCount_and_piece_bounds2 isWindowWeight.rule_component_bounds_of_wellFormed isWindowWeight.rule_atoms_le_conclusion
  have hR := derive_weighted_rule_inequality hPl isWindowWeight.psi_lower_bound_of_size up_false_atom_bounds_and_support up_true_t_atom_bounds_and_support atomCount_up_le isWindowWeight.up_eval_le_max
    isWindowWeight.max_eval_le_digit_val rule_K_atomCount_and_piece_bounds2 isWindowWeight.rule_component_bounds_of_wellFormed isWindowWeight.rule_atoms_le_conclusion
  have hrd := stage_rule_relation_error_le L hH hε le_rfl ξ Z wr σ Y hY hEvalClose
  obtain ⟨-, -, hk⟩ := hH.wf.card
  intro r hr
  have hRuleEstimate := hR T s m dp _ _ L hH hε hw r hr
  obtain ⟨-, -, -, hRuleLowerBound, hRuleUpperBound, hlen, hLabelBound⟩ := isWindowWeight.rule_component_bounds_of_wellFormed T hH.wf T.k le_rfl r hr
  have hc : ∀ f ∈ r.pl, 0 ≤ dp r.z f.ϖ * f.g ∧ dp r.z f.ϖ * f.g ≤ T.k := by
    intro f hf
    obtain ⟨hFactorCond, hFactorAux⟩ := hDpUnit r hr f hf
    obtain ⟨hg0, hgk, -⟩ := hLabelBound f hf
    exact ⟨mul_nonneg hFactorCond hg0, (mul_le_mul hFactorAux hgk hg0 zero_le_one).trans_eq (one_mul _)⟩
  obtain ⟨hSumLower, hC⟩ :=
    list_sum_bounds_of_length_le r.pl (fun f => dp r.z f.ϖ * f.g) T.k T.k hlen (Nat.cast_nonneg _) hc
  obtain ⟨hr1, hRuleAux⟩ := hrd r hr
  have ht := rule_inequality_perturbation r.pl (fun f => dp r.z f.ϖ * f.g)
    (fun f => ValuedLattice.rel (L.ev T true r.S) (L.ev T false f.P))
    (fun f => ValuedLattice.rel (L.ev T true r.S) (L.ev T true (.atom (.t r.z {f.ϖ} r.θ))))
    (fun f => ValuedLattice.rel (evalScaledStage ξ Z wr σ s Y r.S) (evalScaledStage ξ Z wr σ s Y f.P))
    (fun f => ValuedLattice.rel (evalScaledStage ξ Z wr σ s Y r.S)
      (evalScaledStage ξ Z wr σ s Y (.atom (.t r.z {f.ϖ} r.θ))))
    r.γ (ValuedLattice.rel (L.ev T true r.S) (L.ev T false (r.K T.o)))
    (ValuedLattice.rel (evalScaledStage ξ Z wr σ s Y r.S) (evalScaledStage ξ Z wr σ s Y (r.K T.o)))
    (14 * (m : ℝ) * ((35 * m ^ 3 : ℕ) : ℝ) * (1 / (1200 * (m : ℝ) ^ 6)) / s.N)
    (2 * (((35 * m ^ 3 : ℕ) : ℝ) * (1 / (1200 * (m : ℝ) ^ 6)))) (by positivity)
    (fun f hf => (hc f hf).1) hr1 hRuleAux hRuleEstimate
  exact ht.trans (add_le_add le_rfl (combined_rule_error_le_inv_m T.k m _ r.γ s.N hk hH.k hH.hOneLeMulN2 hSumLower hC hRuleLowerBound hRuleUpperBound))

end ArithmeticCore.NumberFields
