/- Reading edition
Converts valuation errors bounded by atom counts into bounds of 2wε for differences
between lattice-model and scaled relations appearing in stage rules.
-/

import P.NumberFields.S.ScaledEvaluationViaLiftedConstraintsPart3
import P.Arithmetic.L.LiftedConstraintWindowWeightPrelude
import P.Arithmetic.L.ListSumBoundsAndRuleAssemblyPart2
import P.Arithmetic.R.RuleInequalityPerturbationBoundsPart2
import P.Arithmetic.A.AtomCountsForLiftedRuleExpressionsPart2
import P.Arithmetic.B.BoundedAtomsOfLiftedConstraintsPart2
import P.Arithmetic.W.WellFormedRuleComponentBoundsPart2

namespace ArithmeticCore.NumberFields
open AuxiliaryTheory AuxiliaryTheory.EffectiveMixedShimuraModelForm ArithmeticCore.E ArithmeticCore.E.LiftedConstraints
open AuxiliaryTheory.CoordinateModels (LatticeExpression InfiniteDepthScaling)
open AuxiliaryTheory.CoordinateModels.AuxiliaryEstimate (atomCount)

variable {T : RuleSystem} {s : InfiniteDepthScaling} {m : ℕ} {dp : T.V → T.ι → ℝ} {w : ℕ} {ε : ℝ} {p : ℕ}
  [Fact p.Prime] {W : PrimeCoordinates.ResidueClosureModel p} {A : Type} [Fintype A]

theorem stage_rule_relation_error_le (L : LatticeModel2 T s m dp w ε) (hH : satisfiesStageHypotheses T s m) (hε : 0 ≤ ε)
    (hw : 35 * m ^ 3 ≤ w) (ξ : WittFrameCombination W T.n) (Z : A → SampleDomain → ZMod (p ^ T.n))
    (wr : G.IsPlaneNorm T.dep → A → ResidueClosureWittVectors p) (σ : ℝ) (Y : T.V → T.ι → ResidueClosureWittVectors p) (hY : Y T.o = 0)
    (hEvalClose : ∀ x ∈ cmFieldPropertiesProof T s, |ValuedLattice.val (x.eval L.val) -
      ValuedLattice.val ((x.map (G.StageDatum.map fun v : CoordinateFamily T => Y v.1)).eval (stageSubmodule2 ξ Z wr σ))| ≤
        atomCount x * ε) :
    ∀ r ∈ T.rules,
      |ValuedLattice.rel (L.ev T true r.S) (L.ev T false (r.K T.o)) -
          ValuedLattice.rel (evalScaledStage ξ Z wr σ s Y r.S) (evalScaledStage ξ Z wr σ s Y (r.K T.o))| ≤
        2 * (w * ε) ∧
      ∀ f ∈ r.pl, |ValuedLattice.rel (L.ev T true r.S) (L.ev T false f.P) -
          ValuedLattice.rel (evalScaledStage ξ Z wr σ s Y r.S) (evalScaledStage ξ Z wr σ s Y f.P)| ≤ 2 * (w * ε) ∧
        |ValuedLattice.rel (L.ev T true r.S) (L.ev T true (.atom (.t r.z {f.ϖ} r.θ))) -
          ValuedLattice.rel (evalScaledStage ξ Z wr σ s Y r.S)
            (evalScaledStage ξ Z wr σ s Y (.atom (.t r.z {f.ϖ} r.θ)))| ≤ 2 * (w * ε) := by
  obtain ⟨hsize, -, hProp⟩ := isWindowWeight.rule_system_bound_assembly atomCount_up_le up_false_atom_bounds_and_support up_true_t_atom_bounds_and_support rule_K_atomCount_and_piece_bounds2 isWindowWeight.rule_component_bounds_of_wellFormed T s m hH
  have hWeightLe : ∀ x ∈ cmFieldPropertiesProof T s, (atomCount x : ℝ) * ε ≤ w * ε := fun x hx =>
    mul_le_mul_of_nonneg_right (by exact_mod_cast (hsize x hx).2.trans hw) hε
  have key : ∀ (b b' : Bool) (u u' : LatticeExpression (Constraint T.ι T.V)), up T s b u ∈ cmFieldPropertiesProof T s →
      (up T s b u ⊓ up T s b' u') ∈ cmFieldPropertiesProof T s →
      |ValuedLattice.rel (L.ev T b u) (L.ev T b' u') -
          ValuedLattice.rel (evalScaledStage ξ Z wr σ s Y u) (evalScaledStage ξ Z wr σ s Y u')| ≤ 2 * (w * ε) := by
    intro b b' u u' h₁ h₂
    rw [eval_scaled_eq_eval_up ξ Z wr σ s Y hY b u, eval_scaled_eq_eval_up ξ Z wr σ s Y hY b' u']
    exact (rel_diff_le_of_val_bounds _ _ _ _ (w * ε) (w * ε) ((hEvalClose _ h₁).trans (hWeightLe _ h₁))
      ((hEvalClose _ h₂).trans (hWeightLe _ h₂))).trans_eq (two_mul _).symm
  intro r hr
  obtain ⟨hS, hK, hBoundF⟩ := hProp r hr
  exact ⟨key _ _ _ _ hS hK, fun f hf => ⟨key _ _ _ _ hS (hBoundF f hf).1, key _ _ _ _ hS (hBoundF f hf).2⟩⟩

end ArithmeticCore.NumberFields
