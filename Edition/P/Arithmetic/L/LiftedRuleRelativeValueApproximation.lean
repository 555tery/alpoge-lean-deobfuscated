/- Reading edition
Combines mapped evaluation identities, expression list bounds, and valuation perturbation
estimates to bound discrepancies between model and stage relative values by 2wε.
-/

import P.Arithmetic.L.LiftedRuleRealizationCriteria

noncomputable section
namespace ArithmeticCore.E.LiftedConstraints.isWindowWeight
open AuxiliaryTheory
open AuxiliaryTheory.CoordinateModels (LatticeExpression InfiniteDepthScaling)
open AuxiliaryTheory.CoordinateModels.AuxiliaryEstimate (atomCount)

theorem abs_rel_eval_sub_rel_constraint_eval_le (hLiftIdentity : mappedLiftEvaluationIdentity) (hRuleBounds2 : ruleExpressionListBounds) (hRelPerturb2 : relativeValuePerturbationBound) {T : ArithmeticCore.RuleSystem} {s : InfiniteDepthScaling} {m : ℕ}
    {dp : T.V → T.ι → ℝ} {w : ℕ} {ε : ℝ} (L : LatticeModel2 T s m dp w ε) (hH : satisfiesStageHypotheses T s m) (hε : 0 ≤ ε)
    (hw : 35 * m ^ 3 ≤ w) {p : ℕ} [Fact p.Prime] [NeZero p] {W : PrimeCoordinates.ResidueClosureModel p} (ζ : EffectiveMixedShimuraModelForm.PrimePowerCombination W T.n)
    (σ : ℝ) (E : G.IsPlaneNorm T.dep → PrimeCoordinates.SampleDomain → ZMod (p ^ T.n)) (y' : T.V → T.ι → ℤ)
    (hy : ∀ l, ((y' T.o l : ℤ) : ZMod (p ^ T.n)) = 0)
    (hDecomp31 : L.approximatesStageValues T (cmFieldPropertiesProof T s) ζ σ E (fun v l => ((y' v l : ℤ) : ZMod (p ^ T.n))))
    (b b' : Bool) (u u' : LatticeExpression (ArithmeticCore.Constraint T.ι T.V)) (h₁ : up T s b u ∈ cmFieldPropertiesProof T s)
    (h₂ : (up T s b u ⊓ up T s b' u') ∈ cmFieldPropertiesProof T s) :
    |ValuedLattice.rel (L.ev T b u) (L.ev T b' u') - ValuedLattice.rel (G.evalConstraintExpr s ζ E σ y' u) (G.evalConstraintExpr s ζ E σ y' u')| ≤
      2 * (w * ε) := by
  have hTPart := (hRuleBounds2 T s m hH).1
  have hWeightLe : ∀ x ∈ cmFieldPropertiesProof T s, (atomCount x : ℝ) * ε ≤ w * ε := fun x hx =>
    mul_le_mul_of_nonneg_right (by exact_mod_cast le_trans (hTPart x hx).2 hw) hε
  have e₁ := le_trans (hDecomp31 _ h₁) (hWeightLe _ h₁)
  have e₂ := le_trans (hDecomp31 _ h₂) (hWeightLe _ h₂)
  rw [hLiftIdentity T s p W ζ σ E y' hy b u, hLiftIdentity T s p W ζ σ E y' hy b' u']
  exact le_of_le_of_eq (hRelPerturb2 (L.ev T b u) (L.ev T b' u') _ _ (w * ε) (w * ε) e₁ e₂) (two_mul _).symm

theorem derive_rule_relative_approximation : deriveRuleRelativeApproximation := by
  intro hLiftIdentity hRuleBounds2 hRelPerturb2 T s m dp w ε L hH hε hw p _ _ W ζ σ E y' hy hDecomp31 r hr
  have hmem := (hRuleBounds2 T s m hH).2.2 r hr
  have key := abs_rel_eval_sub_rel_constraint_eval_le hLiftIdentity hRuleBounds2 hRelPerturb2 L hH hε hw ζ σ E y' hy hDecomp31
  exact ⟨key _ _ _ _ hmem.1 hmem.2.1, fun f hf =>
    ⟨key _ _ _ _ hmem.1 (hmem.2.2 f hf).1, key _ _ _ _ hmem.1 (hmem.2.2 f hf).2⟩⟩

end ArithmeticCore.E.LiftedConstraints.isWindowWeight
