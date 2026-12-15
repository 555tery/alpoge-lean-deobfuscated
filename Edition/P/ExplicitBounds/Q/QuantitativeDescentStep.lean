/- Reading edition
Formulates a quantitative descent step for polynomial systems over number fields. Either
the solution is exceptional or a smaller system with bounded constant heights exists, and
this step is derived from iterated growth lifts.
-/

import P.ExplicitBounds.E.EffectiveGrowthAndHeightReductionChain
import P.Vojta.D.DiophantineHeightBoundStatements

noncomputable section

namespace ArithBounds.EffectiveChain.QuantitativeMatrixDescent

open _root_.StatementData NumberField MvPolynomial Module

def heightDescentStep (G : ℕ → ℕ) : Prop :=
  ∀ (g : ℕ) (σ ν : Type) [Fintype σ] [DecidableEq σ] [Fintype ν] [DecidableEq ν]
    (ρ : ν → MvPolynomial (σ ⊕ ν) ℤ) (S : TwoStageSystem σ), Fintype.card (σ ⊕ ν) ≤ g →
    (∀ i, ArithmeticCore.V.Vojta.Bounded2 g (ρ i)) → S.isBounded2 g →
    ∀ (F : Type) [Field F] [NumberField F] (g' : ℕ) (r : ℝ), g + finrank ℚ F ≤ g' → 1 ≤ g' * r →
      ∀ (x : σ ⊕ ν → F) (v : σ → σ ⊕ ν → F) (c : S.γ → F), ArithmeticCore.V.Vojta.IsRegularSystemWithTangentFrame ρ x v →
        S.isRegularAt c (x ∘ .inl) →
        hasLargeLogJacobianSum g x v → G g' * (1 + Real.log |(discr F : ℝ)|) ≤ ∑ l, ht (x l) →
        (∀ j, G g' * ht (c j) ≤ ∑ l, ht (x l)) →
          ArithmeticCore.V.Vojta.HasSmallPolynomialRelation (G g) (x ∘ .inl) ∨
            ∃ (S' : TwoStageSystem σ) (c' : S'.γ → F), S'.isBounded2 (G g) ∧
            S'.isRegularAt c' (x ∘ .inl) ∧ (∀ j, ht (c' j) ≤ r * ∑ l, ht (x l)) ∧ S'.T.card < S.T.card

def descentStepFromLift : Prop :=
  ∀ G G', ArithmeticCore.V.Vojta.IteratedLift 1 G G' → ArithmeticCore.V.Vojta.RankReductionStep2 G →
      ReductionTrichotomy G → heightDescentStep G'

def FinalDescentOfSingleLift : Prop :=
  ∀ G G', ArithmeticCore.V.Vojta.IteratedLift 1 G G' → heightDescentStep G → largeJacobianExceptionBound G'

theorem descent_of_level_and_final (additionLawsExistIff : ArithmeticCore.V.Vojta.GrowthClosureProperties) (level : descentStepFromLift)
    (final : FinalDescentOfSingleLift) :
    systemReductionToExceptionBound :=
  fun G _ h next step => final _ _ ((additionLawsExistIff G h.1).2.2.2.2.2.2.2.2.2.2 1 _ h).2
    (level G _ ⟨h.1, fun _ => le_rfl⟩ next step)

end ArithBounds.EffectiveChain.QuantitativeMatrixDescent
