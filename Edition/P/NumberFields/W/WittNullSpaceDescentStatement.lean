/- Reading edition
Defines the statement that vanishing on an extended Witt null space descends to vanishing
on the original one after rescaling coordinates, and the statement that integers coprime
to p are Witt vector units.
-/

import P.NumberFields.E.ExtendedWeightedPolynomialRelations

open scoped BigOperators
noncomputable section
namespace ArithmeticCore.NumberFields.PositivelyHomogeneous
open AuxiliaryTheory AuxiliaryTheory.CoordinateModels.WittPolynomials MvPolynomial
open ArithmeticCore.E.PositivelyHomogeneous (ExtendedIndex2 RelationIndex pairGradingTwist hQBound8 stageCount
    ackermannBound2 hSecondCoord weightDenominator baseWeight3 variableWeights levelWeight3 stageChoice hQIndep)

def WittVanishingDescent : Prop := ∀ (ι κ : Type) [Fintype ι] [Fintype κ] (n s k : ℕ),
  Fintype.card ι ≤ k → Fintype.card κ ≤ k → 0 < n → n ≤ k → s ≤ k →
  ∀ (τ : ι → ℝ) (γ : ℕ → ℝ) (u : ℕ → ι) (g : ℕ → ℕ) (p : ℕ) [Fact p.Prime] (ρ : κ → MvPolynomial ι (ResidueClosureWittVectors p))
    (E : κ → ℕ), (∀ l, 0 ≤ τ l ∧ τ l ≤ 1 / 4) → (∀ j < s, g j ≤ k ∧ 0 ≤ γ j ∧ γ j ≤ (k : ℝ) ^ 2 / 4) →
    (∀ i, (ρ i).totalDegree ≤ k ∧ (∀ a ∈ (ρ i).support, Finsupp.weight (ackermannBound2 n k τ) a ≤ E i) ∧
      E i ≤ (n + 1) * k ^ 3) →
  ∀ (m : ResidueClosureWittVectors p) (z' : ExtendedIndex2 ι Unit s → ResidueClosureWittVectors p), m * z' pairGradingTwist = 1 →
    vanishesOnWittNullSpace p n s (hSecondCoord k) z' (extendedRelationPolys n k τ E ρ u) (unitSlotIndex s) g
        (extendedVariableWeights n k τ u) (levelWeight3 k γ) →
    vanishesOnWittNullSpace p n s k (fun l => m ^ ackermannBound2 n k τ l * z' (Sum.inl l)) ρ u g τ γ

def CoprimeNatIsWittUnit : Prop := ∀ (p : ℕ) [Fact p.Prime] (q : ℕ), q.Coprime p → IsUnit ((q : ℕ) : ResidueClosureWittVectors p)

end ArithmeticCore.NumberFields.PositivelyHomogeneous
