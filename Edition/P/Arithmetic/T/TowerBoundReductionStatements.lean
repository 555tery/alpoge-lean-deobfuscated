/- Reading edition
Formulates reductions from rule system bounds through coordinate vanishing and prime
selection to height conductor bounds and a natural number inequality.
-/

import P.Arithmetic.V.VanishingThresholdsAndAbcReductions
import P.AdditionalResults.E.ExplicitAbcTowerBounds
import P.Arithmetic.E.ExplicitTowerGrowthConstants

open scoped NNReal BigOperators
noncomputable section
namespace ArithmeticCore.TowerConstants2
open E AuxiliaryTheory AuxiliaryTheory.EffectiveMixedShimuraModelForm MvPolynomial HeightElimination
open AuxiliaryTheory.CoordinateModels (LatticeExpression InfiniteDepthScaling)

def lengthBoundHolds (F : ℕ → ℕ → ℕ) : Prop := ∀ (T : RuleSystem) (a : ℕ), T.WellFormed → (∀ l, T.τ l ≤ 1) →
  Fintype.card T.ι ≤ a → T.n ≤ a → ruleSystemPrimeCriterion T (F a T.k) (F a T.k)

def IsUniformBound (C : ∀ (ι κ φ : Type) [Fintype ι] [Fintype κ] [Fintype φ], ℕ → ℕ → ℕ → ℕ → ℕ → Prop)
    (F : ℕ → ℕ → ℕ) : Prop :=
  ∀ (ι κ φ : Type) [Fintype ι] [Fintype κ] [Fintype φ] (n s a k : ℕ), Fintype.card ι ≤ a → Fintype.card κ ≤ a →
    Fintype.card φ ≤ a → 0 < n → n ≤ a → s ≤ a → a ≤ k → C ι κ φ n s k (F a k) (F a k)

def lengthToSelectionReduction : Prop := ∀ F, lengthBoundHolds F → IsUniformBound coordinateVanishingCriterion (amplifiedGrowth F)

def PrimeSelectionOfCoordinateVanishing : Prop := ∀ F, IsUniformBound coordinateVanishingCriterion F →
    IsUniformBound PrimeSelectionBound (squareEnvelope F)

def PrimeSelectionToHeightReduction : Prop := ∀ B, IsUniformBound PrimeSelectionBound B → ∀ d t : ℕ,
    StatementData.FieldInequalityAt d (1 / (t + 1)) (stageHeightThreshold B d t)

def CutoffBound : Prop :=
  ∀ d t : ℕ, abcVariantConstant d t < StatementData.expTower 3 (10 ^ 5 * 2 ^ d * (t + 2) - 1)

def HeightToNaturalInequalityReduction : Prop := ∀ n A x : ℕ, A < StatementData.expTower 3 x →
    StatementData.FieldInequalityAt 1 (1 / (n + 1)) A →
  StatementData.AbcInequalityAt (1 / (n + 1)) (StatementData.expTower 4 (x + 1) : ℕ)

end ArithmeticCore.TowerConstants2
