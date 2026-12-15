/- Reading edition
Defines implications from projective witnesses to exact input estimates and general Gram
bounds, together with the constant lift condition for equal paired weights.
-/

import P.NumberFields.W.WittFrameCombinationEstimatesPart2

open Filter
open scoped NNReal BigOperators
noncomputable section
namespace ArithmeticCore.NumberFields.AuxiliaryEstimates.SaturatedFiltration
open AuxiliaryTheory AuxiliaryTheory.EffectiveMixedShimuraModelForm MetricCone ArithmeticCore.NumberFields

def RowGramBoundOfExactInputs : Prop := ∀ (p : ℕ) [Fact p.Prime] [NeZero p] (W : PrimeCoordinates.ResidueClosureModel p)
    (n : ℕ) (ξ : WittFrameCombination W n) (κ : ℝ) (ζ : PrimePowerCombination W n),
  WittFrameCombinationLaws ζ ξ κ → ExactRowInterpolationGramBound ξ κ → rowInterpolationGramBound ξ κ

def ExactRowBoundOfWitness : Prop := ∀ (p : ℕ) [Fact p.Prime] [NeZero p] (W : PrimeCoordinates.ResidueClosureModel p)
    (n : ℕ) (ξ : WittFrameCombination W n) (κ : ℝ) (ζ : PrimePowerCombination W n),
  WittFrameCombinationLaws ζ ξ κ → ExactRowWitnessExistence ξ κ → ExactRowInterpolationGramBound ξ κ

def SaturationOfEqualPairedWeights : Prop := ∀ (p : ℕ) [Fact p.Prime] [NeZero p] (W :
    PrimeCoordinates.ResidueClosureModel p) (n : ℕ) (ξ : WittFrameCombination W n) (κ : ℝ) (ζ :
    PrimePowerCombination W n),
  WittFrameCombinationLaws ζ ξ κ → ∀ {A σ B : Type} [Fintype A] [DecidableEq A] [Fintype σ] [DecidableEq σ] [Fintype B]
    (Z : A → SampleDomain → ZMod (p ^ n)) (w : Matrix σ A (ResidueClosureWittVectors p)) (top bot : B →
        σ) (k : ℕ) (N : Fin k → ℤ) (s : ResidueClosureWittVectors p)
    (a b : σ × Fin n → ℝ≥0), Uniform2 (fun ω α => Z α ω) → IsFrame2 w → Function.Injective (Sum.elim top bot) →
    (∀ β j, b (top β, j) = b (bot β, j)) →
    SaturatedRowWitness ξ κ Z w top bot N s a b (LocalModels.ProjectiveFiltration.constantLift
        (LocalModels.FrobeniusData.iterateFrobenius2 (PrimeCoordinates.PrimeFieldClosure p) p) (ξ Z w b))

end ArithmeticCore.NumberFields.AuxiliaryEstimates.SaturatedFiltration
