/- Reading edition
Formulates dual annihilator identities, normalized dimension gain inequalities, a lower
bound from nonvanishing polynomial products, and locality of translated weight
constraints.
-/

import P.NumberFields.T.TruncatedConstraintAndVertexDataPart2

open scoped NNReal BigOperators
noncomputable section
namespace ArithmeticCore.NumberFields.PrimeSelectionBound
open AuxiliaryTheory AuxiliaryTheory.CoordinateModels.WittPolynomials MvPolynomial NumberField ConstantTuple2
open AuxiliaryTheory.CoordinateModels (LatticeExpression dimensionGain)

def NormalizedGainProperties : Prop := ∀ {ι V : Type} [Fintype ι] [DecidableEq ι] (p : ℕ) [Fact p.Prime] (dep : ι → ℕ) (N : ℝ)
    (y : V → ι → ResidueClosureWittVectors p) (x x' x'' : LatticeExpression (Constraint ι V)),
  x.eval (constraintAnnihilator p dep N y) = (expressionSubspace p dep N y x).dualAnnihilator ∧
  normalizedDimensionGain p dep N y x x' = normalizedDimDrop p dep N y x x' ∧
  0 ≤ normalizedDimensionGain p dep N y x x' ∧ normalizedDimensionGain p dep N y x x' ≤ 1 ∧
  (expressionSubspace p dep N y x' ≤ expressionSubspace p dep N y x → normalizedDimensionGain p dep N y x x' = 0) ∧
  normalizedDimensionGain p dep N y x x'' ≤ normalizedDimensionGain p dep N y x x' + normalizedDimensionGain p dep N y x' x'' ∧
  normalizedDimensionGain p dep N y x (x' ⊓ x'') ≤ normalizedDimensionGain p dep N y x x' + normalizedDimensionGain p dep N y x x'' ∧
  normalizedDimensionGain p dep N y (x ⊔ x') x'' ≤ normalizedDimensionGain p dep N y x x'' + normalizedDimensionGain p dep N y x' x''

def GainLowerBoundFromMultiplier : Prop := ∀ {ι V : Type} [Fintype ι] [DecidableEq ι] (p : ℕ) [Fact p.Prime] (dep : ι → ℕ) (N : ℝ)
    (y : V → ι → ResidueClosureWittVectors p) (v : V) (θ : ℝ) (x' : LatticeExpression (Constraint ι V)) (F :
        CoordPolynomial (PrimeCoordinates.PrimeFieldClosure p) dep),
  ev (PrimeCoordinates.PrimeFieldClosure p) dep (y v) F ≠ 0 → 0 < θ →
  (∀ G ∈ weightBelow p dep (PrimeCoordinates.PrimeFieldClosure p) 1 (θ * N), ∃ h : F * G ∈ truncatedSpace p dep
      (PrimeCoordinates.PrimeFieldClosure p) N,
      (⟨F * G, h⟩ : truncatedSpace p dep (PrimeCoordinates.PrimeFieldClosure p) N) ∈ expressionSubspace p dep N y x') →
  (Module.finrank (PrimeCoordinates.PrimeFieldClosure p) (weightBelow p dep (PrimeCoordinates.PrimeFieldClosure p) 1 (θ * N)) : ℝ) /
      Module.finrank (PrimeCoordinates.PrimeFieldClosure p) (TruncatedDual p dep (PrimeCoordinates.PrimeFieldClosure p) N) ≤
    normalizedDimensionGain p dep N y (.atom (.t v Finset.univ θ)) x'

def TranslatedAboveMono : Prop := ∀ {ι : Type} [Fintype ι] [DecidableEq ι] (p : ℕ) [Fact p.Prime] (dep : ι → ℕ)
    (y y' : ι → ResidueClosureWittVectors p) (T T' : Finset ι) (θ : ℝ), (∀ l ∈ T, ∀ i < dep l, (y l).coeff i = (y' l).coeff i) → T ⊆ T' →
  translatedWeightAbove dep (PrimeCoordinates.PrimeFieldClosure p) y (indicatorWeight2 T) θ ≤
      translatedWeightAbove dep (PrimeCoordinates.PrimeFieldClosure p) y' (indicatorWeight2 T') θ

end ArithmeticCore.NumberFields.PrimeSelectionBound
