/- Reading edition
Defines relative dimension gain using submodule intersections and states its duality
properties, subadditivity inequalities, and a lower bound arising from nonvanishing
evaluation.
-/

import P.Arithmetic.I.IntegerVanishingAndConstraintSpaces

open scoped NNReal BigOperators
noncomputable section
namespace ArithmeticCore.ConstantTuple2
open AuxiliaryTheory AuxiliaryTheory.CoordinateModels.WittPolynomials MvPolynomial
open AuxiliaryTheory.CoordinateModels (LatticeExpression dimensionGain)

section
variable {ι V : Type} [Fintype ι] [DecidableEq ι] (p : ℕ) [Fact p.Prime] (dep : ι → ℕ) (N : ℝ) (y : V → ι → ℤ)
def normalizedIntersectionCodimension (x x' : LatticeExpression (Constraint ι V)) : ℝ :=
  ((Module.finrank (PrimeCoordinates.PrimeFieldClosure p) (expressionSubmodule p dep N y x') : ℝ) -
    Module.finrank (PrimeCoordinates.PrimeFieldClosure p) (expressionSubmodule p dep N y x ⊓
        expressionSubmodule p dep N y x' : Submodule _ _)) /
    Module.finrank (PrimeCoordinates.PrimeFieldClosure p) (TruncatedDual p dep (PrimeCoordinates.PrimeFieldClosure p) N)
end

def PointMorphisms : Prop := ∀ {ι V : Type} [Fintype ι] [DecidableEq ι] (p : ℕ) [Fact p.Prime] (dep : ι → ℕ) (N : ℝ)
    (y : V → ι → ℤ) (x x' x'' : LatticeExpression (Constraint ι V)),
  x.eval (constraintSpace p dep N y) = (expressionSubmodule p dep N y x).dualAnnihilator ∧
  relativeDimensionGain p dep N y x x' = normalizedIntersectionCodimension p dep N y x x' ∧
  0 ≤ relativeDimensionGain p dep N y x x' ∧ relativeDimensionGain p dep N y x x' ≤ 1 ∧
  (expressionSubmodule p dep N y x' ≤ expressionSubmodule p dep N y x → relativeDimensionGain p dep N y x x' = 0) ∧
  relativeDimensionGain p dep N y x x'' ≤ relativeDimensionGain p dep N y x x' + relativeDimensionGain p dep N y x' x'' ∧
  relativeDimensionGain p dep N y x (x' ⊓ x'') ≤ relativeDimensionGain p dep N y x x' + relativeDimensionGain p dep N y x x'' ∧
  relativeDimensionGain p dep N y (x ⊔ x') x'' ≤ relativeDimensionGain p dep N y x x'' + relativeDimensionGain p dep N y x' x''

def DimensionGainOfNonzeroEvaluation : Prop := ∀ {ι V : Type} [Fintype ι] [DecidableEq ι] (p : ℕ) [Fact p.Prime] (dep : ι → ℕ) (N : ℝ)
    (y : V → ι → ℤ) (v : V) (θ : ℝ) (x' : LatticeExpression (Constraint ι V)) (F : CoordPolynomial
        (PrimeCoordinates.PrimeFieldClosure p) dep),
  ev (PrimeCoordinates.PrimeFieldClosure p) dep (integerWittPoint p (PrimeCoordinates.PrimeFieldClosure p) (y v)) F ≠ 0 → 0 < θ →
  (∀ G ∈ weightBelow p dep (PrimeCoordinates.PrimeFieldClosure p) 1 (θ * N), ∃ h : F * G ∈ truncatedSpace p dep
      (PrimeCoordinates.PrimeFieldClosure p) N,
      (⟨F * G, h⟩ : truncatedSpace p dep (PrimeCoordinates.PrimeFieldClosure p) N) ∈ expressionSubmodule p dep N y x') →
  (Module.finrank (PrimeCoordinates.PrimeFieldClosure p) (weightBelow p dep (PrimeCoordinates.PrimeFieldClosure p) 1 (θ * N)) : ℝ) /
      Module.finrank (PrimeCoordinates.PrimeFieldClosure p) (TruncatedDual p dep (PrimeCoordinates.PrimeFieldClosure p) N) ≤
    relativeDimensionGain p dep N y (.atom (.t v Finset.univ θ)) x'

end ArithmeticCore.ConstantTuple2
