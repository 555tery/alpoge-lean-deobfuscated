/- Reading edition
States that enlarging the coordinate set preserves translated weight membership when the
integer centers agree modulo the prescribed prime powers on the original set.
-/

import P.Arithmetic.I.IntegerVanishingAndConstraintSpaces

open scoped NNReal BigOperators
noncomputable section
namespace ArithmeticCore.ConstantTuple2
open AuxiliaryTheory AuxiliaryTheory.CoordinateModels.WittPolynomials MvPolynomial
open AuxiliaryTheory.CoordinateModels (LatticeExpression dimensionGain)

def TranslatedWeightCongruenceMonotonicity : Prop := ∀ {ι : Type} [Fintype ι] [DecidableEq ι] (p :
    ℕ) [Fact p.Prime] (dep : ι → ℕ) (y y' : ι → ℤ)
    (T T' : Finset ι) (θ : ℝ), (∀ l ∈ T, y l ≡ y' l [ZMOD (p : ℤ) ^ dep l]) → T ⊆ T' →
  translatedWeightAbove dep (PrimeCoordinates.PrimeFieldClosure p) (integerWittPoint p
      (PrimeCoordinates.PrimeFieldClosure p) y) (indicatorWeight2 T) θ ≤
    translatedWeightAbove dep (PrimeCoordinates.PrimeFieldClosure p) (integerWittPoint p
        (PrimeCoordinates.PrimeFieldClosure p) y') (indicatorWeight2 T') θ

end ArithmeticCore.ConstantTuple2
