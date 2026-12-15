/- Reading edition
States existence of a family of truncated duality maps over the residue closure for which
every Witt character polynomial satisfies the translated duality condition.
-/

import P.NumberFields.W.WittCharacterDualityCriteria
import P.NumberFields.W.WittDualityAndLatticeComparisonReductionsPart3

noncomputable section
namespace ArithmeticCore.NumberFields.CMFieldProperties2.WittCharacterDuality
open AuxiliaryTheory.CoordinateModels.WittPolynomials ArithmeticCore.NumberFields

def TranslatedWittCharacterDuality : Prop := ∀ (p : ℕ) [Fact p.Prime] {ι : Type} [Fintype ι] [DecidableEq ι] (dep : ι → ℕ)
  (c : ℕ → ℕ), IsWittCharacterSequence p c → ∃ π : ∀ N : ℝ,
      CoordPolynomial (AuxiliaryTheory.PrimeCoordinates.PrimeFieldClosure p)
      dep →ₗ[AuxiliaryTheory.PrimeCoordinates.PrimeFieldClosure p] TruncatedDual p dep
      (AuxiliaryTheory.PrimeCoordinates.PrimeFieldClosure p) N,
    WittDualityData p dep (AuxiliaryTheory.PrimeCoordinates.PrimeFieldClosure p) π (integerCharacterPolynomial p dep c
        (AuxiliaryTheory.PrimeCoordinates.PrimeFieldClosure p)) ∧
      ∀ y : ι → ResidueClosureWittVectors p, IsTranslatedDualityElement π (wittCharacterProduct dep c
          (AuxiliaryTheory.PrimeCoordinates.PrimeFieldClosure p) y) y

end ArithmeticCore.NumberFields.CMFieldProperties2.WittCharacterDuality
