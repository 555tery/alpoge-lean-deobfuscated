/- Reading edition
Defines a filtration by applying a Witt frame combination to sheared identity rows with
paired weights determined by a finite coordinate set.
-/

import P.NumberFields.W.WittDualityAndLatticeComparisonReductionsPart2
import P.CoordinateModels.P.ProductsOfWittTranslationUnits
import P.CoordinateModels.C.CommutingProductsOverGradings

open scoped NNReal BigOperators
noncomputable section
namespace ArithmeticCore.NumberFields.CMFieldProperties2.GaussianWittApproximation
open AuxiliaryTheory AuxiliaryTheory.EffectiveMixedShimuraModelForm AuxiliaryTheory.CoordinateModels
    AuxiliaryTheory.CoordinateModels.AuxiliaryEstimate ArithmeticCore.NumberFields

variable {p : ℕ} [Fact p.Prime] [NeZero p] {W : PrimeCoordinates.ResidueClosureModel p} {n : ℕ} {ι : Type} [Fintype ι] [DecidableEq ι]
  {dep : ι → ℕ}

def shearedIndicatorCone (ξ : WittFrameCombination W n) (E : G.IsPlaneNorm dep → SampleDomain → ZMod (p ^ n)) (y : ι →
    ResidueClosureWittVectors p)
    (T : Finset (WittPolynomials.CoordIndex dep)) : W.M.F :=
  ξ E (Matrix.of (G.survives dep y fun α => Pi.single α 1)) (G.wt dep (ratIndicator T) 0)

end ArithmeticCore.NumberFields.CMFieldProperties2.GaussianWittApproximation
