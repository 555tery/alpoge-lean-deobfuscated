/- Reading edition
Defines a level function as a weighted box sum of interval model generators over a finite
parameter set, and the complementary level function given by weighted digit sums of one
minus window indicators.
-/

module

public import P.PrimeCoordinates.I.IntervalDimensionRowInterpolation

@[expose] public section

open scoped NNReal BigOperators
noncomputable section
namespace AuxiliaryTheory.PrimeCoordinates
open MetricCone
variable {p : ℕ} [Fact p.Prime] {W : ResidueClosureModel p} {D : WeightedSupportSystem W} {n : ℕ} {η : ℝ} {Λ : Finset ℝ}

def weightedGeneratorSum (T : ∀ l : Λ, IntervalDimensionModel D n η l) (a : Λ × Fin n → ℝ≥0) : LevelFunction W n := fun E =>
  coneSum Finset.univ fun q : Λ × Fin n => a q • (T q.1).G (q.2 + 1) E
def complementWindowLevel (D : WeightedSupportSystem W) (n : ℕ) (η : ℝ) (Λ : Finset ℝ) : LevelFunction W n := weightedDigitConeSum D n fun _ => 1 - ∑ l ∈ Λ, windowIndicator η l

end AuxiliaryTheory.PrimeCoordinates
