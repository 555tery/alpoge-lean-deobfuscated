/- Reading edition
Proves that inclusion of the underlying open intervals orders the corresponding generators
at every level under the stated interval hypotheses.
-/

module
public import P.PrimeCoordinates.I.IntervalDimensionRowInterpolation
import P.CoordinateModels.M.MonotonicityOfProjectedComplements
import P.CoordinateModels.N.NestedWindowLiftComparison

@[expose] public section
open MeasureTheory
open scoped NNReal
noncomputable section
namespace AuxiliaryTheory.CoordinateModels
open MetricCone PrimeCoordinates
variable {p : ℕ} [Fact p.Prime] {W : ResidueClosureModel p} {D : WeightedSupportSystem W} {η l η' l' : ℝ} [W.IsDense]

theorem val_add_le (h : PrimeCoordinates.Orthogonal2 p η l) (h' : PrimeCoordinates.Orthogonal2 p η' l') (sub :
    joinShiftedUnit η' l' ⊆ joinShiftedUnit η l) (L : OrderedLevels D η l)
    (L' : OrderedLevels D η' l') (j : ℕ) : Le (L'.G j) (L.G j) := by
  induction j with
  | zero =>
    rw [L.zero, L'.zero]
    exact fun _ _ _ => rfl
  | succ j ih => exact LevelFunctionOrder.le_pointInsertion h h' (L.good j) (L'.good j) ih sub (L.good (j + 1)) (L.step j) (L'.step j)

end AuxiliaryTheory.CoordinateModels
