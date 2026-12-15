/- Reading edition
Defines degree-indexed families of subspaces, stability and saturation under
multiplication by linear forms, a saturation operation, and a decimation pullback via
residue selection matrices.
-/

module

public import P.Auxiliary.C.CoordinateFiltrationsAndSupportBounds
public import P.Auxiliary.S.SymmetricPowersAndProjectiveCharts

@[expose] public section

open MeasureTheory Filter Topology Polynomial
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace AuxiliaryTheory
open MetricCone CompleteCATZeroSpace
namespace LocalModels
variable {K : Type} [Field K] {M : FiniteRankModel.{0} K}

abbrev StructuralData (M : FiniteRankModel.{0} K) := ∀ e : ℕ, M.Sub (Fin e)
def StructuralData.IsShiftStable (a : StructuralData M) : Prop := ∀ α β e, (a e).map (shiftMatrix α β e) ≤ a (e + 1)
def StructuralData.IsSaturated2 (a : StructuralData M) : Prop := ∀ α β e, (α, β) ≠ 0 → (a (e + 1)).comap2 (shiftMatrix α β e) = a e
def StructuralData.saturation2 (a : StructuralData M) : StructuralData M := fun e =>
  ⨆ (m : ℕ) (l : Fin m → K × K) (_ : ∀ i, l i ≠ 0),
    (a (e + m)).comap2 (multMatrix (∏ i, (C (l i).1 * X + C (l i).2)) e (e + m))
def representativeOrZero (K : Type) [Field K] (q r e : ℕ) : Matrix (Fin ((e + q - 1 - r) / q)) (Fin e) K :=
  fun j i => if (i : ℕ) = q * j + r then 1 else 0
def StructuralData.pull (q : ℕ) (a : StructuralData M) : StructuralData M := fun e => ⨅ r : Fin q,
    (a _).comap2 (representativeOrZero K q r e)
end LocalModels
end AuxiliaryTheory
