/- Reading edition
Proves that a finite renaming matching the coordinate forms of two primitive vectors
carries their extended line representations to one another.
-/

import P.NumberFields.S.SwapBasedOrbitLineRenamingPart2

open scoped NNReal BigOperators
noncomputable section
namespace ArithmeticCore.NumberFields.AuxiliaryEstimates.ProjectiveLineIndex
open AuxiliaryTheory AuxiliaryTheory.EffectiveMixedShimuraModelForm MetricCone AuxiliaryTheory.CoordinateModels
    ArithmeticCore.NumberFields
open AuxiliaryTheory.PrimeCoordinates (PrimeFieldClosure LevelVector LinearGroup basisVector ResidueClosureModel
    WeightedSupportSystem Core)

private theorem renaming_smul_extendedRep_line {p : ℕ} [Fact p.Prime] {W : ResidueClosureModel p} [W.IsDense]
    {D : WeightedSupportSystem W} (S : Scheme2 D)
    {U : Set ℝ} {lam : ℝ≥0} {m : ℕ} (ok : withinBounds p (indicatorWeight U) lam) (ι : ℕ ↪ ℕ) (h :
        finiteRenamingGroup) {a : LevelVector p m} (ha : IsPrimitive2 a)
    {j : ℕ} (hj : j ≤ m + 1) :
    h • S.extendedRep (indicatorWeight U) lam ι (linearCombo a j) = S.G (indicatorWeight U) (m + 1) j (rename2 h (coordForm ι a)) := by
  rw [S.extendedRep_of_fg (linePoint_fg a j), S.finiteBlockFiltration_linePoint ok.pf ha hj,
      (S.up_symmetric ok.pf hj).eqv h _ (nondegenerate_of_primitive ha)]

theorem renaming_line_compatibility : RenamingLineCompatibility := by
  intro p _ _ W _ D S U lam m _ _ ok ι h a a' j ha ha' hj hIndex
  rw [renaming_smul_extendedRep_line S ok ι h ha hj, hIndex]
  exact ((one_smul _ _).symm.trans (renaming_smul_extendedRep_line S ok ι 1 ha' hj)).symm

end ArithmeticCore.NumberFields.AuxiliaryEstimates.ProjectiveLineIndex
