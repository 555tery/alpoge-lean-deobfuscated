/- Reading edition
Constructs a measurable equivalence from a finite renaming and uses measure preservation
to show that simultaneous renaming preserves disagreement bounds.
-/

import P.Arithmetic.I.IntegerCoordinateApproximationLaws

open MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace ArithmeticCore.E.CoordIndex
open AuxiliaryTheory AuxiliaryTheory.EffectiveMixedShimuraModelForm ArithmeticCore.E

def renamingMeasurableEquiv (g : finiteRenamingGroup) : SampleDomain ≃ᵐ SampleDomain where
  toEquiv := g.1.symm
  measurable_toFun := measurable_renaming g⁻¹
  measurable_invFun := measurable_renaming g

theorem disagreement_rename : disagreementRenaming := by
  intro σ _ Z Z' π g _ _ h
  have hP : pairConsistencyIndicator.map (renamingMeasurableEquiv g) = pairConsistencyIndicator := map_renaming_eq_self g⁻¹
  have hs : {ω | ∃ α, renameFamily2 g Z α ω ≠ renameFamily2 g Z' α ω} =
      (renamingMeasurableEquiv g) ⁻¹' {ω | ∃ α, Z α ω ≠ Z' α ω} := rfl
  have he : pairConsistencyIndicator.real ((renamingMeasurableEquiv g) ⁻¹' {ω | ∃ α, Z α ω ≠ Z' α ω}) =
      pairConsistencyIndicator.real {ω | ∃ α, Z α ω ≠ Z' α ω} := by
    simp only [Measure.real]
    rw [← (renamingMeasurableEquiv g).map_apply, hP]
  unfold IsAdapted prob at h ⊢
  rw [hs, he]
  exact h

end ArithmeticCore.E.CoordIndex
