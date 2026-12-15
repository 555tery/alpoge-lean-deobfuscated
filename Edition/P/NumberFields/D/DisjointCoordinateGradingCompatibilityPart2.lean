/- Reading edition
Establishes fixed polar membership and singleton support for coordinate lines and
hyperplanes, then uses disjointness to prove compatibility of the two coordinate gradings.
-/

import P.NumberFields.C.CrossLevelFiltrationEstimatesPart2
import P.NumberFields.C.CoordinateHyperplaneRepresentationPart2

open scoped NNReal
noncomputable section
namespace ArithmeticCore.NumberFields.AuxiliaryEstimates
open AuxiliaryTheory AuxiliaryTheory.EffectiveMixedShimuraModelForm MetricCone AuxiliaryTheory.CoordinateModels
    ArithmeticCore.NumberFields
open AuxiliaryTheory.PrimeCoordinates (PrimeFieldClosure LevelVector LinearGroup basisVector ResidueClosureModel
    WeightedSupportSystem Core)

namespace CrossLevelOppositeCompatibility
open PrimeCoordinates

variable {p : ℕ} [Fact p.Prime] [NeZero p] {W : ResidueClosureModel p} [W.IsDense] {D : WeightedSupportSystem W}
    (S : Scheme2 D) {U : Set ℝ}
  {lam : ℝ≥0}

omit [NeZero p] in
theorem basis_line_fixed_polar_and_support (ok : withinBounds p (indicatorWeight U) lam) (m : ℕ) (ι : ℕ ↪ ℕ) (l : ℕ) :
    InFixedPolar (S.extendedRep (indicatorWeight U) lam ι (toFamily2 (basisVector l : LevelVector p m))) ∧
      SupportedOn {pairIndex p m ι l} (S.extendedRep (indicatorWeight U) lam ι (toFamily2 (basisVector l : LevelVector p m))) := by
  have e : toFamily2 (basisVector l : LevelVector p m) = CoordinateModels.linearCombo (basisVector l) (m +
      1) := by simp [toFamily2, CoordinateModels.linearCombo]
  have hStepEq := S.up_symmetric ok.pf (le_refl (m + 1))
  rw [e, S.extendedRep_of_fg (linePoint_fg _ _), S.finiteBlockFiltration_linePoint ok.pf basisVector_is_basis_image le_rfl]
  exact ⟨hStepEq.outputNode _ nondegenerate_basis,
    (hStepEq.eqv.perm_apply_eq_of_fixes_torsion (nondegenerate_basis (ι := ι) (l :=
        l))).supported_on_of_depends_on (basis_form_dependsOn_of_mem (Finset.mem_singleton_self _))⟩

theorem hyp_fixed_polar_and_support (hU : IsOpen U) (hI : U ⊆ admissibleWindow p) (ok : withinBounds p
    (indicatorWeight U) lam) (m : ℕ) (ι : ℕ ↪ ℕ)
    (l : ℕ) : InFixedPolar (S.extendedRep (indicatorWeight U) lam ι (hyp (1 : LinearGroup p m) l)) ∧
      SupportedOn {pairIndex p m ι l} (S.extendedRep (indicatorWeight U) lam ι (hyp (1 : LinearGroup p m) l)) :=
  ⟨(S.extendedRep_polar_supported ok (.inr (cofinite_hyp 1 l))).1, (coordinate_filtration_renaming p W D S U lam m ι l hU hI ok).2⟩

omit [NeZero p] in
theorem cancels_on_steps_of_disjoint_support {I I' : Finset CoordSlot} (hd : Disjoint I I') (N : GradingRep W.M) (hu : SupportedOn I N.up)
    (hd' : SupportedOn I N.down2) {z : W.M.F} (hz : InFixedPolar z) (on : SupportedOn I' z) :
        Filtration2.CancelsOnSteps N.up N.down2 z := by
  rw [N.of_equiv2.compatible_iff_inner_add_eq_zero, gram_eq_zero_of_disjoint_support hd.symm hz on hu,
      gram_eq_zero_of_disjoint_support hd.symm hz on hd', add_zero]

end CrossLevelOppositeCompatibility

open PrimeCoordinates CrossLevelOppositeCompatibility in
theorem coordinate_gradings_commute : CrossLevelOppositeCompatibility := by
  intro p _ _ W _ D S U lam m hU hI ok o _ ι N N' hu hd hu' hd'
  have ne : Disjoint ({pairIndex p m ι 1} : Finset CoordSlot) {pairIndex p o ι 0} := by
    refine Finset.disjoint_singleton.2 fun e => ?_
    have := ι.injective (congrArg Prod.snd e)
    exact one_ne_zero this
  have bu := basis_line_fixed_polar_and_support S ok m ι 1
  have hFixedPolarM := hyp_fixed_polar_and_support S hU hI ok m ι 1
  have hAuxO := basis_line_fixed_polar_and_support S ok o ι 0
  have hFixedPolarO := hyp_fixed_polar_and_support S hU hI ok o ι 0
  rw [← hu, ← hd] at *
  rw [← hu', ← hd'] at *
  refine ⟨fun b => ?_, fun i j => ?_⟩
  · cases b
    exacts [N'.of_equiv2, N.of_equiv2]
  · cases i <;> cases j <;> simp only [Bool.false_eq_true, ↓reduceIte]
    · exact ⟨N'.of_equiv2.compatible_left, N'.of_equiv2.compatible_right⟩
    · exact ⟨cancels_on_steps_of_disjoint_support ne.symm N' hAuxO.2 hFixedPolarO.2 bu.1 bu.2,
        cancels_on_steps_of_disjoint_support ne.symm N' hAuxO.2 hFixedPolarO.2 hFixedPolarM.1 hFixedPolarM.2⟩
    · exact ⟨cancels_on_steps_of_disjoint_support ne N bu.2 hFixedPolarM.2 hAuxO.1 hAuxO.2,
        cancels_on_steps_of_disjoint_support ne N bu.2 hFixedPolarM.2 hFixedPolarO.1 hFixedPolarO.2⟩
    · exact ⟨N.of_equiv2.compatible_left, N.of_equiv2.compatible_right⟩

end ArithmeticCore.NumberFields.AuxiliaryEstimates
