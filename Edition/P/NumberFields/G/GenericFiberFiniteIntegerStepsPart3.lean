/- Reading edition
Shows that away from the specified integer points, a saturated filtration has a finite
basic generic fiber with integer steps of radius kR.
-/

import P.NumberFields.G.GenericFiberFinitenessAndDegreeStatements

open scoped NNReal BigOperators
noncomputable section
namespace ArithmeticCore.NumberFields.BoxEstimates.GenericFiberDegreeEstimates
open AuxiliaryTheory AuxiliaryTheory.EffectiveMixedShimuraModelForm MetricCone NumberField HeightElimination
    ArithmeticCore.NumberFields ArithmeticCore.NumberFields.SlopeEstimates AuxiliaryTheory.LocalModels

namespace GenericFiberFiniteIntegerStep
variable {A : LocalExpansionData} {k R H : ℕ} {N : Fin k → ℤ} {z : Fin k → A.M.F}

theorem agreeOff (C : A.SaturatedFiltration k R H N z) {s : A.CoordPolynomial} (hs : ∀ v, s ≠ N v) : C.E.IsAdapted ((s : A.F), 1) := by
  refine ⟨fun h => one_ne_zero (congrArg Prod.snd h), fun v => ?_⟩
  have e : C.E.ratio_scalar_descends v ((s : A.F), 1) = (s : A.F) - (N v : A.F) := by
    simp [LocalModels.Data2.ratio_scalar_descends, C.E.cast v, C.mappedLift v, intMatrixCast,
        ClassWordReduction.branchSpace, sub_eq_add_neg]
  rw [e, sub_ne_zero]
  exact fun h => hs v (RingOfIntegers.coe_injective (by simpa using h))

theorem fin (C : A.SaturatedFiltration k R H N z) {s : A.CoordPolynomial} (hs : ∀ v, s ≠ N v) : A.isFiniteBasic (C.eval2 s) := by
  have hp := agreeOff C hs
  rw [LocalExpansionData.SaturatedFiltration.eval2, ← C.E.supportFiltration_eval_of_adapted hp]
  refine ⟨(C.E.generated_steps_finite_range.image (·.eval2 ((s : A.F), 1))).subset
    (Set.range_subset_iff.2 fun a => ⟨_, ⟨a, rfl⟩, rfl⟩), fun a => ?_⟩
  rw [LocalModels.Data2.supportFiltration_eval_step, C.E.eval_generatedFamily_eq_diagonal _ hp.1]
  exact SubmoduleModel.Generated.map _ (C.E.word_saturatedFamily_and_sections (fun v => (C.E.fin v).2) _ _).1

theorem isIntegerStep_even_smul (C : A.SaturatedFiltration k R H N z) {s : A.CoordPolynomial} (hs : ∀ v, s ≠ N v) :
    LocalModels.IsIntegerStep (C.eval2 s) (k * R) := by
  have hp := agreeOff C hs
  have hR : C.E.degree2 = k * R := by simp [LocalModels.Data2.degree2, C.range]
  rw [LocalExpansionData.SaturatedFiltration.eval2, ← C.E.supportFiltration_eval_of_adapted hp, ← hR]
  exact C.E.supportFiltration_eval_boundedBy hp.1

end GenericFiberFiniteIntegerStep

theorem generic_fiber_finite_integer_step : GenericFiberFiniteIntegerStep := fun _ _ _ _ _ _ C _ hs =>
    ⟨GenericFiberFiniteIntegerStep.fin C hs, GenericFiberFiniteIntegerStep.isIntegerStep_even_smul C hs⟩

end ArithmeticCore.NumberFields.BoxEstimates.GenericFiberDegreeEstimates
