/- Reading edition
Combines preservation of finite basic filtrations, integer steps, and degree under
extension to establish the required labeled graded family condition.
-/

import P.NumberFields.B.BoxDefectStatementsCopy

open scoped NNReal BigOperators
noncomputable section
namespace ArithmeticCore.NumberFields.BoxEstimates
open AuxiliaryTheory AuxiliaryTheory.EffectiveMixedShimuraModelForm MetricCone NumberField HeightElimination ArithmeticCore.NumberFields ArithmeticCore.NumberFields.SlopeEstimates

namespace BaseGradedFamilyBound

variable (A : LocalExpansionData)

theorem extend_filtration_step (y : A.A₀.M.F) (a : ℝ) : (A.B.extendFiltration y).step a = A.B.ext (y.step a) := rfl

theorem is_finite_basic_extend_filtration {y : A.A₀.M.F} (hy : A.A₀.isFiniteBasic y) : A.isFiniteBasic (A.B.extendFiltration y) := by
  refine ⟨(hy.1.image A.B.ext).subset ?_, fun a => ?_⟩
  · rintro _ ⟨a, rfl⟩
    exact ⟨y.step a, ⟨a, rfl⟩, rfl⟩
  · rw [extend_filtration_step]
    exact A.B.ext_pred _ (hy.2 a)

theorem is_integer_step_extend_filtration {y : A.A₀.M.F} {R : ℕ} (h : LocalModels.IsIntegerStep y R) : LocalModels.IsIntegerStep (A.B.extendFiltration y) R :=
  ⟨fun a => congrArg A.B.ext (h.1 a), (congrArg A.B.ext h.2.1).trans A.B.ext_top,
    (congrArg A.B.ext h.2.2).trans (Filtration2.map_bot_of_val_eq A.B.ext A.B.dim_ext2)⟩

theorem degree_extend_filtration {y : A.A₀.M.F} (hy : A.A₀.isFiniteBasic y) : A.D (A.B.extendFiltration y) = A.d₀.D y := by
  simp only [LocalExpansionData.D, DegreeTheory.D, LocalExpansionData.indexWeight, extend_filtration_step]
  congr 1
  exact MeasureTheory.integral_congr_ae (Filter.Eventually.of_forall fun a =>
      A.dg.hDegExt _ (hy.2 a))

end BaseGradedFamilyBound

theorem extension_labeled_graded_family : BaseGradedFamilyBound := fun A _ _ hy h =>
  ⟨BaseGradedFamilyBound.is_finite_basic_extend_filtration A hy, BaseGradedFamilyBound.is_integer_step_extend_filtration A h, (BaseGradedFamilyBound.degree_extend_filtration A hy).le⟩

end ArithmeticCore.NumberFields.BoxEstimates
