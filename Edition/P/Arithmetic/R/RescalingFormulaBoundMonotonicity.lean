/- Reading edition
Shows that increasing the weight parameter in a rescaling formula preserves its bound by
retaining the original polynomial witness.
-/

import P.Arithmetic.F.FixedDegreeStageInterpolationFramework

noncomputable section
namespace ArithmeticCore.FixedDegree2
open AuxiliaryTheory.CoordinateModels.WittPolynomials ArithmeticCore.V ArithmeticCore.V.FourPointHypotheses

theorem rescaling_formula_bound_mono : RescalingFormulaBoundMono := by
  intro p _ m K ι _ _ Q D k k' e ε N hk hQ
  obtain ⟨R, hR, hR2⟩ := hQ
  refine ⟨R, mem_weightAtMost_iff.2 fun a ha => (mem_weightAtMost_iff.1 hR a ha).trans (by exact_mod_cast hk), hR2⟩

end ArithmeticCore.FixedDegree2
