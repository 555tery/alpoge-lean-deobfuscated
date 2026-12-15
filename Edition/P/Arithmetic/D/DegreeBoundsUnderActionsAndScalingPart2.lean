/- Reading edition
Shows that modular actions preserve finiteness, integer step size and degree, while
natural scaling multiplies the step size and bounds degree proportionally.
-/

import P.Arithmetic.D.DegreeTransferReductionStatementsPart2

open scoped NNReal

namespace ArithmeticCore.E.DegreeCompatible.isWindowWeight.ActiveKeysBounded
open AuxiliaryTheory ArithmeticCore.E ArithmeticCore.E.DegreeCompatible

theorem modular_action_preserves_degree : DegreeRenamingInvariance := by
  intro A d y R g hF hI
  exact ⟨hF.modularAction g, AuxiliaryTheory.EffectiveMixedShimuraModelForm.FiltrationApproximation.isIntegerStep_modularAction
      hI g, d.D_modularAction g hF⟩

theorem nat_smul_degree_le : DegreeNatScalingBound := by
  intro A d y R k hF hI
  refine ⟨hF.smul _, hI.smul k, le_of_eq ?_⟩
  have h := d.D_smul_translate (k : ℝ≥0) 0 y
  rw [AuxiliaryTheory.Filtration2.translate_zero] at h
  rw [h, NNReal.coe_natCast]

theorem modular_action_of_combined_laws : DegreeRenamingReduction := fun _ _ => modular_action_preserves_degree

theorem nat_smul_of_combined_laws : DegreeNatScalingReduction := fun _ _ => nat_smul_degree_le

end ArithmeticCore.E.DegreeCompatible.isWindowWeight.ActiveKeysBounded
