/- Reading edition
Defines the jumped height constant from the Vojta bound, verifies its growth property,
proves the effective discriminant-dependent Lang specialization height inequality, and
deduces unbounded specialization conductor over number fields.
-/

import P.Arithmetic.E.EffectiveVojtaBoundsAssemblyPart2
import P.Vojta.E.EffectiveSpecializationHeightReductions
import P.Vojta.R.RootHeightFromQuotientEstimates
import P.Vojta.C.CoordinateHeightViaCommonDenominatorsPart2
import P.Vojta.E.ExplicitLangBoundAssembly
import P.Vojta.U.UnboundedConductorFromSpecialization

namespace ArithmeticCore.EffectiveDiophantineBounds2

open ArithmeticCore ArithmeticCore.V ArithmeticCore.V.Vojta

def heightConstant : ℕ → ℕ := jump2 importedVojtaConst

theorem imported_vojta_const_is_growth : Good importedVojtaConst :=
  (baseBound_properties E.importedConstantZero importedBlockSize uniform_integer_vanishing
      number_field_vanishing_reduction).1.jump_iterate_step_bounded 7

theorem lang_specialization_height_bound : Lang2.SpecializationHeightWithDiscriminant heightConstant (growthValue heightConstant) := by
  have hH := (baseBound_properties E.importedConstantZero importedBlockSize uniform_integer_vanishing number_field_vanishing_reduction).1
  have hle : ∀ b, jump2 (jump2^[3] (importedBaseBound E.importedConstantZero importedBlockSize)) b ≤ importedVojtaConst b := by
    intro b
    rw [← Function.iterate_succ_apply' jump2 3 (importedBaseBound E.importedConstantZero importedBlockSize)]
    exact hH.jump_iterate_mono 4 3 b
  have hS : Lang2.PolynomialSectionHeightBound importedVojtaConst :=
    Lang2.section_height_bound_holds_above size_holds_of_iterated_lift quot_height_bound_holds
        Field.specialization_of_bounded_quotients Lang2.implicit_derivative_height_from_quotient
      Lang2.coordinate_height_reduction hH importedVojtaConst hle
  have hIndexJ : IteratedLift (0 + 1) importedVojtaConst heightConstant := by
    refine ⟨imported_vojta_const_is_growth, fun b => ?_⟩
    rw [zero_add, Function.iterate_one]
    exact le_of_eq (by unfold heightConstant; rfl)
  exact Lang2.specialization_height_from_sections importedVojtaConst heightConstant (IteratedLift.lift hIndexJ) hS vojta_pair_height_bound

theorem unbounded_specialization_conductor : StatementData.UnboundedSpecializationConductor :=
  Lang2.unbounded_conductor_of_height_bound _ _ lang_specialization_height_bound

end ArithmeticCore.EffectiveDiophantineBounds2
