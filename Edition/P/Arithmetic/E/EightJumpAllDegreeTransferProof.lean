/- Reading edition
Proves the eight-jump all-degree transfer by successively applying jump growth to a growth
function and invoking imported regularity and lattice results.
-/

import P.Arithmetic.G.GrowthThresholdsForBoxAndFieldBounds
import P.Vojta.A.ArithmeticBoundsGrowthAssembly
import P.Arithmetic.E.EffectiveVojtaBoundsAssembly

namespace ArithmeticCore.ExtendedVars.CombinedExplicitBoundsForm.ExplicitGrowthBounds
open ArithmeticCore ArithmeticCore.V ArithmeticCore.V.Vojta ArithmeticCore.V.Main7

theorem eight_jump_all_degree_transfer_holds : EightJumpAllDegreeTransfer := by
  intro G h₀ hc
  have h₁ := h₀.jump2
  have h₂ := h₁.jump2
  let jump_iterate_property := V.witt_polynomial_inputs_hold
  let lattice := V.lattice_core_holds
  let hIndependent2 := QuotientClosure.hIndependent2 QuotientClosure.period_height_bounds QuotientClosure.exists_ideal_element_place_upper_bound
  let denominator := QuotientClosure.small_height_existence_of_house_bounds QuotientClosure.period_height_bounds
  have wi := h₀.holds_above_succ_of_lift 0 fun _ h => TransferCertificate.witt_vanishing_of_relation_bound _ _ h hc
  have readIdx := h₀.holds_above_succ_of_lift 0 fun _ h => TransferCertificate.explicit_constant_step_holds _ _ h
  have al := h₀.holds_above_succ_of_lift 1 fun _ h => TransferCertificate.multi_point_vanishing_step jump_iterate_property _ _ h (readIdx.at h₀ 1)
  have sp := h₀.holds_above_succ_of_lift 0 fun _ h => TransferCertificate.specialization_height_bound_of_lift _ _ h
  have sh := h₀.holds_above_succ_of_lift 0 fun _ h => (TransferCertificate.residues_and_rows_of_lattice_indep lattice _ _ h).2
  have st := h₁.holds_above_jump_of_iterated_lift fun _ h => TransferCertificate.iterated_lift_relation_step hIndependent2 _ _ h ((wi.next h₀).at h₁ 0)
    ((al.next h₀).at h₁ 0) ((sh.next h₀).at h₁ 0) ((sp.next h₀).at h₁ 0)
  replace sp := (sp.next h₀).next h₁
  have rj := h₁.holds_above_jump_of_iterated_lift fun _ h => TransferCertificate.hensel_root_step_holds _ _ h
  have ws := h₁.holds_above_jump_of_iterated_lift fun _ h => TransferCertificate.root_derivative_power_sum_bound _ _ h
  have he := h₂.holds_above_succ_of_lift 0 fun _ h => quot_height_bound_holds _ _ h
  have re := h₂.holds_above_succ_of_lift 0 fun _ h => (TransferCertificate.residues_and_rows_of_lattice_indep lattice _ _ h).1
  have killing_inv_mul := h₂.holds_above_succ_of_lift 0 fun _ h => TransferCertificate.quantitative_step_holds jump_iterate_property _ _ h
  have hMeasA2 := h₂.holds_above_succ_of_lift 1 fun _ h => TransferCertificate.lifting_bound_of_transfer_ingredients _ _ h (killing_inv_mul.at h₂ 1) (sp.at h₂ 1) (st.at h₂ 1)
  have hMeetEq := h₂.holds_above_succ_of_lift 1 fun _ h => TransferCertificate.small_height_transfer_step hIndependent2 denominator _ _ h (re.at h₂ 1)
  have hyPolar := h₂.holds_above_succ_of_lift 0 fun _ h => TransferCertificate.bounded_quotient_of_degree_one _ _ h
  have pairing2 := h₂.holds_above_succ_of_lift 0 fun _ h => TransferCertificate.specialization_step_holds jump_iterate_property _ _ h (sp.at h₂ 0)
  have hZero5 := h₂.holds_above_succ_of_lift 2 fun _ h => TransferCertificate.degree_one_assembly_holds denominator _ _ h (hMeasA2.at h₂ 2) (hMeetEq.at h₂ 2) (hyPolar.at h₂ 2)
    (pairing2.at h₂ 2) (sp.at h₂ 2) (he.at h₂ 2)
  have tr := h₂.holds_above_succ_of_lift 0 fun _ h => TransferCertificate.witt_evaluation_bound_of_span_laws _ _ h (rj.at h₂ 0)
  have hDistLe6 := h₂.holds_above_succ_of_lift 0 fun _ h => TransferCertificate.power_sum_auxiliary_of_lift _ _ h
  have fd := h₂.holds_above_succ_of_lift 1 fun _ h => TransferCertificate.auxiliary_witt_transfer_step_holds PeriodRepresentation.coord_dual_of_trivial_polynomial _ _ h (tr.at h₂ 1)
  have pf := h₂.holds_above_succ_of_lift 3 fun _ h => TransferCertificate.local_unit_bound_assembly_holds TransferCertificate.auxiliary_height_transfer _ _ h (ws.at h₂ 3) (hDistLe6.at h₂ 3)
    (fd.at h₂ 3) (hZero5.at h₂ 3)
  have top : HoldsAbove (jump2^[3] G) fun G' => TransferCertificate.PeriodTransferForDegrees G' fun _ => True := pf.next h₂
  simpa only [← Function.iterate_add_apply] using holds_above_iterated_jump (h₀.jump_iterate_step_bounded 3) top 5

end ArithmeticCore.ExtendedVars.CombinedExplicitBoundsForm.ExplicitGrowthBounds
