/- Reading edition
Shows that the choice conditions imply the required parameter inequalities and obtains an
exponent at least eight guaranteeing admissible parameters under positivity assumptions.
-/

module

public import P.Auxiliary.C.ConstructionParameterBudgets
import P.Auxiliary.E.ExplicitParameterChoice
import P.Auxiliary.S.SecondStageChoiceInequalities
import P.Auxiliary.F.ForwardParameterCapacityBounds
import P.Auxiliary.C.ChosenFrameAndLayoutVerification

@[expose] public section

namespace AuxiliaryTheory.SignedSumProduct

private theorem Choice.admissible_of_choice {k : ConstParams} {choiceData : AuxConstants} {P : ParameterSet}
    {g : AuxiliaryParameters} (h : Choice k choiceData P g) : Orthogonal2 k choiceData P :=
  ⟨h.one_le_I_one, h.three_le_two_pow_I_one, h.one_le_Co, h.K_mul_Co_le_first_aux_constant, h.first_cubic_bound_le_no,
      h.no_dvd_two_pow_l_succ, h.K_mul_no_le_two_pow_l_succ, h.first_scaled_no_le_D_one, h.one_le_gamma_one,
      h.gamma_one_le_two_pow_I_one, h.first_offset_lt_two_pow_first_width, h.scaled_gamma_one_le_two_pow_l_succ,
      h.first_offset_add_width_le_q_one, h.a_add_thousand_le_q_one, h.l_succ_le_q_one, h.rank_index_count_le_y,
      h.scaled_y_le_two_pow_T_prime,
    h.scaled_sigma_one_le_n_one, h.first_scale_cost_le_first_height, h.first_admissible_scale,
        h.first_combined_count_bound, h.one_le_y, h.D_one_pos, h.D_one_le_D, h.h_le_first_height,
        h.first_height_le_second_height, h.coeffAbsSum2, h.routing_lower_bound, h.routing_index_count_le_two_pow_T,
        h.routing_cost_le_q_mul_overflow, h.overflow_le_bucket_capacity, h.H_succ_le_two_pow_b, h.b_le_T,
        h.ten_pow_eight_le_T, h.b1,
    h.b2, h.first_index_card_le_two_pow_T, h.first_construction_cost_le_size, h.first_size_le_two_pow_T,
        h.one_le_I_two, h.alpha_add_three_le_two_pow_I_two, h.one_le_second_constant, h.scaled_second_constant_le_aux,
        h.second_cubic_bound_le_block_size, h.second_block_size_dvd_two_pow_l_two, h.scaled_block_size_le_two_pow_l_two,
        h.second_scaled_block_le_D_one, h.one_le_gamma_two, h.gamma_two_le_two_pow_I_two,
        h.second_offset_lt_two_pow_second_width, h.one_le_y_two, h.combined_index_card_le_y_two,
        h.scaled_y_two_le_two_pow_T_two,
    h.scaled_sigma_three_le_n_two, h.second_scale_cost_le_second_height, h.second_admissible_scale,
        h.second_combined_count_bound, h.second_scaled_n_two_bound, h.class_counts_le_two_pow_Lambda,
        h.scaled_n_two_lt_two_pow_Lambda, h.q_two_le_two_pow_Lambda, h.scaled_sigma_two_le_sigma_three_mul,
        h.ambient_cost_le_x_two, h.x_two_le_two_pow_T, h.W_zero_mul_scaled_n_two_le_two_pow_T,
        h.c_add_scaled_cost_le_c_two, h.dist2, h.two_pow_d_le_D, h.second_encoding_length_bound,
        h.twice_combined_width_bound,
    h.combined_cost_le_second_height, h.one_le_C_zero, h.scaled_C_zero_add_beta_le_C_zero_aux,
        h.cubic_constant_bound_le_n, h.Delta_le_v_zero_mul_two_pow_T, h.n_pos, h.n_le_T,
        h.scaled_h_le_C_zero_mul_capacity, h.scaled_C_sq_le_C_zero, h.scaled_C_sq_bound_le_C_zero_aux,
        h.constant_sum_mul_n_le_D, h.triple_T_pow_le_two_pow_l_succ, h.scaled_index_count_le_v,
        h.three_quarter_pow_mul_l_capacity_le_v, h.C_two_mul_v_zero_le_v, h.C_two_mul_v_le_two_pow_T,
        h.triple_T_pow_le_combined_count,
    h.ambient_mul_combined_count_le_v, h.three_quarter_pow_mul_count_le_v, h.encoding_length_le_T,
        h.encoding_length_sq_le_z_pow, h.C_three_le_z, h.log_T_add_two_pow_le_lam, h.scaled_n_add_log_sq_le_kt,
        h.W_three_encoding_cost_le_v, h.half_T_encoding_cost_le_v, h.C_three_mul_v_zero_le_v,
        h.z_sq_mul_lam_mul_v_le_two_pow_T, h.two_le_encoding_length, h.chosen_parameters_satisfy_conditions⟩

set_option linter.unusedVariables false in
theorem exists_exponent_for_admissibility (k : ConstParams) (h1 : 1 ≤ k.a) (h2 : 1 ≤ k.e) (h3 : 1 ≤ k.K) : ∃ e',
    8 ≤ e' ∧ ∀ choiceData : AuxConstants, choiceData.e' = e' →
    0 < choiceData.K → ∃ P, Orthogonal2 k choiceData P := by
  obtain ⟨e', hExponentSpec, H⟩ := exists_exponent_for_parameter_choice k h1 h3
  refine ⟨e', hExponentSpec, fun choiceData he _ => ?_⟩
  obtain ⟨P, g, h⟩ := H choiceData he
  exact ⟨P, h.admissible_of_choice⟩

end AuxiliaryTheory.SignedSumProduct
