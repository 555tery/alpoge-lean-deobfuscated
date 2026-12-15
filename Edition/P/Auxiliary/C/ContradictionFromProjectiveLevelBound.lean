/- Reading edition
Shows the diagonal and permutation approximation hypotheses cannot both hold, using the
resulting reduction parameters, an injective routing and the contradiction from cell
counts.
-/

module

public import P.Auxiliary.F.FlatFrameIntervalsAndBoxBounds

@[expose] public section

namespace AuxiliaryTheory.SignedSumProduct
open Finset FiniteConstructions Classical
open TensorRestrictions (BinaryVector)
open W (F)
open Comp (DependsOnOneCoord binaryEncode binaryDecode binaryEncode_binaryDecode binaryEncode_lt_two_pow
    binaryEncode_injective binaryEncode_eq_sum)
open Fintype (card)
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section

open DecodeBudget

theorem off_lines_criterion (h₁ : DiagonalApproximationHypothesis) (h₂ : PermutationApproximationHypothesis) : False := by
  obtain ⟨a, e, K, n₀, a1, e1, K1, L⟩ := importedProjectiveLevelBound h₁ h₂
  obtain ⟨cp, hp⟩ := exists_injective_bucket_routing
  obtain ⟨e', hExt, par⟩ := exists_exponent_for_admissibility ⟨a, e, K, n₀, cp⟩ a1 e1 K1
  obtain ⟨x, c, c₂, C, c2, hCPowLeX, hConstThree, slotLabels, xC, W⟩ := exists_expansion_constants e'
  have hC8LeX : c ^ 8 ≤ x := (Nat.pow_le_pow_right (by omega) hExt).trans hCPowLeX
  obtain ⟨C₁, hC1⟩ := squareThickening c2 hC8LeX slotLabels xC hConstThree W
  obtain ⟨C₂, X⟩ := log_stage_bound_of_uniform_spread (c2.trans ((Nat.le_self_pow (by omega) c).trans hC8LeX)) hC1
  obtain ⟨C₃, Y⟩ := exists_uniform_box_bound (by omega) c2 hCPowLeX slotLabels xC hConstThree W hC1
  obtain ⟨n₁, β, K', K0, q⟩ := exists_witness_above_cubic_threshold h₁ (x + 1)
  obtain ⟨P, h⟩ := par ⟨e', x, C, C₂, C₃, n₁, β, K'⟩ rfl K0
  obtain ⟨φ, hφ⟩ := q _ _ _ h.x1 h.scaled_C_zero_add_beta_le_C_zero_aux h.cubic_constant_bound_le_n
  obtain ⟨ε⟩ := nonempty_binary_prod_add_equiv P.T' (P.l + 1)
  obtain ⟨ψ, p1, p2⟩ := hp P.T (P.H + 1) P.π P.q P.b P.baseScale2 h.l1 P.H.succ_pos h.H_succ_le_two_pow_b h.b_le_T h.routing_lower_bound
    (le_trans (by omega) h.routing_index_count_le_two_pow_T) h.routing_cost_le_q_mul_overflow h.overflow_le_bucket_capacity
  obtain ⟨cn⟩ := Function.Embedding.nonempty_of_card_le (α := Fin (P.H + 1) × Fin P.π ⊕ Fin P.firstRadius × Bool ⊕ Fin P.layoutScale)
    (β := BinaryVector P.T) (by simpa [add_assoc] using h.routing_index_count_le_two_pow_T)
  have c0 : card Val.empty2.Index7 = 0 := Fintype.card_eq_zero_iff.2 (inferInstanceAs (IsEmpty Empty))
  have cf : card (@LocalRelation Val.empty2) = 6561 := by rw [card_relations, c0]; rfl
  obtain ⟨V₁, E, v1, v2, v3, -, hEdges, v6, hTail⟩ := L Val.empty2 P.D₁ 1 (P.l + 1) P.I₁ P.Co P.coefficientScale P.no (a *
      P.I₁ + 1) P.γ₁ P.zetaEq
    Val.empty_withinBounds h.one_le_I_one h.three_le_two_pow_I_one h.one_le_Co h.K_mul_Co_le_first_aux_constant
        h.first_cubic_bound_le_no h.no_dvd_two_pow_l_succ h.K_mul_no_le_two_pow_l_succ h.first_scaled_no_le_D_one
        h.one_le_gamma_one h.gamma_one_le_two_pow_I_one le_rfl (cf ▸ h.first_offset_lt_two_pow_first_width)
  have hCardRank : card (P.toLayout ⟨a, e, K, n₀, cp⟩ ε ψ cn).Place2 = 2 ^ (P.l + 1) * ((P.H + 1) * P.π + P.layoutScale) := by simp
  refine false_of_approximation_and_cells (h.fin ε ψ cn φ fun v =>
      (hφ.1 v).trans (by exact_mod_cast h.constant_sum_mul_n_le_D)) (E := E) p1
    (fun Kv _ => by simpa using p2 Kv) (fun z => ⟨(norm_antitone_denominator h.D_one_pos h.D1 _).trans (hEdges z).1,
        (hEdges z).2⟩) (fun f hf => ?_)
    fun j => gradedFamily h L X Y K0 hφ v1 v2 (by rwa [c0, Nat.zero_add] at v3)
        (v6 P.q₁ h.scaled_gamma_one_le_two_pow_l_succ (cf ▸ h.first_offset_add_width_le_q_one) h.a_add_thousand_le_q_one
        h.l_succ_le_q_one) ε ψ cn j
  exact eval_of_tagged_product_expansion (𝓛 := P.toLayout ⟨a, e, K, n₀, cp⟩ ε ψ cn) (P := ⟨P.Frame2 _, P.firstScale, 1, 1, P.c₁, P.σ₁⟩)
    (hTail P.T' P.T P.y P.n₁ P.σ₁ ε _ _ (cond · (16 * a * 2 ^ (a * P.I₁) * P.n₁) (2 ^ P.T * ((P.H + 1) * card P.BlockIndex))) h.one_le_y
      (hCardRank ▸ h.rank_index_count_le_y) rfl h.scaled_y_le_two_pow_T_prime h.scaled_sigma_one_le_n_one h.D1 rfl
          (frame_flat_initial h) h.first_scale_cost_le_first_height h.first_admissible_scale
          (hCardRank ▸ h.first_combined_count_bound)
      (Nat.le_mul_of_pos_right _ (by positivity)) f hf) le_rfl (by simp) h.b1 h.b2
          (by positivity) h.first_index_card_le_two_pow_T h.H_succ_le_two_pow_b h.ten_pow_eight_le_T h.b_le_T
    h.first_construction_cost_le_size h.first_size_le_two_pow_T

end
end AuxiliaryTheory.SignedSumProduct
