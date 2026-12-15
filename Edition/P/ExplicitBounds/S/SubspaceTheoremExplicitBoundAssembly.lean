/- Reading edition
Combines auxiliary polynomial existence and splitting with imported estimates, then
compares the resulting constants with the explicit bound in the subspace statement.
-/

import P.ExplicitBounds.C.ComputableSubspaceConstantsAssembly
import P.Roth.E.ExplicitSplitSubspaceConstant
import P.ExplicitBounds.B.BoundedWeightHeightAssembly
import P.ExplicitBounds.A.AuxiliaryGrowthExponentBounds
import P.ExplicitBounds.V.VanishingRowsAndExponentReduction
import P.ExplicitBounds.F.FinitePlaceLogNormReduction
import P.ExplicitBounds.P.PositiveIndexExponentBounds
import P.ExplicitBounds.A.AuxiliaryVolumeLowerBound
import P.ExplicitBounds.I.InfinitePlaceAuxiliaryConstructionPart2
import P.ExplicitBounds.S.SignedMinorHouseAndPairConstruction
import P.ExplicitBounds.F.FinitePlaceIdealConstruction
import P.ExplicitBounds.A.AuxiliaryEstimateAssembly
import P.ExplicitBounds.A.AuxiliaryNullMembershipAssembly
import P.ExplicitBounds.A.AuxiliaryHalfPowerBudget
import P.ExplicitBounds.W.WeightedWittEvaluationReduction
import P.ExplicitBounds.F.FrobeniusProductRelationReduction
import P.ExplicitBounds.B.BinaryFormProductReductionAssembly
import P.Arithmetic.E.ExplicitAbcAndPrimeSelection

namespace ArithBounds.SubspaceTheorem2.AuxiliaryPolynomial
open ArithmeticCore ArithmeticCore.Roth2 ArithmeticCore.Roth2.Subspace2
open PrimeBounds E E.TowerArith

theorem integral_solution_at_aux_threshold : IntegralSolutionExistence importedKappa28 :=
  assemble_auxiliary_estimate2 _ _ _ infinite_place_data_exists
    (finite_place_data_of_ideal_spec (local_to_global_membership_bound exists_integer_close_at_all_places norm_and_place_log_bounds))
    (minor_pair_data_of_auxiliary_bounds cofactor_eq_nonzero_smul_orthogonal exists_pair_controlling_affine_height
        two_term_gcd_reduction) initial_stage_estimate_bounds
        positive_stage_estimate_bounds norm_and_place_log_bounds

theorem null_membership_of_aux_and_witt_split (aux : ExactWeightPolynomialExistence) (hWittFactorization :
    WittSubstitutionFactorization) : AuxiliaryNullMembership :=
  auxiliary_null_membership_of_bounds (binary_form_reduction_assembly aux hWittFactorization
      matrix_derivative_slot_weight_bound bounded_binary_minor_certificate
      lifted_relation_membership
    weighted_evaluation_reduction reduction_of_chart_and_refinement) product_null_space_closure
        recursive_parameter_half_kappa22_bounds
    lifted_relation_membership

def orthogonalHeightThreshold : ℕ → ℕ → ℕ → ℕ → ℕ → ℕ :=
  adjustedHeightThreshold (importedKappa30 fun N q d t u => (2 ^ growthExponent2 N q d t u + 1) * (importedKappa28 N q d t u + 1))

theorem orthogonal_height_of_null_membership (alg : AuxiliaryNullMembership) : OrthogonalHeightBoundWith orthogonalHeightThreshold := by
  refine reduction_via_place_log_norms _ (reduction_via_row_and_exponent_cases _
      (bounded_weight_height_of_prime_bounds (fun N q d t u hN hd => ?_)
    bound_of_prime_selection_five_mul_sq auxiliary_presentation_bounds log_discr_bounds integral_solution_at_aux_threshold alg))
  obtain ⟨hL, hR, hs, hm, -⟩ := auxiliary_presentation_bounds N q d t u hN hd
  have bound := growth_mul_transfer_bound_le_two_pow (N := N) (q := q) (d := d) (t := t) (u := u) (by omega)
  have card : Fintype.card (PresentationEquation N q d) < Fintype.card (PresentationVariable N q d) := by
    simp only [Fintype.card_sum, Fintype.card_fin]
    omega
  have h : complexityBound N q d t u ≤ 5 * complexityBound N q d t u ^ 2 :=
    (Nat.le_self_pow (by norm_num) _).trans (Nat.le_mul_of_pos_left _ (by norm_num))
  generalize 5 * complexityBound N q d t u ^ 2 = k at bound h ⊢
  have sq : k * k ≤ IntegralCoordinateTransfer.transferBound k :=
      sq k ▸ IntegralCoordinateTransfer.code_size_satisfies_reduction.1 k
  have hk := (Nat.le_mul_self k).trans sq
  have pos := Nat.mul_pos ((Nat.zero_le _).trans_lt card) hd
  refine prime_selection_bound_mono (IntegralCoordinateTransfer.code_size_satisfies_reduction.2 d _ _ _ _ k _ _ (by omega)
      (by omega) (by omega) (Nat.succ_pos _) (by omega) (by omega)
    (uniform_selection _ _ Unit _ _ _ _ (by rw [Fintype.card_prod, Fintype.card_fin]) ?_ pos pos
      ((Nat.mul_le_mul (by omega) (by omega)).trans sq) (Nat.succ_pos _) (by omega) (by omega)))
    (((Nat.le_succ _).trans (Nat.le_mul_of_pos_right _ (by omega))).trans bound) bound
  rw [Fintype.card_prod, Fintype.card_fin]
  exact Nat.mul_le_mul_right d card.le

private theorem imported_below_zero_of_pow_le {x a y : ℕ} (h : x ≤ 2 ^ a) (ha : a ≤ 2 ^ y) : TowerBelow 0 y 0 x :=
  h.trans (Nat.pow_le_pow_right two_pos ha)

theorem combined_kappa_below_level_fourteen {N q d t u y : ℕ} (hN : 1 ≤ N) (hy : 20 ≤ y)
    (h : growthExponent2 N q d (2 * t + 1) u ≤ 2 ^ y) : TowerBelow 0 y 14 (orthogonalHeightThreshold N q d t u) := by
  have s := small_logSizeBound (q := q) (d := d) (t := 2 * t + 1) (u := u) hN
  obtain ⟨s₁, s₂⟩ := scaledLogSize_product_bounds (q := q) (d := d) (t := 2 * t + 1) (u := u) hN
  have c := @tower_bound_of_le_two_pow_twenty 0 y hy
  have hQ := imported_below_zero_of_pow_le le_rfl h
  rw [growthExponent2] at h
  have hC := imported_below_zero_of_pow_le (y := y) (s.intermediate_bounds_of_final_bound scaled_log_le_scaledLogSize).2 (by omega)
  have hu := imported_below_zero_of_pow_le (y := y) s.huLe (by omega)
  have hd := imported_below_zero_of_pow_le (y := y) ((Nat.le_succ d).trans s.hdLe3) (by omega)
  have hN' := imported_below_zero_of_pow_le (y := y) s.N_le (by omega)
  have hr := imported_below_zero_of_pow_le (y := y) s.r_le (by omega)
  have ht := (imported_below_zero_of_pow_le (y := y) s.hTLe6 (by omega)).add (c 1)
  exact TowerBelow.mono ((((((hQ.add (c 1)).mul (hC.add (c 1))).add (hu.add (c 1))).add
      (((c 6).mul (hd.pow 2)).mul
    (hN'.pow 2))).add (ht.of_le_value (by omega))).add ((((c 8).mul hN').mul hr).mul ht)) (by decide)

theorem assembled_bound_le_single_bound {n R d t : ℕ} (hn : 2 ≤ n) :
    assembledSubspaceThreshold orthogonalHeightThreshold secondMinkowskiConstant
    (reducedBasisConstant integralApproximationDegreeFactor)
    (wedgeRigidityConstant secondMinkowskiConstant) (fun _ _ d => d) integralPointScalingConstant n R d t ≤
        subspaceHeightThresholdFactor n R d t := by
  obtain ⟨W, hW⟩ : ∃ W, W = (d + 1) ^ 7 * (t + 1) ^ 6 * (Nat.log 2 ((d + 1) * (t + 1)) + 1) ^ 7 :=
      ⟨_, rfl⟩
  obtain ⟨G, hG⟩ : ∃ G, G = (16 * (n + R + 1)) ^ (3 * n + 38) * W := ⟨_, rfl⟩
  obtain ⟨y, hy⟩ : ∃ y, y = 109 + (Nat.log 2 G + 1) := ⟨_, rfl⟩
  have W₁ : (d + 1) * (t + 1) ≤ W := hW ▸ (Nat.mul_le_mul (Nat.le_self_pow (by norm_num) _)
    (Nat.le_self_pow (by norm_num) _)).trans (Nat.le_mul_of_pos_right _ (by positivity))
  have W₂ : d + t + 1 ≤ W := le_trans (by nlinarith only [Nat.zero_le (d * t)]) W₁
  have g₁ : (n + R + 1) ^ 2 ≤ G := hG ▸ ((Nat.pow_le_pow_left (by omega) 2).trans
    (Nat.pow_le_pow_right (by omega) (by omega))).trans (Nat.le_mul_of_pos_right _ (by omega))
  have g₂ : W ≤ G := hG ▸ Nat.le_mul_of_pos_left _ (pow_pos (by omega) _)
  have g₃ : n * n + R * n + 2 * n + R ≤ (n + R + 1) ^ 2 := by
    nlinarith only [Nat.zero_le (R * R), Nat.zero_le (R * n)]
  have s₁ : n ^ 2 * (t + 1) - 1 + 1 = n ^ 2 * (t + 1) :=
      Nat.sub_add_cancel (Nat.succ_le_of_lt (by positivity))
  have s₂ := Nat.sub_add_cancel (show 1 ≤ 2 * (n + R + 1) * (n ^ 2 * (t + 1)) from Nat.succ_le_of_lt
      (by positivity))
  have G₁ : 2 ^ 109 * G ≤ 2 ^ y := by
    rw [hy, pow_add]
    exact Nat.mul_le_mul_left _ (Nat.lt_pow_succ_log_self one_lt_two G).le
  have h : ∀ N t' u, 1 ≤ N → N ≤ 2 ^ n → t' + 1 ≤ 2 * (n + R + 1) * (n ^ 2 * (t + 1)) →
      u ≤ 2 * R ^ n * n ^ 2 * (n + R + 1) * (t + 1) →
          TowerBelow 0 y 14 (orthogonalHeightThreshold N (R ^ n) d t' u) :=
    fun N t' u h₁ h₂ h₃ h₄ => combined_kappa_below_level_fourteen h₁ (by omega)
      ((growthExponent_le_explicit hn h₁ h₂ (by linarith only [h₃]) h₄).trans (by rwa [← hW, ← hG]))
  generalize orthogonalHeightThreshold = growthFn at h
  have sum := Finset.sum_le_card_nsmul (Finset.range n) _ _ fun k hk => h (n.choose k)
    (2 * (n + R + 1) * (n ^ 2 * (t + 1) - 1 + 1) - 1) _ (Nat.choose_pos (Finset.mem_range.1 hk).le)
    (Nat.choose_le_two_pow n k) (by rw [s₁, s₂]) (Nat.sub_le _ 1)
  rw [Finset.card_range, smul_eq_mul] at sum
  have c := @tower_bound_of_le_two_pow_twenty 0 y (by omega)
  have two : ∀ x : ℕ, x ≤ 2 ^ x := fun _ => Nat.lt_two_pow_self.le
  have pow : ∀ x : ℕ, x ^ n ≤ 2 ^ (x * n) := fun x =>
      (Nat.pow_le_pow_left (two x) n).trans_eq (pow_mul 2 x n).symm
  have hn' := imported_below_zero_of_pow_le (y := y) (two n) (by omega)
  have hR := imported_below_zero_of_pow_le (y := y) (two R) (by omega)
  have ht := imported_below_zero_of_pow_le (y := y) (two t) (by omega)
  have hd := imported_below_zero_of_pow_le (y := y) (two d) (by omega)
  have hq := imported_below_zero_of_pow_le (y := y) (pow R) (by omega)
  have h₂ := imported_below_zero_of_pow_le (y := y) (pow 2) (by omega)
  have h₄ := imported_below_zero_of_pow_le (y := y) (pow 4) (by omega)
  have hF := imported_below_zero_of_pow_le (y := y) ((Nat.factorial_le_pow n).trans (pow n)) (by omega)
  have hS := ((hn'.pow 2).mul (ht.add (c 1))).of_le_value (Nat.sub_le _ 1)
  have hX := (hn'.mul (show TowerBelow 0 y 14 _ from le_rfl)).of_le_value sum
  have hM : TowerBelow 0 y 12 (secondMinkowskiConstant n R d) := TowerBelow.mono
    ((c 6).mul ((((hn'.add (c 1)).pow 2).mul ((hd.add (c 1)).pow 2)).mul ((hq.add hd).add (c 2))))
        (by decide)
  have hΓ := TowerBelow.mono (c' := 30)
    (((((((hM.add (((h₂.mul hn').add (hn'.pow 2)).add
        (hn'.mul (((c 2).mul hd).mul (hd.add (c 1)))))).add (c 1)).mul
    (((hn'.add hR).add (c 2)).pow 2)).mul (hd.add (c 1))).mul (hF.add (c 1))).mul
        (hS.add (c 1))).mul ((c 1).add
    hX)) (by decide)
  refine le_trans (TowerBelow.mono (c' := 40)
    ((((((c 8).mul (hn'.pow 2)).mul (ht.add (c 1))).mul
        (((((((hM.add ((hn'.mul hM).add ((((c 16).mul (hq.add (c
    1))).mul h₂).mul ((hn'.add (c 1)).pow 3)))).add (((c 2).mul hd).add (c 2))).add (c 1)).mul
        (hd.add (c 1))).mul
    ((hn'.add hR).add (c 1))).mul (hd.add (c 1))).mul (hq.add (c 1)))).mul (hΓ.add (c 1))).add
        ((h₄.mul hn').mul
    ((((c 2).mul hd).add hn').add (c 1)))) (by decide))
    (Nat.pow_le_pow_right two_pos ?_)
  calc 2 ^ (y + 40) = (2 ^ 5) ^ 30 * 2 ^ Nat.log 2 G := by rw [hy]; ring
    _ ≤ (16 * (n + R + 1)) ^ 32 * G := Nat.mul_le_mul ((Nat.pow_le_pow_left (by omega) 30).trans
        (Nat.pow_le_pow_right (by omega) (by norm_num))) (Nat.pow_log_le_self 2 (by omega))
    _ = _ := by rw [hG, hW, ← mul_assoc, ← pow_add, add_comm 32]

theorem subspace_statement_of_aux_and_split (aux : ExactWeightPolynomialExistence) (hWittFactorization :
    WittSubstitutionFactorization) : ExplicitSplitSubspaceGap :=
  fun n R d t hn K _ _ hd L T infiniteRowIndex finiteRowIndex hF x hx h₁ h₂ =>
    subspace_theorem_of_inputs (orthogonal_height_of_null_membership (null_membership_of_aux_and_witt_split
        aux hWittFactorization)) wedge_height_bound_assembly
        exceptional_subspace_of_minima_gap
    exists_successive_minima_family minkowski_second_bound reduced_basis_bound compound_matrix_action_laws
        det_le_factorial_weighted_bound det_le_prod_row_bounds_ultrametric exists_complementary_wedge_system
        large_gap_forces_rigid_wedge
    subspace_height_le_list_height_bound exists_annihilator_height_le denominator_bound_by_field_degree
        integral_scaling_bound_kappa36 height_and_frame_norm_properties
    n R d t hn K hd L T infiniteRowIndex finiteRowIndex hF x hx h₁ (lt_of_le_of_lt
        (mul_le_mul_of_nonneg_right (Nat.cast_le.2 (assembled_bound_le_single_bound hn))
      (zero_le_one.trans (height_and_frame_norm_properties.2.2.2.2.2.2.1 K n R L T).2.2.2)) h₂)

end ArithBounds.SubspaceTheorem2.AuxiliaryPolynomial
