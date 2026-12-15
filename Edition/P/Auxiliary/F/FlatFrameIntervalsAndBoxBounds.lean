/- Reading edition
Constructs an additive equivalence joining binary vector spaces, verifies three flat frame
intervals, and combines parameter hypotheses to establish box and stage bounds.
-/

module

public import P.Auxiliary.E.ExistenceOfAdmissibleParameters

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

lemma nonempty_binary_prod_add_equiv (m l : ℕ) : Nonempty (BinaryVector m × BinaryVector l ≃+ BinaryVector (m + l)) :=
  ⟨(LinearEquiv.ofFinrankEq (R := F) (BinaryVector m × BinaryVector l) (BinaryVector (m + l)) (by simp)).toAddEquiv⟩

variable {k : ConstParams} {choiceData : AuxConstants} {P : ParameterSet}
lemma frame_flat_initial (h : Orthogonal2 k choiceData P) : (P.Frame2 k).Flat 1 (1 + k.e * P.I₁) P.firstScale :=
  ⟨le_rfl, by simpa [ParameterSet.Frame2] using h.hH, fun j a b => by
    have b' : j < P.i₁ k := b
    simp only [ParameterSet.Frame2]; rw [if_neg (by omega), if_pos b']⟩
lemma frame_flat_middle (h : Orthogonal2 k choiceData P) : (P.Frame2 k).Flat (P.i₁ k) (P.totalDepth k) P.secondScaleBound := by
  have a := h.hH; have b := h.HH
  refine ⟨by unfold ParameterSet.i₁; omega, ?_, fun j a b => ?_⟩
  · simp only [ParameterSet.Frame2]; split_ifs <;> omega
  · have : 1 ≤ P.i₁ k := by unfold ParameterSet.i₁; omega
    simp only [ParameterSet.Frame2]; rw [if_neg (by omega), if_neg (by omega), if_pos b]
lemma frame_flat_final (r) : (P.Frame2 k).Flat (P.totalDepth k + 1) r P.h := by
  have : P.i₁ k ≤ P.totalDepth k := Nat.le_add_right ..
  refine ⟨by omega, ?_, fun j a b => ?_⟩ <;> simp only [ParameterSet.Frame2] <;> split_ifs <;> omega

lemma box_of_final_interval_bounds (h : Orthogonal2 k choiceData P) (X :
    HasUniformLogStageBound choiceData.x choiceData.C choiceData.C₂) (Y :
    HasUniformBoxBound choiceData.e' choiceData.x choiceData.C choiceData.C₃) (hK : 0 < choiceData.K) {φ}
    (hφ : UniformFourVertexRepresentation (choiceData.x + 1) choiceData.K P.C₀ P.C₀' choiceData.β P.n φ) {J₁ J₂ Kv :
        Type} [Fintype J₁] [Fintype J₂] [Fintype Kv]
    (h1 : card J₁ ≤ card P.BlockIndex * card (P.FirstSlots k) + (P.π + (P.baseScale2 + (P.firstRadius * 2 +
        P.layoutScale)))) (h2 : card J₂ ≤ P.W₀ + P.sizeFactor)
    (h3 : card Kv ≤ P.secondVolume k) (i) (hi : P.totalDepth k + 1 ≤ i) (hr : i + (P.boxFinset k choiceData).f670928 ≤ P.r k choiceData) :
    @Box _ _ (P.combinedValue k choiceData φ) (P.Frame2 k) P.h i (P.boxFinset k choiceData) _ (both
      (globalFlaggedConsistency (T := P.T) (J := J₁) (CodeBit := Fin P.T ⊕ Fin P.T) (Kv := BinaryVector (P.l + 1)))
      (both (globalFlaggedConsistency (J := J₂) (CodeBit := Fin P.T ⊕ Fin P.T) (Kv := Kv))
        (deductionProduct (Q := Fin P.W₃) (J := Fin (2 ^ (2 * P.levelStepCount))) (CodeBit :=
            Fin (P.levelStepCount - 2)) (Kv := Fin 2)))) := by
  let _ := P.combinedValue k choiceData φ
  have env : FrameSetup (P.combinedValue k choiceData φ) (P.Frame2 k) choiceData.x choiceData.C P.T P.h (P.totalDepth k +
      1) (P.r k choiceData) P.v₀ choiceData.K P.n :=
    ⟨frame_flat_final _, h.Delta_le_v_zero_mul_two_pow_T, h.ten_pow_eight_le_T, h.n_pos, h.n_le_T, hK, _, _, _, φ, hφ, fun j a b =>
      (Val.block_has a b).mono Val.le_sum_left, h.scaled_h_le_C_zero_mul_capacity, h.scaled_C_sq_le_C_zero,
          h.scaled_C_sq_bound_le_C_zero_aux, h.constant_sum_mul_n_le_D⟩
  have e : (P.boxFinset k choiceData).f670928 = 3 * P.logT + 0 + (3 * P.logT + 0 + P.lam) := rfl
  have sp : ∀ {ι : Type} {J CodeBit Kv : Type} (x : BinaryVector P.T → J × ((Bool ⊕ CodeBit) ⊕ Kv) →
      F), IsSign (globalFlaggedConsistency x) :=
    fun x => IsSign.indicator2 _
  have sc : ∀ x, IsSign (deductionProduct (T := P.T) (Q := Fin P.W₃) (J := Fin (2 ^ (2 * P.levelStepCount))) (CodeBit :=
      Fin (P.levelStepCount - 2))
    (Kv := Fin 2) x) := fun x => IsSign.abelianProd fun _ => IsSign.abelianProd fun _ => IsSign.indicator2 _
  have hInitialStep := X _ _ _ _ _ _ _ _ _ env i _ (P.T + P.T) _ P.v P.logT hi
      (by omega) rfl h.triple_T_pow_le_two_pow_l_succ h.scaled_index_count_le_v h.three_quarter_pow_mul_l_capacity_le_v
      h.C_two_mul_v_zero_le_v h.C_two_mul_v_le_two_pow_T
    J₁ (Fin P.T ⊕ Fin P.T) (BinaryVector (P.l + 1)) h1 (by simp) (by simp)
  have hShiftedStep := X _ _ _ _ _ _ _ _ _ env (i + (3 * P.logT + 0)) _ (P.T + P.T) _ P.v P.logT (by omega)
      (by omega) rfl h.triple_T_pow_le_combined_count h.ambient_mul_combined_count_le_v
    h.three_quarter_pow_mul_count_le_v h.C_two_mul_v_zero_le_v h.C_two_mul_v_le_two_pow_T J₂ (Fin P.T ⊕ Fin P.T) Kv h2 (by simp) h3
  have hFinalStep := Y _ _ _ _ _ _ _ _ _ env (i + (3 * P.logT + 0) + (3 * P.logT + 0)) P.W₃ P.levelStepCount P.kt P.z P.lam P.v (by omega)
    (by omega) h.encoding_length_le_T h.encoding_length_sq_le_z_pow h.C_three_le_z h.log_T_add_two_pow_le_lam
        h.scaled_n_add_log_sq_le_kt h.W_three_encoding_cost_le_v h.half_T_encoding_cost_le_v h.C_three_mul_v_zero_le_v
        h.z_sq_mul_lam_mul_v_le_two_pow_T (Fin P.W₃) (Fin (2 ^ (2 * P.levelStepCount)))
    (Fin (P.levelStepCount - 2)) (Fin 2) (by simp) (by simp) (by have := h.two_le_encoding_length; simp; omega)
  exact hInitialStep.both (hShiftedStep.both hFinalStep (sp (ι := Unit)) sc ((frame_flat_final (P.r k choiceData)).sub2
      (by omega) (by omega) (by
    change _ + (3 * P.logT + 0 + P.lam) ≤ _; omega))) (sp (ι := Unit)) (fun x => (sp (ι := Unit) _).mul (sc _))
    ((frame_flat_final (P.r k choiceData)).sub2 hi (by omega) hr)

lemma gradedFamily (h : Orthogonal2 k choiceData P) (L : recursiveStep k.a k.e k.K k.n₀) (X :
    HasUniformLogStageBound choiceData.x choiceData.C choiceData.C₂) (Y :
    HasUniformBoxBound choiceData.e' choiceData.x choiceData.C choiceData.C₃)
    (hK : 0 < choiceData.K) {φ} (hφ : UniformFourVertexRepresentation (choiceData.x +
        1) choiceData.K P.C₀ P.C₀' choiceData.β P.n φ) {V₁ : Val} {E : (P.FirstLayer k → F) → LaurentPoly}
    (v1 : V₁.withinBounds P.D₁ 0 (1 + k.e * P.I₁)) (v2 : V₁.a = P.α k) (v3 : card V₁.Index7 ≤ 2 * (k.e * P.I₁))
    (hE : @hasSizeBound V₁ _ (P.y₂ k) E) (ε ψ cn) (j : Fin (P.H + 1)) :
    @IntermediateBoxBound (P.combinedValue k choiceData φ) (P.Frame2 k) (P.toLayout k ε ψ cn) E P.h (1 + k.e *
        P.I₁ + j * P.k₁ k) (P.k₁ k) P.c
      ((P.pre k).S + (P.pre k).cm) (P.totalDepth k + 1) (P.r k choiceData) (P.p k choiceData) := by
  obtain ⟨ε₂⟩ := nonempty_binary_prod_add_equiv P.T₂ P.l₂
  have hBlockEndLe : P.i₁ k + j * P.k₁ k + P.k₁ k ≤ P.totalDepth k := by
    have := Nat.mul_le_mul_right (P.k₁ k) (show j.1 + 1 ≤ P.H + 1 from j.2)
    unfold ParameterSet.totalDepth; linarith
  have e1 : P.k₁ k = k.e * P.I₂ + 1 := rfl
  have e2 : P.i₁ k = 1 + k.e * P.I₁ := rfl
  obtain ⟨V₂, E', -, -, -, hWLowerBound, two_mul_dist_le_of_geodesics, -, hExtensionBound⟩ :=
      L V₁ P.D₁ (P.i₁ k + j * P.k₁ k) P.l₂ P.I₂ P.RoutingDataIndex P.thirdScaleBound P.secondaryScale
    (k.a * P.I₂ + 1) P.γ₂ P.alphaBound (v1.mono le_rfl le_rfl (by omega)) h.one_le_I_two
        (v2 ▸ h.alpha_add_three_le_two_pow_I_two) h.one_le_second_constant h.scaled_second_constant_le_aux
        h.second_cubic_bound_le_block_size h.second_block_size_dvd_two_pow_l_two h.scaled_block_size_le_two_pow_l_two
        h.second_scaled_block_le_D_one h.one_le_gamma_two
    h.gamma_two_le_two_pow_I_two le_rfl (lt_of_le_of_lt (by rw [card_relations, v2]; gcongr) h.second_offset_lt_two_pow_second_width)
  have s1 := hExtensionBound P.T₂ _ (P.y₂ k) _ P.σ₃ ε₂ (P.FirstLayer k) ⟨P.Frame2 k, P.secondScaleBound,
      P.i₁ k + j * P.k₁ k, P.W₀ * 2 ^ P.T, P.c₂, P.σ₂⟩
    P.sideBound h.one_le_y_two h.combined_index_card_le_y_two (show P.n₂ k = _ by rw [v2]; rfl)
        (v2 ▸ h.scaled_y_two_le_two_pow_T_two) h.scaled_sigma_three_le_n_two h.D1 rfl ((frame_flat_middle h).sub2
        (by omega) (by omega) (by omega))
    h.second_scale_cost_le_second_height h.second_admissible_scale h.second_combined_count_bound
        h.second_scaled_n_two_bound _ (@TranslatedRepresentationLaws.loc V₁ (@local_rules V₁) _ _ _ _ hE)
  clear hExtensionBound
  revert E'
  rw [v2]
  intro E' hWLowerBound two_mul_dist_le_of_geodesics s1
  let _ := P.combinedValue k choiceData φ
  have hProductCard : card (BinaryVector (P.T₂ + P.l₂) × P.FirstLayer k) = P.firstLayerVolume k := by simp [ParameterSet.firstLayerVolume]
  have s2 := signed_expansion_of_tagged_network (X := BinaryVector (P.T₂ + P.l₂) × P.FirstLayer k) (f :=
      fun x => ∏ g, E fun i => x (g, i))
    ⟨fun p => ((p.2, (ε₂.symm p.1).1), (ε₂.symm p.1).2), fun p => (ε₂ (p.1.2, p.2), p.1.1), fun p => by simp,
      fun p => by simp⟩ s1 (hProductCard ▸ h.class_counts_le_two_pow_Lambda) h.scaled_n_two_lt_two_pow_Lambda h.q_two_le_two_pow_Lambda
  have hFirstBlockEstimate := frame_bound_of_signed_expansion (T := P.T) (Q :=
      Fin P.W₀) s2 hWLowerBound h.ten_pow_eight_le_T (by simp) h.scaled_sigma_two_le_sigma_three_mul
      (by simpa using h.ambient_cost_le_x_two) h.x_two_le_two_pow_T
    (by simpa [ParameterSet.secondScale] using h.W_zero_mul_scaled_n_two_le_two_pow_T)
  have hSumCard : card (Fin P.W₀ × Fin (P.sideBound false) ⊕ Fin P.sizeFactor × Fin (P.sideBound true)) =
      P.blockCost := by simp [ParameterSet.blockCost, ParameterSet.sideBound]
  have hFrameEstimate := extend_by_keyed_lookup (Frame2 := P.Frame2 k) (T := P.T) (W := P.W₃) (k := P.levelStepCount)
    (J := Fin P.W₀ × Fin (P.sideBound false) ⊕ Fin P.sizeFactor × Fin (P.sideBound true))
    (c := P.c + (P.firstCost k + (P.p₂ k).S) * 2 ^ P.T) two_mul_dist_le_of_geodesics h.D_one_pos h.d1 h.d2
    (fun i hi => (Val.block_has i.zero_le (by omega)).mono Val.le_sum_right)
    (le_trans (by gcongr; omega) h.d3) (hSumCard ▸ h.twice_combined_width_bound) ((frame_flat_middle h).sub2
        (by omega) (by omega) (by omega)) (hSumCard ▸ h.combined_cost_le_second_height)
  rw [hProductCard, Fintype.card_fin] at hFirstBlockEstimate
  rw [hSumCard] at hFrameEstimate
  have hFrameCombined : FrameReduction (P.Frame2 k) (P.i₁ k + j * P.k₁ k) (P.c + P.firstCost k * 2 ^ P.T)
      (P.p₂ k + P.p₃) (prodGates (J := P.BlockIndex) E) _ :=
    ((FrameReduction.of_dist_le2 (product_reduction_zero_cost E)).trans ((((hFirstBlockEstimate.mono (q :=
        P.p₂ k) h.c_add_scaled_cost_le_c_two rfl ⟨le_rfl, le_rfl, le_rfl, le_rfl, le_rfl⟩).trans
      ((hFrameEstimate.both fun _ => IsSign.indicator2 _).mono (q := P.p₃) (by simp [ParameterSet.p₂, add_mul, add_assoc]) rfl
      ⟨le_rfl, le_rfl, le_rfl, le_rfl, le_rfl⟩))).mono (by simp) rfl ⟨le_rfl, le_rfl, le_rfl, le_rfl, le_rfl⟩)).mono
      le_rfl (Nat.zero_add _) ⟨(Nat.zero_add _).le, (Nat.zero_add _).le, (Nat.zero_add _).le, (Nat.zero_add _).le,
      (Nat.zero_add _).le⟩
  have hFramePre : FrameReduction (P.Frame2 k) (P.i₁ k + j * P.k₁ k) P.c (P.pre k)
      ((P.toLayout k ε ψ cn).leadingCoefficientSpace (prodGates E)) _ :=
    (FrameReduction.of_dist_le2 (reduce_to_global_consistency (P.toLayout k ε ψ cn) _)).trans (hFrameCombined.both fun _ =>
        IsSign.indicator2 _)
  have hPreLength : (P.pre k).f670928 = P.k₁ k := Nat.zero_add _
  have := intermediate_box_of_reduction (h := P.h) (i₂ := P.totalDepth k + 1) (r := P.r k choiceData) hFramePre (fun x =>
      (IsSign.indicator2 _).mul ((IsSign.indicator2 _).mul
    (IsSign.abelianProd fun _ => IsSign.abelianProd fun _ => IsSign.indicator2 _))) (by omega) fun i a b =>
    box_of_final_interval_bounds h X Y hK hφ (by simp) (by simp) (by rw [Fintype.card_sum, Fintype.card_fin, hProductCard]; rfl) i a b
  rwa [hPreLength] at this

end
end AuxiliaryTheory.SignedSumProduct
