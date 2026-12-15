/- Reading edition
Gives a variant of the layered chain index laws where chains descend from a top row.
Proves membership, injectivity, budget and action formulas, and the same weight-sum and
cardinality bounds.
-/

import P.NumberFields.B.BoundedSlopeProofDependencies
import P.NumberFields.A.AdmissibleValueContextInequalitiesPart3

open scoped NNReal BigOperators
noncomputable section
namespace ArithmeticCore.NumberFields.SlopeEstimates.Bounded2
open ArithmeticCore.E.InfiniteDepthScaling (scaledCoordWeight map_mem2)
open ArithmeticCore.E (IntegerObservable IsAdapted renameFamily2)
open AuxiliaryTheory AuxiliaryTheory.EffectiveMixedShimuraModelForm MetricCone
open ArithmeticCore.G (SignedDigitExpansion IsPlaneNorm)

namespace LayeredChainIndexLaws

variable {A : LocalExpansionData} {n : ℕ} {ι : Type} [Fintype ι] [DecidableEq ι]
  {K : ValueContext A n} {dep : ι → ℕ} {τ : ι → ℝ≥0}

theorem tagged_rows_le_of_tau_le_one {l : ι} (hτ : τ l ≤ 1) : slotExponent K τ l ≤ K.Q ^ 13 + 1 := by
  have h1 : (τ l : ℝ) * (K.Q : ℝ) ^ 13 ≤ ((K.Q ^ 13 : ℕ) : ℝ) := by
    push_cast
    exact mul_le_of_le_one_left (by positivity) (by exact_mod_cast hτ)
  exact Nat.succ_le_succ (Nat.ceil_le.2 h1)

theorem tagged_rows_bounds {l : ι} (hτ : τ l ≤ 1) :
    1 ≤ slotExponent K τ l ∧ slotExponent K τ l ≤ K.Q ^ 13 + 1 ∧ τ l * (K.Q : ℝ) ^ 13 + 1 ≤ slotExponent K τ l ∧
      slotExponent K τ l ≤ τ l * (K.Q : ℝ) ^ 13 + 2 := by
  have hx : 0 ≤ (τ l : ℝ) * (K.Q : ℝ) ^ 13 := by positivity
  refine ⟨Nat.succ_pos _, tagged_rows_le_of_tau_le_one hτ, ?_, ?_⟩
  · show (τ l : ℝ) * (K.Q : ℝ) ^ 13 + 1 ≤ ((⌈(τ l : ℝ) * (K.Q : ℝ) ^ 13⌉₊ + 1 : ℕ) : ℝ)
    push_cast
    linarith [Nat.le_ceil ((τ l : ℝ) * (K.Q : ℝ) ^ 13)]
  · show ((⌈(τ l : ℝ) * (K.Q : ℝ) ^ 13⌉₊ + 1 : ℕ) : ℝ) ≤ (τ l : ℝ) * (K.Q : ℝ) ^ 13 + 2
    push_cast
    linarith [Nat.ceil_lt_add_one hx]

theorem r_zero_le_of_two_x_le (hN : K.Admissible6) {i : ℕ} (h : 2 * K.x ≤ i * K.L) : K.r₀ ≤ i :=
  Nat.ceil_le.2 ((div_le_iff₀ hN.L_pos).2 h)

theorem top_le_pow_add_one (hN : K.Admissible6) (hτ : ∀ l, τ l ≤ 1) (l : ι) : top K τ l ≤ K.Q ^ 13 + 1 := by
  refine max_le (tagged_rows_le_of_tau_le_one (hτ l)) ((r_zero_le_of_two_x_le hN ?_).trans (Nat.le_succ _))
  rw [ValueContext.L, Nat.cast_pow, mul_div_cancel₀ _ (hN.prime_pow_real_pos 13).ne']
  linarith [hN.flat.2, hN.xs2.2.2.2.2.2]

theorem top_eq_succ (l : ι) : ∃ c, top K τ l = c + 1 :=
  Nat.exists_eq_succ_of_ne_zero ((Nat.succ_pos _).trans_le (le_max_left _ _)).ne'

theorem base_val_eq_origin (β : SignedDigitExpansion dep) : base_proof K dep τ (β, false) = .inl (β, 0) := by
  obtain ⟨c, hc⟩ := top_eq_succ (K := K) (τ := τ) (G.SignedDigitExpansion.slot β)
  show chainIndex K dep τ β (top K τ (G.SignedDigitExpansion.slot β)) = _
  rw [hc, chainIndex, hc, Nat.sub_self]
  rfl

theorem chain_index_ne_inr_true2 (β β' : SignedDigitExpansion dep) : ∀ i, chainIndex K dep τ β i ≠ .inr (β', true)
  | 0 => by simp [chainIndex]
  | _ + 1 => by simp [chainIndex]

section
variable (hT : ∀ l, top K τ l ≤ K.Q ^ 13 + 1)
include hT

theorem chain_index_succ2 (β : SignedDigitExpansion dep) (i : ℕ) :
    chainIndex K dep τ β (i + 1) = .inl (β, ⟨top K τ (G.SignedDigitExpansion.slot β) - (i + 1), by have := hT (G.SignedDigitExpansion.slot β); omega⟩) :=
  congrArg (fun k => Sum.inl (β, k)) (Fin.ext (Nat.mod_eq_of_lt (by have := hT (G.SignedDigitExpansion.slot β); omega)))

theorem chainIndex_inl_spec {β : SignedDigitExpansion dep} {x : DigitLayerIndex K dep} : ∀ {i : ℕ}, i ≤ top K τ (G.SignedDigitExpansion.slot β) → chainIndex K dep τ β i = .inl x →
    x.1 = β ∧ 0 < i ∧ i + x.2 = top K τ (G.SignedDigitExpansion.slot β)
  | 0, _, h => by simp [chainIndex] at h
  | i + 1, hi, h => by
    obtain rfl := Sum.inl_injective ((chain_index_succ2 hT β i).symm.trans h)
    exact ⟨rfl, Nat.succ_pos _, Nat.add_sub_cancel' hi⟩

theorem chain_index_injective_of_le_top {β β' : SignedDigitExpansion dep} : ∀ {i i' : ℕ}, i ≤ top K τ (G.SignedDigitExpansion.slot β) → i' ≤ top K τ (G.SignedDigitExpansion.slot β') →
    chainIndex K dep τ β i = chainIndex K dep τ β' i' → β = β' ∧ i = i'
  | 0, 0, _, _, h => by
    simp only [chainIndex, Sum.inr.injEq, Prod.mk.injEq] at h
    exact ⟨h.1, rfl⟩
  | _ + 1, 0, _, _, h => by simp [chainIndex] at h
  | i, i' + 1, hi, hi', h => by
    obtain ⟨rfl, -, e⟩ := chainIndex_inl_spec hT hi (h.trans (chain_index_succ2 hT β' i'))
    exact ⟨rfl, by dsimp only at e; omega⟩

theorem budget_chain_index2 (β : SignedDigitExpansion dep) : ∀ i, i ≤ top K τ (G.SignedDigitExpansion.slot β) → budget K dep τ (chainIndex K dep τ β i) = K.kernelMap + i * K.L
  | 0, _ => by simp [chainIndex, budget]
  | i + 1, hi => by
    rw [chain_index_succ2 hT β i]
    simp only [budget, Nat.sub_sub_self hi]

theorem action_chain_index_eq_scaled_coord_weight (β : SignedDigitExpansion dep) :
    ∀ (i : ℕ) (j : Fin n), i ≤ top K τ (G.SignedDigitExpansion.slot β) → action2 K dep τ (chainIndex K dep τ β i, j) = scaledCoordWeight (G.SignedDigitExpansion.depth3 β) i j
  | 0, _, _ => rfl
  | i + 1, j, hi => by
    rw [chain_index_succ2 hT β i]
    simp only [action2, activeLayerWeight, Nat.sub_sub_self hi]
    exact if_pos (by omega)

end

theorem prod_a_base_false (β : SignedDigitExpansion dep) (j : Fin n) :
    prodA K dep τ (base_proof K dep τ (β, false), j) = scaledCoordWeight (G.SignedDigitExpansion.depth3 β) (top K τ (G.SignedDigitExpansion.slot β)) j := by
  rw [base_val_eq_origin]
  exact if_pos ((Nat.succ_pos _).trans_le (le_max_left _ _))

theorem scaled_coord_weight_eq_prefix_weight {o : ℕ} (ho : o < n) (i : ℕ) : (scaledCoordWeight (n := n) o i : Fin n → ℝ≥0) = prefixWeight ⟨o, ho⟩ i := by
  funext j
  unfold scaledCoordWeight prefixWeight
  by_cases h1 : (j : ℕ) = o <;> by_cases h2 : (j : ℕ) < o <;> simp [h1, h2, Fin.ext_iff, Fin.lt_def]

theorem interlacing_scaled_coord_weight_succ (hS : RectangleRepresentation K dep τ) (β : SignedDigitExpansion dep) (i : ℕ) :
    InterlacingTails (scaledCoordWeight (n := n) (G.SignedDigitExpansion.depth3 β) (i + 1)) (scaledCoordWeight (G.SignedDigitExpansion.depth3 β) i) := by
  have ho : G.SignedDigitExpansion.depth3 β < n := lt_of_lt_of_le β.2 (hS.dep_bounds (G.SignedDigitExpansion.slot β)).2
  rw [scaled_coord_weight_eq_prefix_weight ho, scaled_coord_weight_eq_prefix_weight ho]
  exact staircase_succ_dominated _ i

theorem base_map_injective2 : Function.Injective (base_proof K dep τ) := by
  rintro ⟨β, _ | _⟩ ⟨β', _ | _⟩ h
  · rw [base_val_eq_origin, base_val_eq_origin] at h
    exact congrArg (·, false) (congrArg Prod.fst (Sum.inl_injective h))
  · exact absurd h (chain_index_ne_inr_true2 (K := K) β β' _)
  · exact absurd h.symm (chain_index_ne_inr_true2 (K := K) β' β _)
  · change (Sum.inr (β, true) : LayeredIndex K dep) = .inr (β', true) at h
    simp only [Sum.inr.injEq, Prod.mk.injEq] at h
    rw [h.1]

theorem extended_endpoint_weight_spec (ω : ι → ℝ≥0) :
    (∀ α j, rightLayerWeights K dep τ ω (base_proof K dep τ α, j) = exceptionRateNNReal K dep τ ω (α, j)) ∧
      ∀ x, x.1 ∉ Set.range (base_proof K dep τ) → rightLayerWeights K dep τ ω x = 0 := by
  refine ⟨?_, ?_⟩
  · rintro ⟨β, _ | _⟩ j
    · rw [base_val_eq_origin]
      rfl
    · rfl
  · rintro ⟨x | ⟨β, _ | _⟩, j⟩ hx
    · rfl
    · rfl
    · exact (hx (Set.mem_range_self (f := base_proof K dep τ) (β, true))).elim

theorem index_card_bounds_of_rectangle (hN : K.Admissible6) (hS : RectangleRepresentation K dep τ) :
    Fintype.card (LayeredIndex K dep) ≤ 2 * K.Q ^ 14 ∧ Fintype.card (DigitLayerIndex K dep) ≤ 2 * K.Q ^ 14 ∧
      Fintype.card (IsPlaneNorm dep) ≤ 2 * K.Q ^ 14 := by
  have hc := hS.card
  have hP : 100 ≤ K.Q ^ 13 := by simpa using hN.hundred_mul_pow_le_pow_nat (i := 0) (j := 13) (by norm_num)
  have key : Fintype.card (SignedDigitExpansion dep) * (K.Q ^ 13 + 3) ≤ 2 * K.Q ^ 14 :=
    calc Fintype.card (SignedDigitExpansion dep) * (K.Q ^ 13 + 3) ≤ K.Q * (K.Q ^ 13 + 3) := Nat.mul_le_mul_right _ hc
      _ ≤ K.Q * (2 * K.Q ^ 13) := Nat.mul_le_mul_left _ (by omega)
      _ = 2 * K.Q ^ 14 := by ring
  have h1 : Fintype.card (SignedDigitExpansion dep) * (K.Q ^ 13 + 1) ≤ Fintype.card (SignedDigitExpansion dep) * (K.Q ^ 13 + 3) :=
    Nat.mul_le_mul_left _ (by omega)
  have h2 : Fintype.card (SignedDigitExpansion dep) * 2 ≤ Fintype.card (SignedDigitExpansion dep) * (K.Q ^ 13 + 3) :=
    Nat.mul_le_mul_left _ (by omega)
  have e : Fintype.card (SignedDigitExpansion dep) * (K.Q ^ 13 + 1) + Fintype.card (SignedDigitExpansion dep) * 2 =
      Fintype.card (SignedDigitExpansion dep) * (K.Q ^ 13 + 3) := by ring
  simp only [LayeredIndex, DigitLayerIndex, IsPlaneNorm, Fintype.card_sum, Fintype.card_prod, Fintype.card_fin, Fintype.card_bool]
  exact ⟨e ▸ key, h1.trans key, h2.trans key⟩

theorem scaled_coord_weight_le (o i : ℕ) (j : Fin n) : (scaledCoordWeight o i j : ℝ) ≤ (if (j : ℕ) = o then (i : ℝ) else 0) + 1 := by
  unfold scaledCoordWeight
  split_ifs <;> simp

theorem sum_scaled_coord_weight_le (o i : ℕ) : ∑ j : Fin n, (scaledCoordWeight o i j : ℝ) ≤ i + n := by
  have hr : ∑ j : Fin n, (if (j : ℕ) = o then (i : ℝ) else 0) =
      ∑ k ∈ Finset.range n, (if k = o then (i : ℝ) else 0) :=
    Fin.sum_univ_eq_sum_range (fun k => if k = o then (i : ℝ) else 0) n
  calc ∑ j : Fin n, (scaledCoordWeight o i j : ℝ) ≤ ∑ j : Fin n, ((if (j : ℕ) = o then (i : ℝ) else 0) + 1) :=
        Finset.sum_le_sum fun j _ => scaled_coord_weight_le o i j
    _ = (if o ∈ Finset.range n then (i : ℝ) else 0) + n := by
        rw [Finset.sum_add_distrib, hr, Finset.sum_ite_eq']
        simp
    _ ≤ i + n := by split_ifs <;> simp

theorem sum_scaled_coord_weight_le_three_pow (hN : K.Admissible6) {o i : ℕ} (hi : i ≤ K.Q ^ 13 + 1) :
    ∑ j : Fin n, (scaledCoordWeight o i j : ℝ) ≤ 3 * (K.Q : ℝ) ^ 13 := by
  have h1 := sum_scaled_coord_weight_le (n := n) o i
  have h2 : (i : ℝ) ≤ (K.Q : ℝ) ^ 13 + 1 := by exact_mod_cast hi
  have h3 := hN.n_le_Q
  have h4 : (K.Q : ℝ) ≤ (K.Q : ℝ) ^ 13 := by simpa using hN.pow_mono2 (i := 1) (j := 13) (by norm_num)
  have h5 := hN.one_le_lam_pow 13
  linarith

theorem sum_prod_le_card_mul_of_sum_le2 {σ : Type} [Fintype σ] (f : σ × Fin n → ℝ≥0) (M : ℝ)
    (h : ∀ y, ∑ j, (f (y, j) : ℝ) ≤ M) : ∑ x, (f x : ℝ) ≤ Fintype.card σ * M := by
  rw [Fintype.sum_prod_type]
  calc ∑ y, ∑ j, (f (y, j) : ℝ) ≤ ∑ _y : σ, M := Finset.sum_le_sum fun y _ => h y
    _ = Fintype.card σ * M := by rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]

theorem sum_layer_action_le_three_mul_pow (hN : K.Admissible6) (hτ : ∀ l, τ l ≤ 1) (y : DigitLayerIndex K dep) :
    ∑ j, (activeLayerWeight K dep τ (y, j) : ℝ) ≤ 3 * (K.Q : ℝ) ^ 13 := by
  by_cases hc : (y.2 : ℕ) < top K τ (G.SignedDigitExpansion.slot y.1)
  · simp only [activeLayerWeight, if_pos hc]
    exact sum_scaled_coord_weight_le_three_pow hN ((Nat.sub_le _ _).trans (top_le_pow_add_one hN hτ _))
  · simp only [activeLayerWeight, if_neg hc, NNReal.coe_zero, Finset.sum_const_zero]
    positivity

theorem sum_action_le_three_mul_pow (hN : K.Admissible6) (hτ : ∀ l, τ l ≤ 1) :
    ∀ x : LayeredIndex K dep, ∑ j, (action2 K dep τ (x, j) : ℝ) ≤ 3 * (K.Q : ℝ) ^ 13
  | .inl y => sum_layer_action_le_three_mul_pow hN hτ y
  | .inr (β, false) => sum_scaled_coord_weight_le_three_pow hN (Nat.zero_le _)
  | .inr (_, true) => by
    show ∑ _j : Fin n, ((0 : ℝ≥0) : ℝ) ≤ _
    simp only [NNReal.coe_zero, Finset.sum_const_zero]
    positivity

theorem sum_exception_rate_le (hN : K.Admissible6) (hτ : ∀ l, τ l ≤ 1) (ω : ι → ℝ≥0) :
    ∀ x : IsPlaneNorm dep, ∑ j, (exceptionRateNNReal K dep τ ω (x, j) : ℝ) ≤ 3 * (K.Q : ℝ) ^ 13
  | (β, true) => by
    by_cases hc : ω (G.SignedDigitExpansion.slot β) = τ (G.SignedDigitExpansion.slot β)
    · simp only [exceptionRateNNReal, if_pos hc]
      exact sum_scaled_coord_weight_le_three_pow hN (tagged_rows_le_of_tau_le_one (hτ _))
    · simp only [exceptionRateNNReal, if_neg hc, NNReal.coe_zero, Finset.sum_const_zero]
      positivity
  | (_, false) => by
    show ∑ _j : Fin n, ((0 : ℝ≥0) : ℝ) ≤ _
    simp only [NNReal.coe_zero, Finset.sum_const_zero]
    positivity

theorem mul_three_pow_le_pow_of_le (hN : K.Admissible6) {c : ℕ} (hc : c ≤ 2 * K.Q ^ 14) : (c : ℝ) * (3 * (K.Q : ℝ) ^ 13) ≤ (K.Q : ℝ) ^ 28 :=
  have hc' : (c : ℝ) ≤ 2 * (K.Q : ℝ) ^ 14 := by exact_mod_cast hc
  calc (c : ℝ) * (3 * (K.Q : ℝ) ^ 13) ≤ 2 * (K.Q : ℝ) ^ 14 * (3 * (K.Q : ℝ) ^ 13) :=
        mul_le_mul_of_nonneg_right hc' (by positivity)
    _ = 6 * (K.Q : ℝ) ^ 27 := by ring
    _ ≤ K.Q * (K.Q : ℝ) ^ 27 := mul_le_mul_of_nonneg_right (by linarith [hN.hundred_le_Q]) (by positivity)
    _ = (K.Q : ℝ) ^ 28 := by ring

theorem of_admissible (hN : K.Admissible6) (hS : RectangleRepresentation K dep τ) : LayeredChainIndexLaws K dep τ where
  hRowBounds _ := tagged_rows_bounds (hS.tau _)
  top_mem l := ⟨le_max_left _ _, le_max_right _ _, top_le_pow_add_one hN hS.tau l, fun h =>
    max_eq_left (r_zero_le_of_two_x_le hN (by linarith [hN.xs2.2.2.2.2.2]))⟩
  hInj33 _ _ _ _ hi hi' h := chain_index_injective_of_le_top (top_le_pow_add_one hN hS.tau) hi hi' h
  hChainNe β β' i := chain_index_ne_inr_true2 β β' i
  hTop13 x hx := by
    obtain ⟨c, hc⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.sub_ne_zero_of_lt hx)
    rw [hc, chain_index_succ2 (top_le_pow_add_one hN hS.tau)]
    exact congrArg (fun k => Sum.inl (x.1, k)) (Fin.ext (by dsimp only; omega))
  chainIndexInlSpec _ _ _ hi h := chainIndex_inl_spec (top_le_pow_add_one hN hS.tau) hi h
  valueAt β i hi := budget_chain_index2 (top_le_pow_add_one hN hS.tau) β i hi
  hWeight17 β i j hi := action_chain_index_eq_scaled_coord_weight (top_le_pow_add_one hN hS.tau) β i j hi
  hBaseEq7 β j := prod_a_base_false β j
  compat7 β i := interlacing_scaled_coord_weight_succ hS β i
  kind := ⟨fun
    | _, 0, _ => rfl
    | β, i + 1, hi => by
      rw [chain_index_succ2 (top_le_pow_add_one hN hS.tau)]
      exact decide_eq_true (Nat.sub_ne_zero_of_lt hi), fun
    | (β, false) => by
      rw [base_val_eq_origin]
      rfl
    | (_, true) => rfl⟩
  injective9 := base_map_injective2
  weightSpec3 ω := extended_endpoint_weight_spec ω
  card := by
    obtain ⟨h1, h2, h3⟩ := index_card_bounds_of_rectangle hN hS
    have hPowLe : 2 * K.Q ^ 14 ≤ K.Q ^ 15 := by
      calc 2 * K.Q ^ 14 ≤ K.Q * K.Q ^ 14 := Nat.mul_le_mul_right _ (by linarith [hN.Q_lower_bound])
        _ = K.Q ^ 15 := by ring
    exact ⟨h1.trans hPowLe, h2.trans hPowLe, h3.trans hPowLe⟩
  size x := by
    have hzs := hN.xs2
    have hRatioNonneg : 0 ≤ K.J / (K.Q : ℝ) ^ 12 := div_nonneg hN.j_pos.le (hN.prime_pow_real_pos 12).le
    have hW : K.hXAux ≤ K.kernelMap := by linarith [hzs.1, hzs.2.2.2.1]
    match x with
    | .inl y =>
      refine ⟨.inr ⟨_, (Nat.sub_le _ _).trans (top_le_pow_add_one hN hS.tau _), fun h => ?_, rfl⟩,
        hW.trans (le_add_of_nonneg_right (mul_nonneg (Nat.cast_nonneg _) hN.L_pos.le))⟩
      rw [not_not.1 (of_decide_eq_false h)]
      exact le_max_right _ _
    | .inr (_, false) => exact ⟨.inr ⟨0, Nat.zero_le _, nofun, (by simp : K.kernelMap = K.kernelMap + (0 : ℕ) * K.L)⟩, hW⟩
    | .inr (_, true) => exact ⟨.inl ⟨rfl, rfl⟩, le_refl _⟩
  sum := by
    obtain ⟨hI, hY, hOmega⟩ := index_card_bounds_of_rectangle hN hS
    refine ⟨?_, ?_, fun ω => ?_⟩
    · exact (sum_prod_le_card_mul_of_sum_le2 _ _ (sum_layer_action_le_three_mul_pow hN hS.tau)).trans (mul_three_pow_le_pow_of_le hN hY)
    · exact (sum_prod_le_card_mul_of_sum_le2 _ _ (sum_action_le_three_mul_pow hN hS.tau)).trans (mul_three_pow_le_pow_of_le hN hI)
    · exact (sum_prod_le_card_mul_of_sum_le2 _ _ (sum_exception_rate_le hN hS.tau ω)).trans (mul_three_pow_le_pow_of_le hN hOmega)

end LayeredChainIndexLaws

theorem layered_chain_index_reduction : chainIndexLawsStatement := by
  intro _ _ _ _ _ _ _ _ hN hS
  exact LayeredChainIndexLaws.of_admissible hN hS

end ArithmeticCore.NumberFields.SlopeEstimates.Bounded2
