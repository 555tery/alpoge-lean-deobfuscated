/- Reading edition
Establishes the laws of a layered chain index for admissible rectangle data. Proves
row-count bounds, injectivity, budget and action formulas, cardinality bounds, and
weight-sum estimates of order 3Q¹³.
-/

import P.NumberFields.P.ProofStepStatementRegistry
import P.NumberFields.A.AdmissibleValueContextInequalities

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

theorem tagged_rows_eq_succ (l : ι) : ∃ c, slotExponent K τ l = c + 1 := ⟨_, rfl⟩

theorem chainIndex_succ_of_le (β : SignedDigitExpansion dep) {i : ℕ} (hi : i ≤ K.Q ^ 13) :
    chainIndex K dep β (i + 1) = .inl (β, ⟨i, Nat.lt_succ_of_le hi⟩) := by
  show Sum.inl (β, Fin.ofNat _ i) = _
  congr
  exact Fin.ext (by simp [Nat.mod_eq_of_lt (Nat.lt_succ_of_le hi)])

theorem chainIndex_inj_of_le {β β' : SignedDigitExpansion dep} : ∀ {i i' : ℕ}, i ≤ K.Q ^ 13 + 1 → i' ≤ K.Q ^ 13 + 1 →
    chainIndex K dep β i = chainIndex K dep β' i' → β = β' ∧ i = i'
  | 0, 0, _, _, h => by
    simp only [chainIndex, Sum.inr.injEq, Prod.mk.injEq] at h
    exact ⟨h.1, rfl⟩
  | 0, _ + 1, _, _, h => by simp [chainIndex] at h
  | _ + 1, 0, _, _, h => by simp [chainIndex] at h
  | i + 1, i' + 1, hi, hi', h => by
    rw [chainIndex_succ_of_le β (Nat.le_of_succ_le_succ hi), chainIndex_succ_of_le β' (Nat.le_of_succ_le_succ hi')] at h
    simp only [Sum.inl.injEq, Prod.mk.injEq, Fin.mk.injEq] at h
    exact ⟨h.1, by rw [h.2]⟩

theorem chainIndex_ne_inr_true2 (β β' : SignedDigitExpansion dep) : ∀ i, chainIndex K dep β i ≠ .inr (β', true)
  | 0 => by simp [chainIndex]
  | _ + 1 => by simp [chainIndex]

theorem budget_chainIndex (β : SignedDigitExpansion dep) : ∀ i, i ≤ K.Q ^ 13 + 1 → budget K dep (chainIndex K dep β i) = K.kernelMap + i * K.L
  | 0, _ => by simp [chainIndex, budget]
  | i + 1, hi => by
    rw [chainIndex_succ_of_le β (Nat.le_of_succ_le_succ hi)]
    rfl

theorem action_chainIndex (hτ : ∀ l, τ l ≤ 1) (β : SignedDigitExpansion dep) :
    ∀ (i : ℕ) (j : Fin n), i ≤ slotExponent K τ (G.SignedDigitExpansion.slot β) → action2 K dep τ (chainIndex K dep β i, j) = scaledCoordWeight (G.SignedDigitExpansion.depth3 β) i j
  | 0, _, _ => rfl
  | i + 1, j, hi => by
    rw [chainIndex_succ_of_le β (Nat.le_of_succ_le_succ (hi.trans (tagged_rows_le_of_tau_le_one (hτ _))))]
    exact if_pos hi

theorem prodA_base_proof (hτ : ∀ l, τ l ≤ 1) (β : SignedDigitExpansion dep) (j : Fin n) :
    prodA K dep τ (base_proof K dep τ (β, false), j) = scaledCoordWeight (G.SignedDigitExpansion.depth3 β) (slotExponent K τ (G.SignedDigitExpansion.slot β)) j := by
  obtain ⟨c, hc⟩ := tagged_rows_eq_succ (K := K) (τ := τ) (G.SignedDigitExpansion.slot β)
  have hcLe : c ≤ K.Q ^ 13 := by
    have := tagged_rows_le_of_tau_le_one (K := K) (hτ (G.SignedDigitExpansion.slot β))
    rw [hc] at this
    exact Nat.le_of_succ_le_succ this
  show prodA K dep τ (chainIndex K dep β (slotExponent K τ (G.SignedDigitExpansion.slot β)), j) = _
  rw [hc, chainIndex_succ_of_le β hcLe]
  exact if_pos hc.ge

theorem scaled_coord_weight_eq_prefix_weight {o : ℕ} (ho : o < n) (i : ℕ) : (scaledCoordWeight (n := n) o i : Fin n → ℝ≥0) = prefixWeight ⟨o, ho⟩ i := by
  funext j
  unfold scaledCoordWeight prefixWeight
  by_cases h1 : (j : ℕ) = o <;> by_cases h2 : (j : ℕ) < o <;> simp [h1, h2, Fin.ext_iff, Fin.lt_def]

theorem interlacing_scaled_coord_weight_succ (hS : RectangleRepresentation K dep τ) (β : SignedDigitExpansion dep) (i : ℕ) :
    InterlacingTails (scaledCoordWeight (n := n) (G.SignedDigitExpansion.depth3 β) (i + 1)) (scaledCoordWeight (G.SignedDigitExpansion.depth3 β) i) := by
  have ho : G.SignedDigitExpansion.depth3 β < n := lt_of_lt_of_le β.2 (hS.dep_bounds (G.SignedDigitExpansion.slot β)).2
  rw [scaled_coord_weight_eq_prefix_weight ho, scaled_coord_weight_eq_prefix_weight ho]
  exact staircase_succ_dominated _ i

theorem base_proof_injective (hτ : ∀ l, τ l ≤ 1) : Function.Injective (base_proof K dep τ) := by
  rintro ⟨β, _ | _⟩ ⟨β', _ | _⟩ h
  · change chainIndex K dep β (slotExponent K τ (G.SignedDigitExpansion.slot β)) = chainIndex K dep β' (slotExponent K τ (G.SignedDigitExpansion.slot β')) at h
    rw [(chainIndex_inj_of_le (tagged_rows_le_of_tau_le_one (hτ _)) (tagged_rows_le_of_tau_le_one (hτ _)) h).1]
  · exact absurd h (chainIndex_ne_inr_true2 (K := K) β β' (slotExponent K τ (G.SignedDigitExpansion.slot β)))
  · exact absurd h.symm (chainIndex_ne_inr_true2 (K := K) β' β (slotExponent K τ (G.SignedDigitExpansion.slot β')))
  · change (Sum.inr (β, true) : LayeredIndex K dep) = .inr (β', true) at h
    simp only [Sum.inr.injEq, Prod.mk.injEq] at h
    rw [h.1]

theorem extended_endpoint_weight_spec (ω : ι → ℝ≥0) :
    (∀ α j, rightLayerWeights K dep τ ω (base_proof K dep τ α, j) = exceptionRateNNReal K dep τ ω (α, j)) ∧
      ∀ x, x.1 ∉ Set.range (base_proof K dep τ) → rightLayerWeights K dep τ ω x = 0 := by
  refine ⟨?_, ?_⟩
  · rintro ⟨β, _ | _⟩ j
    · obtain ⟨c, hc⟩ := tagged_rows_eq_succ (K := K) (τ := τ) (G.SignedDigitExpansion.slot β)
      show rightLayerWeights K dep τ ω (chainIndex K dep β (slotExponent K τ (G.SignedDigitExpansion.slot β)), j) = exceptionRateNNReal K dep τ ω ((β, false), j)
      rw [hc]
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

theorem sum_active_layer_weight_le (hN : K.Admissible6) (y : DigitLayerIndex K dep) : ∑ j, (activeLayerWeight K dep τ (y, j) : ℝ) ≤ 3 * (K.Q : ℝ) ^ 13 := by
  by_cases hc : (y.2 : ℕ) + 1 ≤ slotExponent K τ (G.SignedDigitExpansion.slot y.1)
  · simp only [activeLayerWeight, if_pos hc]
    exact sum_scaled_coord_weight_le_three_pow hN (Nat.succ_le_of_lt y.2.2)
  · simp only [activeLayerWeight, if_neg hc, NNReal.coe_zero, Finset.sum_const_zero]
    positivity

theorem sum_action_le (hN : K.Admissible6) : ∀ x : LayeredIndex K dep, ∑ j, (action2 K dep τ (x, j) : ℝ) ≤ 3 * (K.Q : ℝ) ^ 13
  | .inl y => sum_active_layer_weight_le hN y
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
  hInj33 _ _ _ _ hi hi' h := chainIndex_inj_of_le hi hi' h
  hChainNe β β' i := chainIndex_ne_inr_true2 β β' i
  hTop13 x := chainIndex_succ_of_le x.1 (Nat.le_of_lt_succ x.2.2)
  valueAt β i hi := budget_chainIndex β i hi
  hWeight17 β i j hi := action_chainIndex hS.tau β i j hi
  hBaseEq7 β j := prodA_base_proof hS.tau β j
  compat7 β i := interlacing_scaled_coord_weight_succ hS β i
  kind := ⟨fun _ i => by cases i <;> rfl, fun
    | (β, false) => by
      change IndexIntegrality.int (chainIndex K dep β (slotExponent K τ (G.SignedDigitExpansion.slot β))) = false
      cases slotExponent K τ (G.SignedDigitExpansion.slot β) <;> rfl
    | (_, true) => rfl⟩
  injective9 := base_proof_injective hS.tau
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
    have hxr : 0 ≤ 2 * K.x * K.r := mul_nonneg (mul_nonneg zero_le_two hN.xs2.2.2.2.2.2) (Nat.cast_nonneg _)
    have hW : K.hXAux ≤ K.kernelMap := by linarith [hzs.1, hzs.2.2.2.1]
    match x with
    | .inl y =>
      have hy : (y.2 : ℕ) + 1 ≤ K.Q ^ 13 + 1 := Nat.succ_le_of_lt y.2.2
      refine ⟨⟨_, hy, rfl⟩, ?_⟩
      show K.hXAux ≤ K.kernelMap + (((y.2 : ℕ) + 1 : ℕ) : ℝ) * K.L
      have : 0 ≤ (((y.2 : ℕ) + 1 : ℕ) : ℝ) * K.L := mul_nonneg (Nat.cast_nonneg _) hN.L_pos.le
      linarith
    | .inr (_, false) =>
      exact ⟨⟨0, Nat.zero_le _, (by simp : K.kernelMap = K.kernelMap + (0 : ℕ) * K.L)⟩, hW⟩
    | .inr (_, true) => exact ⟨rfl, le_refl _⟩
  sum := by
    obtain ⟨hI, hY, hOmega⟩ := index_card_bounds_of_rectangle hN hS
    refine ⟨?_, ?_, fun ω => ?_⟩
    · exact (sum_prod_le_card_mul_of_sum_le2 _ _ (sum_active_layer_weight_le hN)).trans (mul_three_pow_le_pow_of_le hN hY)
    · exact (sum_prod_le_card_mul_of_sum_le2 _ _ (sum_action_le hN)).trans (mul_three_pow_le_pow_of_le hN hI)
    · exact (sum_prod_le_card_mul_of_sum_le2 _ _ (sum_exception_rate_le hN hS.tau ω)).trans (mul_three_pow_le_pow_of_le hN hOmega)

end LayeredChainIndexLaws

theorem layered_chain_index_reduction : chainIndexLawsStatement := by
  intro _ _ _ _ _ _ _ _ hN hS
  exact LayeredChainIndexLaws.of_admissible hN hS

end ArithmeticCore.NumberFields.SlopeEstimates.Bounded2
