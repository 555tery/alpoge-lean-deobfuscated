/- Reading edition
Establishes injectivity, cardinality, scale, total weight, and interlacing properties for
chain indices and embeddings, together with shear and transfer commutation identities on
integer vectors.
-/

import P.ExplicitBounds.P.PrimeFrameAndStageData
import P.ExplicitBounds.S.ScaleParameterInequalities

open scoped NNReal BigOperators
noncomputable section
namespace ArithBounds.InfiniteDepthScaling
open AuxiliaryTheory AuxiliaryTheory.EffectiveMixedShimuraModelForm MetricCone ArithmeticCore
open ArithmeticCore.G (SignedDigitExpansion IsPlaneNorm)

variable {A : ArithmeticModel} {d : DegreeTheory A} {n : ℕ} {ι : Type} [Fintype ι] [DecidableEq ι]
  {K : ScaleParameters d n} {dep : ι → ℕ} {τ : ι → ℝ≥0}

omit [DecidableEq ι] [Fintype ι] in
private theorem stepCount_le_pow_add_one {l : ι} (hτ : τ l ≤ 1) : chainLength2 K τ l ≤ K.Q ^ 13 + 1 := by
  have h : (τ l : ℝ) * (K.Q : ℝ) ^ 13 ≤ ((K.Q ^ 13 : ℕ) : ℝ) := by
    push_cast
    exact mul_le_of_le_one_left (by positivity) (by exact_mod_cast hτ)
  exact Nat.succ_le_succ (Nat.ceil_le.2 h)

omit [DecidableEq ι] in
theorem stepCount_bounds (hs : DepthWeightBounds K dep τ) (l : ι) :
    1 ≤ chainLength2 K τ l ∧ chainLength2 K τ l ≤ K.Q ^ 13 + 1 ∧
      τ l * (K.Q : ℝ) ^ 13 + 1 ≤ chainLength2 K τ l ∧ chainLength2 K τ l ≤ τ l * (K.Q : ℝ) ^ 13 + 2 := by
  have hx : 0 ≤ (τ l : ℝ) * (K.Q : ℝ) ^ 13 := by positivity
  refine ⟨Nat.succ_pos _, stepCount_le_pow_add_one (hs.tauLeOne l), ?_, ?_⟩ <;>
    simp only [chainLength2, Nat.cast_add, Nat.cast_one]
  · linarith [Nat.le_ceil ((τ l : ℝ) * (K.Q : ℝ) ^ 13)]
  · linarith [Nat.ceil_lt_add_one hx]

omit [DecidableEq ι] [Fintype ι] in
private theorem chainIndex_succ_eq_inl (β : SignedDigitExpansion dep) {i : ℕ} (hi : i ≤ K.Q ^ 13) :
    chainIndex K dep β (i + 1) = .inl (β, ⟨i, Nat.lt_succ_of_le hi⟩) := by
  simp only [chainIndex, Sum.inl.injEq, Prod.mk.injEq, true_and]
  exact Fin.ext (Nat.mod_eq_of_lt (Nat.lt_succ_of_le hi))

omit [DecidableEq ι] [Fintype ι] in
theorem chainIndex_injective_on_le {β β' : SignedDigitExpansion dep} {i i' : ℕ} (hi : i ≤ K.Q ^ 13 + 1) (hi' : i' ≤ K.Q ^ 13 + 1)
    (he : chainIndex K dep β i = chainIndex K dep β' i') : β = β' ∧ i = i' := by
  rcases i with _ | i <;> rcases i' with _ | i'
  · simpa [chainIndex] using he
  · simp [chainIndex] at he
  · simp [chainIndex] at he
  · rw [chainIndex_succ_eq_inl β (by omega), chainIndex_succ_eq_inl β' (by omega)] at he
    simp only [Sum.inl.injEq, Prod.mk.injEq, Fin.mk.injEq] at he
    exact ⟨he.1, by rw [he.2]⟩

omit [DecidableEq ι] [Fintype ι] in
theorem chainIndex_ne_inr_true (β β' : SignedDigitExpansion dep) (i : ℕ) : chainIndex K dep β i ≠ .inr (β', true) := by
  cases i <;> simp [chainIndex]

omit [DecidableEq ι] [Fintype ι] in
theorem chainIndex_inl_eq (x : ChainPosition K dep) : chainIndex K dep x.1 ((x.2 : ℕ) + 1) = .inl x :=
  chainIndex_succ_eq_inl x.1 (Nat.le_of_lt_succ x.2.2)

omit [DecidableEq ι] [Fintype ι] in
theorem scaleAt_chainIndex (β : SignedDigitExpansion dep) {i : ℕ} (hi : i ≤ K.Q ^ 13 + 1) :
    extendedFrameSize K dep (chainIndex K dep β i) = K.errorTerm + i * K.chainSpacing := by
  cases i with
  | zero => simp [chainIndex, extendedFrameSize]
  | succ i =>
    rw [chainIndex_succ_eq_inl β (by omega)]
    rfl

omit [DecidableEq ι] in
theorem fullWeight_chainIndex (hs : DepthWeightBounds K dep τ) (β : SignedDigitExpansion dep) {i : ℕ}
    (hi : i ≤ chainLength2 K τ (G.SignedDigitExpansion.slot β)) (j : Fin n) :
    stepWeight K dep τ (chainIndex K dep β i, j) = depthWeight (G.SignedDigitExpansion.depth3 β) i j := by
  cases i with
  | zero => rfl
  | succ i =>
    rw [chainIndex_succ_eq_inl β (Nat.le_of_succ_le_succ (hi.trans (stepCount_le_pow_add_one (hs.tauLeOne _))))]
    exact ite_eq_left hi

omit [DecidableEq ι] [Fintype ι] in
private theorem embed_false_eq_inl (hτ : ∀ l, τ l ≤ 1) (β : SignedDigitExpansion dep) :
    ∃ i : Fin (K.Q ^ 13 + 1), chainLength2 K τ (G.SignedDigitExpansion.slot β) = (i : ℕ) + 1 ∧
      endpointIndex K dep τ (β, false) = .inl (β, i) := by
  have h := stepCount_le_pow_add_one (K := K) (hτ (G.SignedDigitExpansion.slot β))
  exact ⟨⟨_, Nat.lt_of_succ_le h⟩, rfl, chainIndex_succ_eq_inl β (Nat.le_of_succ_le_succ h)⟩

omit [DecidableEq ι] [Fintype ι] in
@[simp] private theorem embed_true_eq_inr (β : SignedDigitExpansion dep) :
    endpointIndex K dep τ (β, true) = .inr (β, true) := rfl

omit [DecidableEq ι] in
theorem chainWeight_embed_false (hs : DepthWeightBounds K dep τ) (β : SignedDigitExpansion dep) (j : Fin n) :
    baseWeight2 K dep τ (endpointIndex K dep τ (β, false), j) =
      depthWeight (G.SignedDigitExpansion.depth3 β) (chainLength2 K τ (G.SignedDigitExpansion.slot β)) j := by
  obtain ⟨i, hi, hf⟩ := embed_false_eq_inl (K := K) hs.tauLeOne β
  rw [hf, hi]
  exact ite_eq_left hi.ge

omit [DecidableEq ι] [Fintype ι] in
private theorem stepProfile_eq_prefixWeight {o : ℕ} (ho : o < n) (i : ℕ) :
    (depthWeight (n := n) o i : Fin n → ℝ≥0) = prefixWeight ⟨o, ho⟩ i := by
  funext j
  unfold depthWeight prefixWeight
  by_cases h1 : (j : ℕ) = o <;> by_cases h2 : (j : ℕ) < o <;>
    simp [h1, h2, Fin.ext_iff, Fin.lt_def]

omit [DecidableEq ι] in
theorem stepProfile_succ_interlacingTails (hs : DepthWeightBounds K dep τ) (β : SignedDigitExpansion dep) (i : ℕ) :
    InterlacingTails (depthWeight (n := n) (G.SignedDigitExpansion.depth3 β) (i + 1)) (depthWeight
        (G.SignedDigitExpansion.depth3 β) i) := by
  have ho : G.SignedDigitExpansion.depth3 β < n := lt_of_lt_of_le β.2 (hs.depBounds (G.SignedDigitExpansion.slot β)).2
  rw [stepProfile_eq_prefixWeight ho, stepProfile_eq_prefixWeight ho]
  exact staircase_succ_dominated _ i

omit [DecidableEq ι] in
theorem embed_injective (hs : DepthWeightBounds K dep τ) : Function.Injective (endpointIndex K dep τ) := by
  have hr := fun l => stepCount_le_pow_add_one (K := K) (hs.tauLeOne l)
  rintro ⟨β, _ | _⟩ ⟨β', _ | _⟩ h
  · rw [(chainIndex_injective_on_le (hr _) (hr _) h).1]
  · exact (chainIndex_ne_inr_true β β' (chainLength2 K τ (G.SignedDigitExpansion.slot β)) h).elim
  · exact (chainIndex_ne_inr_true β' β (chainLength2 K τ (G.SignedDigitExpansion.slot β')) h.symm).elim
  · simp only [embed_true_eq_inr, Sum.inr.injEq, Prod.mk.injEq, and_true] at h
    rw [h]

omit [DecidableEq ι] [Fintype ι] in
theorem extTargetWeight_embed_and_outside (ω : ι → ℝ≥0) :
    (∀ α j, extendedMatchedWeight K dep τ ω (endpointIndex K dep τ α, j) = matchedEndpointWeight K dep τ ω (α, j)) ∧
      ∀ x, x.1 ∉ Set.range (endpointIndex K dep τ) → extendedMatchedWeight K dep τ ω x = 0 := by
  refine ⟨?_, ?_⟩
  · rintro ⟨β, _ | _⟩ j <;> rfl
  · rintro ⟨x | ⟨β, _ | _⟩, j⟩ hx
    · rfl
    · rfl
    · exact (hx ⟨(β, true), rfl⟩).elim

omit [DecidableEq ι] in
private theorem card_indexTypes_le_two_mul_pow (h : K.NumericalBounds3) (hs : DepthWeightBounds K dep τ) :
    Fintype.card (ExtendedFrameIndex K dep) ≤ 2 * K.Q ^ 14 ∧
      Fintype.card (ChainPosition K dep) ≤ 2 * K.Q ^ 14 ∧ Fintype.card (IsPlaneNorm dep) ≤ 2 * K.Q ^ 14 := by
  have h13 : K.Q ^ 13 + 3 ≤ 2 * K.Q ^ 13 := by
    have := h.hundred_mul_q_pow_le_nat (i := 0) (j := 13) (by norm_num)
    rw [pow_zero] at this
    omega
  have key : Fintype.card (SignedDigitExpansion dep) * (K.Q ^ 13 + 3) ≤ 2 * K.Q ^ 14 :=
    calc Fintype.card (SignedDigitExpansion dep) * (K.Q ^ 13 + 3) ≤ K.Q * (2 * K.Q ^ 13) :=
          Nat.mul_le_mul hs.cardLe h13
      _ = 2 * K.Q ^ 14 := by ring
  simp only [ExtendedFrameIndex, ChainPosition, IsPlaneNorm, Fintype.card_sum, Fintype.card_prod, Fintype.card_fin,
    Fintype.card_bool]
  refine ⟨?_, ?_, ?_⟩ <;> nlinarith [key, Nat.zero_le (Fintype.card (SignedDigitExpansion dep))]

omit [DecidableEq ι] in
theorem card_indexTypes_le_pow (h : K.NumericalBounds3) (hs : DepthWeightBounds K dep τ) :
    Fintype.card (ExtendedFrameIndex K dep) ≤ K.Q ^ 15 ∧ Fintype.card (ChainPosition K dep) ≤ K.Q ^ 15 ∧
      Fintype.card (IsPlaneNorm dep) ≤ K.Q ^ 15 := by
  obtain ⟨h1, h2, h3⟩ := card_indexTypes_le_two_mul_pow h hs
  have hTwoQPowLe : 2 * K.Q ^ 14 ≤ K.Q ^ 15 :=
    calc 2 * K.Q ^ 14 ≤ K.Q * K.Q ^ 14 := Nat.mul_le_mul_right _ (by linarith [h.Q_lower_bound])
      _ = K.Q ^ 15 := by ring
  exact ⟨h1.trans hTwoQPowLe, h2.trans hTwoQPowLe, h3.trans hTwoQPowLe⟩

omit [DecidableEq ι] [Fintype ι] in
theorem scaleAt_mem_sizes_and_ge_base (h : K.NumericalBounds3) (x : ExtendedFrameIndex K dep) :
    extendedFrameSize K dep x ∈ K.level.sizes ∧ K.scaleSq ≤ extendedFrameSize K dep x := by
  obtain ⟨hX, -, -, hW, -⟩ := h.scaleWidthBound
  have hJDivQNonneg : 0 ≤ K.J / (K.Q : ℝ) ^ 12 := div_nonneg h.j_pos.le (h.q_pow_pos 12).le
  have hKLe : K.scaleSq ≤ K.errorTerm := by linarith
  rcases x with y | ⟨β, _ | _⟩
  · refine ⟨h.sizesMem.2 _ (Nat.succ_le_of_lt y.2.2), ?_⟩
    have : 0 ≤ (((y.2 : ℕ) + 1 : ℕ) : ℝ) * K.chainSpacing :=
      mul_nonneg (Nat.cast_nonneg _) h.chain_spacing_pos.le
    exact hKLe.trans (le_add_of_nonneg_right this)
  · refine ⟨?_, hKLe⟩
    simpa [extendedFrameSize] using h.sizesMem.2 0 (Nat.zero_le _)
  · exact ⟨h.sizesMem.1, le_rfl⟩

private theorem stepProfile_le_ite_add_one2 (o i : ℕ) (j : Fin n) :
    (depthWeight o i j : ℝ) ≤ (if (j : ℕ) = o then (i : ℝ) else 0) + 1 := by
  unfold depthWeight
  split_ifs <;> simp

private theorem sum_stepProfile_le_add_dim (o i : ℕ) : ∑ j : Fin n, (depthWeight o i j : ℝ) ≤ i + n :=
  calc ∑ j : Fin n, (depthWeight o i j : ℝ)
      ≤ ∑ j : Fin n, ((if (j : ℕ) = o then (i : ℝ) else 0) + 1) :=
        Finset.sum_le_sum fun j _ => stepProfile_le_ite_add_one2 o i j
    _ = (if o ∈ Finset.range n then (i : ℝ) else 0) + n := by
        rw [Finset.sum_add_distrib, Fin.sum_univ_eq_sum_range (fun k => if k = o then (i : ℝ)
          else 0) n, Finset.sum_ite_eq']
        simp
    _ ≤ i + n := by split_ifs <;> simp

private theorem sum_stepProfile_le_three_mul_pow (h : K.NumericalBounds3) {o i : ℕ} (hi : i ≤ K.Q ^ 13 + 1) :
    ∑ j : Fin n, (depthWeight o i j : ℝ) ≤ 3 * (K.Q : ℝ) ^ 13 := by
  have h1 := sum_stepProfile_le_add_dim (n := n) o i
  have h2 : (i : ℝ) ≤ (K.Q : ℝ) ^ 13 + 1 := by exact_mod_cast hi
  have h3 : (K.Q : ℝ) ≤ (K.Q : ℝ) ^ 13 := by
    simpa using h.q_pow_mono (i := 1) (j := 13) (by norm_num)
  linarith [h.n_le_q_real, h.one_le_q_pow_real 13]

private theorem sum_prod_le_card_mul {σ : Type} [Fintype σ] (f : σ × Fin n → ℝ≥0) (M : ℝ)
    (h : ∀ y, ∑ j, (f (y, j) : ℝ) ≤ M) : ∑ x, (f x : ℝ) ≤ Fintype.card σ * M := by
  rw [Fintype.sum_prod_type]
  simpa using Finset.sum_le_sum fun y (_ : y ∈ Finset.univ) => h y

omit [DecidableEq ι] [Fintype ι] in
private theorem sum_innerWeight_le_three_mul_pow (h : K.NumericalBounds3) (y : ChainPosition K dep) :
    ∑ j, (chainWeight K dep τ (y, j) : ℝ) ≤ 3 * (K.Q : ℝ) ^ 13 := by
  by_cases hc : (y.2 : ℕ) + 1 ≤ chainLength2 K τ (G.SignedDigitExpansion.slot y.1)
  · simpa only [chainWeight, hc, ↓reduceIte] using
      sum_stepProfile_le_three_mul_pow h (Nat.succ_le_of_lt y.2.2)
  · simp [chainWeight, hc]

omit [DecidableEq ι] [Fintype ι] in
private theorem sum_fullWeight_le_three_mul_pow (h : K.NumericalBounds3) (x : ExtendedFrameIndex K dep) :
    ∑ j, (stepWeight K dep τ (x, j) : ℝ) ≤ 3 * (K.Q : ℝ) ^ 13 := by
  rcases x with y | ⟨β, _ | _⟩
  · exact sum_innerWeight_le_three_mul_pow h y
  · exact sum_stepProfile_le_three_mul_pow h (Nat.zero_le _)
  · simp [stepWeight]

omit [DecidableEq ι] [Fintype ι] in
private theorem sum_targetWeight_le_three_mul_pow (h : K.NumericalBounds3) (hτ : ∀ l, τ l ≤ 1) (ω : ι → ℝ≥0)
    (x : IsPlaneNorm dep) : ∑ j, (matchedEndpointWeight K dep τ ω (x, j) : ℝ) ≤ 3 * (K.Q : ℝ) ^ 13 := by
  rcases x with ⟨β, _ | _⟩
  · simp [matchedEndpointWeight]
  · by_cases hc : ω (G.SignedDigitExpansion.slot β) = τ (G.SignedDigitExpansion.slot β)
    · simpa only [matchedEndpointWeight, hc, ↓reduceIte] using
        sum_stepProfile_le_three_mul_pow h (stepCount_le_pow_add_one (hτ _))
    · simp [matchedEndpointWeight, hc]

private theorem mul_three_mul_pow_le_pow (h : K.NumericalBounds3) {c : ℕ} (hc : c ≤ 2 * K.Q ^ 14) :
    (c : ℝ) * (3 * (K.Q : ℝ) ^ 13) ≤ (K.Q : ℝ) ^ 28 := by
  have hc' : (c : ℝ) ≤ 2 * (K.Q : ℝ) ^ 14 := by exact_mod_cast hc
  calc (c : ℝ) * (3 * (K.Q : ℝ) ^ 13) ≤ 2 * (K.Q : ℝ) ^ 14 * (3 * (K.Q : ℝ) ^ 13) := by gcongr
    _ = 6 * (K.Q : ℝ) ^ 27 := by ring
    _ ≤ K.Q * (K.Q : ℝ) ^ 27 := by gcongr; linarith [h.hundred_le_q_real]
    _ = (K.Q : ℝ) ^ 28 := by ring

omit [DecidableEq ι] in
theorem total_weights_le_pow (h : K.NumericalBounds3) (hs : DepthWeightBounds K dep τ) :
    ∑ x, (chainWeight K dep τ x : ℝ) ≤ (K.Q : ℝ) ^ 28 ∧
      ∑ x, (stepWeight K dep τ x : ℝ) ≤ (K.Q : ℝ) ^ 28 ∧
      ∀ ω, ∑ x, (matchedEndpointWeight K dep τ ω x : ℝ) ≤ (K.Q : ℝ) ^ 28 := by
  obtain ⟨hI, hY, hN⟩ := card_indexTypes_le_two_mul_pow h hs
  exact ⟨(sum_prod_le_card_mul _ _ (sum_innerWeight_le_three_mul_pow h)).trans (mul_three_mul_pow_le_pow h hY),
    (sum_prod_le_card_mul _ _ (sum_fullWeight_le_three_mul_pow h)).trans (mul_three_mul_pow_le_pow h hI),
    fun ω => (sum_prod_le_card_mul _ _ (sum_targetWeight_le_three_mul_pow h hs.tauLeOne ω)).trans
      (mul_three_mul_pow_le_pow h hN)⟩

private theorem baseShear_inr_false (y : ι → ℤ) (v : ExtendedFrameIndex K dep → ℤ) (β : SignedDigitExpansion dep) :
    initialShear K dep y v (.inr (β, false)) =
      v (.inr (β, false)) + y (G.SignedDigitExpansion.slot β) * v (.inr (β, true)) := by
  simp [initialShear, coordinateShear]

theorem topShear_comp_embed (hs : DepthWeightBounds K dep τ) (z : ι → ℤ)
    (v : ExtendedFrameIndex K dep → ℤ) :
    endpointShear K dep τ z v ∘ endpointIndex K dep τ = G.survives dep z (v ∘ endpointIndex K dep τ) := by
  funext α
  rcases α with ⟨β, _ | _⟩
  · have hinj : ∀ b : SignedDigitExpansion dep, endpointIndex K dep τ (b, false) = endpointIndex K dep τ (β, false) ↔ b = β :=
      fun b => ⟨fun h => by simpa using embed_injective hs h, fun h => h ▸ rfl⟩
    simp [endpointShear, coordinateShear, hinj, G.survives]
  · have hNeInrTrue : ∀ b : SignedDigitExpansion dep, endpointIndex K dep τ (b, false) ≠ .inr (β, true) := fun b => by
      obtain ⟨i, -, hb⟩ := embed_false_eq_inl (K := K) hs.tauLeOne b
      rw [hb]
      exact Sum.inl_ne_inr
    simp [endpointShear, coordinateShear, G.survives, hNeInrTrue]

theorem baseShear_inl (y : ι → ℤ) (v : ExtendedFrameIndex K dep → ℤ) (x : ChainPosition K dep) :
    initialShear K dep y v (.inl x) = v (.inl x) := by
  simp [initialShear, coordinateShear]

theorem transfer_comp_baseShear_embed (hs : DepthWeightBounds K dep τ) (u : ℤ) (y : ι → ℤ)
    (v : ExtendedFrameIndex K dep → ℤ) :
    chainPrefixTransform K dep τ u (initialShear K dep y v) ∘ endpointIndex K dep τ =
      G.survives dep (fun l => y l * u ^ chainLength2 K τ l) (chainPrefixTransform K dep τ u v ∘ endpointIndex K dep τ) := by
  funext α
  rcases α with ⟨β, _ | _⟩
  · obtain ⟨i, hi, hb⟩ := embed_false_eq_inl (K := K) hs.tauLeOne β
    simp only [Function.comp_apply, G.survives, smul_eq_mul, hb, embed_true_eq_inr, chainPrefixTransform, hi, le_refl,
      ↓reduceIte, Finset.sum_range_succ', chainIndex, baseShear_inl, baseShear_inr_false, Nat.sub_zero]
    ring
  · simp [chainPrefixTransform, initialShear, coordinateShear, G.survives]

omit [DecidableEq ι] in
theorem transfer_embed_false_decomp (hs : DepthWeightBounds K dep τ) (u : ℤ) (β : SignedDigitExpansion dep) :
    ∃ f : (ChainPosition K dep → ℤ) → ℤ, ∀ v, chainPrefixTransform K dep τ u v (endpointIndex K dep τ (β, false)) =
      f (v ∘ Sum.inl) + u ^ chainLength2 K τ (G.SignedDigitExpansion.slot β) * v (.inr (β, false)) := by
  obtain ⟨i, hi, hb⟩ := embed_false_eq_inl (K := K) hs.tauLeOne β
  refine ⟨fun w => ∑ k ∈ Finset.range ((i : ℕ) + 1),
    u ^ ((i : ℕ) + 1 - (k + 1)) * w (β, Fin.ofNat _ k), fun v => ?_⟩
  simp only [hb, chainPrefixTransform, hi, le_refl, ↓reduceIte, Finset.sum_range_succ', chainIndex, Nat.sub_zero,
    Function.comp_apply]

end ArithBounds.InfiniteDepthScaling
