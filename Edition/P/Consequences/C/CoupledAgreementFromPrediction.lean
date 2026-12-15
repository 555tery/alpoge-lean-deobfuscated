/- Reading edition
Shows that prediction success of probability at least κ on selected conditioning fibres
yields coupled agreement on those fibres with probability at least κ².
-/

module
public import P.Consequences.E.EntropySumProductStateDefinitions

@[expose] public section

noncomputable section
namespace ArithmeticResults.SumProduct2.CouplingAgreement
open Finset
open scoped Classical

variable {Ω α γ : Type}

private lemma prob_nonneg2 {μ : FiniteDistribution Ω} (hμ : μ.IsProbability) (E : Ω → Prop) : 0 ≤ μ.hProb2 E :=
  sum_nonneg fun ω _ => hμ.1 ω

private lemma prob_mono4 {μ : FiniteDistribution Ω} (hμ : μ.IsProbability) {E F : Ω → Prop} (h : ∀ ω, E ω → F ω) :
    μ.hProb2 E ≤ μ.hProb2 F :=
  sum_le_sum_of_subset_of_nonneg (monotone_filter_right _ fun ω _ hω => h ω hω) fun ω _ _ => hμ.1 ω

private lemma prob_eq_sum_ite (μ : FiniteDistribution Ω) (E : Ω → Prop) :
    μ.hProb2 E = ∑ ω ∈ μ.supp, if E ω then μ.w ω else 0 := by
  simp [FiniteDistribution.hProb2, sum_filter]

private lemma prob_eq_sum_over_fibres (μ : FiniteDistribution Ω) (W : Ω → γ) (E : Ω → Prop) :
    μ.hProb2 E = ∑ w ∈ μ.supp.image W, μ.hProb2 (fun ω => W ω = w ∧ E ω) := by
  have hMapEq12 : ∀ ω ∈ μ.supp.filter E, W ω ∈ μ.supp.image W :=
    fun ω hω => mem_image_of_mem W (mem_filter.1 hω).1
  unfold FiniteDistribution.hProb2
  rw [← sum_fiberwise_of_maps_to hMapEq12]
  refine sum_congr rfl fun w _ => ?_
  rw [filter_filter]
  exact sum_congr (by ext ω; simp [and_comm]) fun _ _ => rfl

theorem sq_prediction_le_coupled_agreement (μ : FiniteDistribution Ω) (W : Ω → γ) (T : Ω → α) (τ : γ → α) (G : γ → Prop) {κ : ℝ}
    (hμ : μ.IsProbability) (hκ : 0 ≤ κ) (h : κ ≤ μ.hProb2 fun ω => T ω = τ (W ω) ∧ G (W ω)) :
    κ ^ 2 ≤ (μ.copyFiltration W).hProb2 fun x => T x.1 = T x.2 ∧ G (W x.1) := by
  set good : Ω → Prop := fun ω => T ω = τ (W ω) ∧ G (W ω) with hGood
  set p : γ → ℝ := fun w => μ.hProb2 fun ω => W ω = w with hp
  set a : γ → ℝ := fun w => μ.hProb2 fun ω => W ω = w ∧ good ω with ha
  set commutant_bound_of_pow_sub := μ.supp.image W with hCompat
  have hsum : μ.hProb2 good = ∑ w ∈ commutant_bound_of_pow_sub, a w := prob_eq_sum_over_fibres μ W good
  have hBase4 : ∑ w ∈ commutant_bound_of_pow_sub, p w = 1 := by
    have := prob_eq_sum_over_fibres μ W (fun _ => True)
    simp only [and_true] at this
    rw [← this]
    simpa [FiniteDistribution.hProb2] using hμ.2
  have ha0 : ∀ w, 0 ≤ a w := fun w => prob_nonneg2 hμ _
  have hap : ∀ w, a w ≤ p w := fun w => prob_mono4 hμ fun ω hω => hω.1
  have hSqSum : ∑ w ∈ commutant_bound_of_pow_sub, a w ^ 2 / p w ≤ (μ.copyFiltration W).hProb2 fun x => T x.1 = T x.2 ∧ G (W x.1) := by
    have hsub : ∑ x ∈ (μ.supp ×ˢ μ.supp).filter (fun x => good x.1 ∧ good x.2 ∧ W x.1 = W x.2),
          μ.w x.1 * μ.w x.2 / p (W x.1) ≤ (μ.copyFiltration W).hProb2 fun x => T x.1 = T x.2 ∧ G (W x.1) := by
      unfold FiniteDistribution.hProb2 FiniteDistribution.copyFiltration
      simp only
      rw [filter_filter]
      refine sum_le_sum_of_subset_of_nonneg ?_ ?_
      · intro x hx
        simp only [mem_filter, hGood] at hx ⊢
        obtain ⟨hx0, ⟨h1, g1⟩, ⟨h2, _⟩, hW⟩ := hx
        exact ⟨hx0, hW, by rw [h1, h2, hW], g1⟩
      · intro x _ _
        exact div_nonneg (mul_nonneg (hμ.1 _) (hμ.1 _)) (prob_nonneg2 hμ _)
    refine le_trans (le_of_eq ?_) hsub
    rw [sum_filter, sum_product]
    have hBounds2 : ∀ ω₁ ∈ μ.supp, (∑ ω₂ ∈ μ.supp, if good (ω₁, ω₂).1 ∧ good (ω₁, ω₂).2 ∧ W (ω₁, ω₂).1 = W (ω₁, ω₂).2
        then μ.w (ω₁, ω₂).1 * μ.w (ω₁, ω₂).2 / p (W (ω₁, ω₂).1) else 0)
        = if good ω₁ then μ.w ω₁ / p (W ω₁) * a (W ω₁) else 0 := by
      intro ω₁ _
      by_cases hg : good ω₁
      · simp only [hg, true_and, ite_true]
        rw [ha]
        dsimp only
        rw [prob_eq_sum_ite, mul_sum]
        refine sum_congr rfl fun ω₂ _ => ?_
        by_cases h2 : good ω₂ ∧ W ω₁ = W ω₂
        · rw [ite_eq_left_of_eq_true _ _ (eq_true h2), ite_eq_left_of_eq_true _ _ (eq_true ⟨h2.2.symm, h2.1⟩)]
          ring
        · rw [ite_eq_right_of_eq_false _ _ (eq_false h2),
            ite_eq_right_of_eq_false _ _ (eq_false fun h' => h2 ⟨h'.2, h'.1.symm⟩), mul_zero]
      · simp [hg]
    rw [sum_congr rfl hBounds2]
    have hMapEq12 : ∀ ω ∈ μ.supp, W ω ∈ commutant_bound_of_pow_sub := fun ω hω => mem_image_of_mem W hω
    rw [← sum_fiberwise_of_maps_to hMapEq12]
    refine sum_congr rfl fun w _ => ?_
    have hFiberSum : ∀ ω ∈ μ.supp.filter (fun ω => W ω = w),
        (if good ω then μ.w ω / p (W ω) * a (W ω) else 0) = (if good ω then μ.w ω else 0) * (a w / p w) := by
      intro ω hω
      have hw := (mem_filter.1 hω).2
      split_ifs
      · rw [hw]
        ring
      · ring
    rw [sum_congr rfl hFiberSum, ← sum_mul]
    have hfa2 : ∑ ω ∈ μ.supp.filter (fun ω => W ω = w), (if good ω then μ.w ω else 0) = a w := by
      rw [sum_filter, ha]
      dsimp only
      rw [prob_eq_sum_ite]
      refine sum_congr rfl fun ω _ => ?_
      by_cases h1 : W ω = w <;> by_cases h2 : good ω <;> simp [h1, h2]
    rw [hfa2]
    ring
  set S := commutant_bound_of_pow_sub.filter fun w => 0 < p w with hS
  have hZeroTerm : ∀ w ∈ commutant_bound_of_pow_sub, w ∉ S → a w = 0 := by
    intro w hw hwAux4
    have hAux3 : p w ≤ 0 := by
      by_contra hc
      exact hwAux4 (mem_filter.2 ⟨hw, lt_of_not_ge hc⟩)
    exact le_antisymm ((hap w).trans hAux3) (ha0 w)
  have hSumEq18 : ∑ w ∈ commutant_bound_of_pow_sub, a w = ∑ w ∈ S, a w := by
    rw [hS, sum_filter]
    refine sum_congr rfl fun w hw => ?_
    split_ifs with hAux3
    · rfl
    · exact hZeroTerm w hw (fun hwAux4 => hAux3 (mem_filter.1 hwAux4).2)
  have hSLe8 : ∑ w ∈ S, a w ^ 2 / p w ≤ ∑ w ∈ commutant_bound_of_pow_sub, a w ^ 2 / p w :=
    sum_le_sum_of_subset_of_nonneg (filter_subset _ _) fun w _ _ => div_nonneg (sq_nonneg _) (prob_nonneg2 hμ _)
  have hpS : ∑ w ∈ S, p w ≤ 1 := hBase4 ▸
    sum_le_sum_of_subset_of_nonneg (filter_subset _ _) fun w _ _ => prob_nonneg2 hμ _
  have hKappa5 : κ ≤ ∑ w ∈ S, a w := h.trans (hsum.trans hSumEq18).le
  have hcs : (∑ w ∈ S, a w) ^ 2 ≤ ∑ w ∈ S, a w ^ 2 / p w := by
    rcases S.eq_empty_or_nonempty with hSizeBound30 | hSNe
    · simp [hSizeBound30]
    have hpos : 0 < ∑ w ∈ S, p w := sum_pos (fun w hw => (mem_filter.1 hw).2) hSNe
    have := sq_sum_div_le_sum_sq_div S a (g := p) fun w hw => (mem_filter.1 hw).2
    calc (∑ w ∈ S, a w) ^ 2 ≤ (∑ w ∈ S, a w) ^ 2 / ∑ w ∈ S, p w :=
          le_div_self (sq_nonneg _) hpos hpS
      _ ≤ _ := this
  calc κ ^ 2 ≤ (∑ w ∈ S, a w) ^ 2 := pow_le_pow_left₀ hκ hKappa5 2
    _ ≤ _ := hcs.trans (hSLe8.trans hSqSum)

end ArithmeticResults.SumProduct2.CouplingAgreement
