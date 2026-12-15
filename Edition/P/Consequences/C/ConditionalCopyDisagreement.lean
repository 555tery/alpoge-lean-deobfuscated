/- Reading edition
Computes the disagreement probability of two conditional copies of an event and bounds its
conditional entropy using that probability.
-/

module
public import P.Consequences.B.BinaryEntropyAndProbabilityBounds

@[expose] public section

noncomputable section
namespace ArithmeticResults.SumProduct2.ConditionalCopyDisagreement
open Finset Real IntegerTailDefinitions BinaryEntropyBounds
open scoped Classical

variable {Ω γ : Type}

theorem conditional_copy_prob_eq_sum_over_fibres (μ : FiniteDistribution Ω) (W : Ω → γ) (E : Ω × Ω → Prop) :
    (μ.copyFiltration W).hProb2 E = ∑ y ∈ μ.supp.image W,
      (∑ p ∈ (μ.supp ×ˢ μ.supp).filter (fun p => (W p.1 = y ∧ W p.2 = y) ∧ E p), μ.w p.1 * μ.w p.2) /
        μ.hProb2 (fun ω => W ω = y) := by
  show ∑ p ∈ ((μ.supp ×ˢ μ.supp).filter fun p => W p.1 = W p.2).filter E,
    μ.w p.1 * μ.w p.2 / (μ.hProb2 fun ω => W ω = W p.1) = _
  rw [Finset.filter_filter, ← Finset.sum_fiberwise_of_maps_to (g := fun p => W p.1) (t := μ.supp.image W)
    (fun p hp => Finset.mem_image_of_mem W (Finset.mem_product.mp (Finset.mem_filter.mp hp).1).1)]
  refine Finset.sum_congr rfl fun y _ => ?_
  rw [Finset.sum_div, Finset.filter_filter]
  refine Finset.sum_congr ?_ fun p hp => ?_
  · ext p
    simp only [Finset.mem_filter]
    constructor
    · rintro ⟨hp, ⟨h12, hE⟩, h1⟩
      exact ⟨hp, ⟨h1, h12.symm.trans h1⟩, hE⟩
    · rintro ⟨hp, ⟨h1, h2⟩, hE⟩
      exact ⟨hp, ⟨h1.trans h2.symm, hE⟩, h1⟩
  · rw [(Finset.mem_filter.mp hp).2.1.1]

theorem copy_disagreement_prob_eq_sum (μ : FiniteDistribution Ω) (B : Ω → Prop) (W : Ω → γ) :
    (μ.copyFiltration W).hProb2 (fun p => ¬ (B p.1 ↔ B p.2)) = ∑ y ∈ μ.supp.image W,
      2 * (μ.hProb2 fun ω => B ω ∧ W ω = y) * ((μ.hProb2 fun ω => W ω = y) - μ.hProb2 fun ω => B ω ∧ W ω = y) /
        μ.hProb2 (fun ω => W ω = y) := by
  rw [conditional_copy_prob_eq_sum_over_fibres]
  refine Finset.sum_congr rfl fun y _ => ?_
  congr 1
  set A := μ.supp.filter fun ω => B ω ∧ W ω = y
  set A' := μ.supp.filter fun ω => ¬ B ω ∧ W ω = y
  have hdis : Disjoint (A ×ˢ A') (A' ×ˢ A) := by
    rw [Finset.disjoint_left]
    intro p h1 h2
    simp only [A, A', Finset.mem_filter, Finset.mem_product] at h1 h2
    exact h2.1.2.1 h1.1.2.1
  have hsplit := prob_and_add_prob_not_and μ B (fun ω => W ω = y)
  have ha : (∑ ω ∈ A, μ.w ω) = μ.hProb2 fun ω => B ω ∧ W ω = y := by simp [A, FiniteDistribution.hProb2]
  have ha' : (∑ ω ∈ A', μ.w ω) = μ.hProb2 fun ω => ¬ B ω ∧ W ω = y := by simp [A', FiniteDistribution.hProb2]
  refine (Finset.sum_congr (s₂ := A ×ˢ A' ∪ A' ×ˢ A) ?_ (fun _ _ => rfl)).trans ?_
  · ext p
    simp only [A, A', Finset.mem_filter, Finset.mem_product, Finset.mem_union]
    tauto
  rw [Finset.sum_union hdis, Finset.sum_product, Finset.sum_product, ← Finset.sum_mul_sum,
    ← Finset.sum_mul_sum, ha, ha']
  rw [show (μ.hProb2 fun ω => W ω = y) - (μ.hProb2 fun ω => B ω ∧ W ω = y) = μ.hProb2 fun ω => ¬ B ω ∧ W ω = y by
    linarith]
  ring

theorem cond_entropy_le_disagreement_bound (μ : FiniteDistribution Ω) (hμ : μ.IsProbability) (B : Ω → Prop) (W : Ω → γ) :
    μ.condEntropy B W ≤ tailWeight ((μ.copyFiltration W).hProb2 (fun p => ¬ (B p.1 ↔ B p.2))) := by
  rw [condEntropy_eq_sum_mul_binEntropy μ hμ, copy_disagreement_prob_eq_sum μ]
  set m : γ → ℝ := fun y => μ.hProb2 fun ω => W ω = y with hValMul
  set a : γ → ℝ := fun y => μ.hProb2 fun ω => B ω ∧ W ω = y with haDef
  have hm0 : ∀ y, 0 ≤ m y := fun y => Finset.sum_nonneg fun ω _ => hμ.1 ω
  have ha0 : ∀ y, 0 ≤ a y := fun y => Finset.sum_nonneg fun ω _ => hμ.1 ω
  have ham : ∀ y, a y ≤ m y := fun y => by
    have := prob_and_add_prob_not_and μ B (fun ω => W ω = y)
    have : 0 ≤ μ.hProb2 fun ω => ¬ B ω ∧ W ω = y := Finset.sum_nonneg fun ω _ => hμ.1 ω
    simp only [haDef, hValMul]; linarith
  have hqPos2 : ∀ y, 0 ≤ a y / m y := fun y => div_nonneg (ha0 y) (hm0 y)
  have hqLower : ∀ y, a y / m y ≤ 1 := fun y => div_le_one_of_le₀ (ham y) (hm0 y)
  have hsum : ∑ y ∈ μ.supp.image W, m y = 1 := by
    rw [← hμ.2]
    have := sum_prob_event_fibers μ (fun _ => True) W
    simp only [true_and] at this
    rw [this]
    unfold FiniteDistribution.hProb2
    simp
  calc ∑ y ∈ μ.supp.image W, m y * binEntropy (a y / m y)
      ≤ ∑ y ∈ μ.supp.image W, m y * tailWeight (2 * (a y / m y) * (1 - a y / m y)) :=
        Finset.sum_le_sum fun y _ => mul_le_mul_of_nonneg_left
          (binEntropy_le_gauge_disagreement (hqPos2 y) (hqLower y)) (hm0 y)
    _ ≤ tailWeight (∑ y ∈ μ.supp.image W, m y * (2 * (a y / m y) * (1 - a y / m y))) := by
        have := concaveOn_entropyGauge.le_map_sum (t := μ.supp.image W) (w := m)
          (p := fun y => 2 * (a y / m y) * (1 - a y / m y)) (fun y _ => hm0 y) hsum
          (fun y _ => Set.mem_Ici.mpr (mul_nonneg (mul_nonneg zero_le_two (hqPos2 y)) (by linarith [hqLower y])))
        simpa only [smul_eq_mul] using this
    _ = tailWeight (∑ y ∈ μ.supp.image W, 2 * a y * (m y - a y) / m y) := by
        congr 1
        refine Finset.sum_congr rfl fun y _ => ?_
        rcases eq_or_lt_of_le (hm0 y) with h | h
        · rw [← h]; simp
        · field_simp

theorem copy_prob_true_eq_one (μ : FiniteDistribution Ω) (hμ : μ.IsProbability) (W : Ω →
    γ) : (μ.copyFiltration W).hProb2 (fun _ => True) = 1 := by
  rw [conditional_copy_prob_eq_sum_over_fibres, ← hμ.2]
  have hs := sum_prob_event_fibers μ (fun _ => True) W
  simp only [true_and] at hs
  have imported_bound_spec : (μ.hProb2 fun _ => True) = ∑ ω ∈ μ.supp, μ.w ω := by simp [FiniteDistribution.hProb2]
  rw [← imported_bound_spec, ← hs]
  refine Finset.sum_congr rfl fun y _ => ?_
  set S := μ.supp.filter fun ω => W ω = y
  have hm : (μ.hProb2 fun ω => W ω = y) = ∑ ω ∈ S, μ.w ω := by simp [S, FiniteDistribution.hProb2]
  have key : ∀ s : Finset (Ω × Ω), s = S ×ˢ S →
      (∑ p ∈ s, μ.w p.1 * μ.w p.2) / (μ.hProb2 fun ω => W ω = y) = μ.hProb2 fun ω => W ω = y := by
    intro s hs
    rw [hs, Finset.sum_product, ← Finset.sum_mul_sum, ← hm]
    rcases eq_or_lt_of_le (show 0 ≤ μ.hProb2 fun ω => W ω = y from Finset.sum_nonneg fun ω _ => hμ.1 ω) with h | h
    · rw [← h]; simp
    · field_simp
  apply key
  ext p
  simp only [S, Finset.mem_filter, Finset.mem_product, and_true]
  tauto

end ArithmeticResults.SumProduct2.ConditionalCopyDisagreement
