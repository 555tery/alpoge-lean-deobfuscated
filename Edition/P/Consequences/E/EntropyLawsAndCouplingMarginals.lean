/- Reading edition
Proves that entropy and conditional entropy depend only on the relevant distributions and
computes marginals of uniform products and conditionally coupled copies.
-/

module
public import P.Consequences.E.EntropySumProductStateDefinitions

@[expose] public section

noncomputable section
namespace ArithmeticResults.SumProduct2.DistributionIdentities
open Finset Real
open scoped Classical

variable {Ω Ω' Ω₁ Ω₂ CommonField α β : Type}

theorem entropy_eq_sum_of_image_subset (μ : FiniteDistribution Ω) (X : Ω → α) {s : Finset α} (hs : μ.supp.image X ⊆ s) :
    μ.partitionEntropy X = ∑ x ∈ s, negMulLog (μ.hProb2 fun ω => X ω = x) := by
  unfold FiniteDistribution.partitionEntropy
  refine sum_subset hs fun x _ hx => ?_
  have hempty : μ.supp.filter (fun ω => X ω = x) = ∅ := by
    refine filter_eq_empty_iff.2 fun ω hω hX => hx ?_
    exact mem_image.2 ⟨ω, hω, hX⟩
  simp [FiniteDistribution.hProb2, hempty]

theorem entropy_eq_of_same_law (μ : FiniteDistribution Ω) (ν : FiniteDistribution Ω') (X : Ω → α) (Y : Ω' → α)
    (h : ∀ E : α → Prop, (μ.hProb2 fun ω => E (X ω)) = ν.hProb2 fun ω => E (Y ω)) : μ.partitionEntropy X = ν.partitionEntropy Y := by
  rw [entropy_eq_sum_of_image_subset μ X (subset_union_left (s₂ := ν.supp.image Y)),
    entropy_eq_sum_of_image_subset ν Y (subset_union_right (s₁ := μ.supp.image X))]
  exact sum_congr rfl fun x _ => by rw [h (· = x)]

theorem cond_entropy_eq_of_same_joint_law (μ : FiniteDistribution Ω) (ν : FiniteDistribution Ω') (X : Ω → α) (Y : Ω → β) (X' : Ω' → α) (Y' : Ω' → β)
    (h : ∀ E : α × β → Prop, (μ.hProb2 fun ω => E (X ω, Y ω)) = ν.hProb2 fun ω => E (X' ω, Y' ω)) :
    μ.condEntropy X Y = ν.condEntropy X' Y' := by
  unfold FiniteDistribution.condEntropy
  rw [entropy_eq_of_same_law μ ν _ _ fun E => h E, entropy_eq_of_same_law μ ν Y Y' fun E => h fun p => E p.2]

theorem uniform_prob_eq_card_filter_div_card (s : Finset Ω) (E : Ω → Prop) :
    (FiniteDistribution.uniform2 s).hProb2 E = #(s.filter E) / #s := by
  simp [FiniteDistribution.hProb2, FiniteDistribution.uniform2, div_eq_mul_inv]

theorem uniform_prod_prob_eq_card_ratio (A : Finset Ω₁) (B : Finset Ω₂) (E : Ω₁ × Ω₂ → Prop) :
    ((FiniteDistribution.uniform2 A).abelianProd (FiniteDistribution.uniform2 B)).hProb2 E = #((A ×ˢ B).filter E) / (#A * #B) := by
  simp [FiniteDistribution.hProb2, FiniteDistribution.abelianProd, FiniteDistribution.uniform2, div_eq_mul_inv, mul_comm]

theorem uniform_triple_fst_snd_prob (A : Finset Ω₁) (B : Finset Ω₂) (C : Finset CommonField) (hC : C.Nonempty)
    (E : Ω₁ × Ω₂ → Prop) :
    (FiniteDistribution.uniform2 (A ×ˢ B ×ˢ C)).hProb2 (fun ω => E (ω.1, ω.2.1)) = ((FiniteDistribution.uniform2 A).abelianProd (FiniteDistribution.uniform2 B)).hProb2 E := by
  rw [uniform_prob_eq_card_filter_div_card, uniform_prod_prob_eq_card_ratio]
  have hcard : #((A ×ˢ B ×ˢ C).filter fun ω => E (ω.1, ω.2.1)) = #((A ×ˢ B).filter E) * #C := by
    simp only [card_filter, sum_product, sum_mul]
    refine sum_congr rfl fun a _ => sum_congr rfl fun b _ => ?_
    split_ifs <;> simp
  have hCNonneg : (#C : ℝ) ≠ 0 := by exact_mod_cast hC.card_pos.ne'
  rw [hcard, card_product, card_product]
  push_cast
  rw [← mul_assoc, mul_div_mul_right _ _ hCNonneg]

theorem coupling_fst_prob {γ : Type} (μ : FiniteDistribution Ω) (W : Ω → γ) (hμ : μ.IsProbability) (E : Ω → Prop) :
    ((μ.copyFiltration W).hProb2 fun x => E x.1) = μ.hProb2 E := by
  unfold FiniteDistribution.hProb2 FiniteDistribution.copyFiltration
  simp only
  rw [filter_filter, sum_filter, sum_product, sum_filter]
  refine sum_congr rfl fun ω₁ h₁ => ?_
  by_cases hE : E ω₁
  · simp only [hE, and_true, ite_true]
    set p := μ.hProb2 fun ω => W ω = W ω₁ with hpDef
    have hp : p = ∑ y ∈ μ.supp, if W ω₁ = W y then μ.w y else 0 := by
      rw [hpDef, FiniteDistribution.hProb2, sum_filter]
      exact sum_congr rfl fun y _ => by simp only [eq_comm]
    have hle : μ.w ω₁ ≤ p :=
      single_le_sum (f := μ.w) (fun ω _ => hμ.1 ω) (mem_filter.2 ⟨h₁, rfl⟩)
    calc (∑ y ∈ μ.supp, if W ω₁ = W y then μ.w ω₁ * μ.w y / μ.hProb2 (fun ω => W ω = W ω₁) else 0)
        = μ.w ω₁ / p * ∑ y ∈ μ.supp, if W ω₁ = W y then μ.w y else 0 := by
          rw [mul_sum]
          refine sum_congr rfl fun y _ => ?_
          split_ifs
          · rw [hpDef]
            ring
          · ring
      _ = μ.w ω₁ := by
          rw [← hp]
          by_cases hp0 : p = 0
          · rw [hp0, mul_zero]
            linarith [hμ.1 ω₁]
          · rw [div_mul_cancel₀ _ hp0]
  · simp [hE]

theorem coupling_snd_prob {γ : Type} (μ : FiniteDistribution Ω) (W : Ω → γ) (hμ : μ.IsProbability) (E : Ω → Prop) :
    ((μ.copyFiltration W).hProb2 fun x => E x.2) = μ.hProb2 E := by
  rw [← coupling_fst_prob μ W hμ E]
  unfold FiniteDistribution.hProb2 FiniteDistribution.copyFiltration
  simp only
  rw [filter_filter, filter_filter]
  refine sum_nbij' Prod.swap Prod.swap ?_ ?_ (fun _ _ => rfl) (fun _ _ => rfl) ?_
  · intro x hx
    simp only [mem_filter, mem_product] at hx ⊢
    exact ⟨⟨hx.1.2, hx.1.1⟩, hx.2.1.symm, hx.2.2⟩
  · intro x hx
    simp only [mem_filter, mem_product] at hx ⊢
    exact ⟨⟨hx.1.2, hx.1.1⟩, hx.2.1.symm, hx.2.2⟩
  · intro x hx
    simp only [mem_filter] at hx
    simp only [Prod.fst_swap, Prod.snd_swap, hx.2.1]
    ring

end ArithmeticResults.SumProduct2.DistributionIdentities
