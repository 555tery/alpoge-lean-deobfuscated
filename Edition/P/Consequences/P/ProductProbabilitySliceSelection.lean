/- Reading edition
Expands product event probability as a weighted sum of slice probabilities and selects a
second coordinate attaining any given lower bound.
-/

module
public import P.Consequences.E.EntropySumProductStateDefinitions

@[expose] public section

noncomputable section
namespace ArithmeticResults.SumProduct2.ProductProbabilitySlices
open Finset
open scoped Classical

variable {Ω₁ Ω₂ : Type}

theorem prod_prob_eq_sum_second_slices (μ₁ : FiniteDistribution Ω₁) (μ₂ : FiniteDistribution Ω₂) (E : Ω₁ × Ω₂ → Prop) :
    (μ₁.abelianProd μ₂).hProb2 E = ∑ ω₂ ∈ μ₂.supp, μ₂.w ω₂ * μ₁.hProb2 fun ω₁ => E (ω₁, ω₂) := by
  unfold FiniteDistribution.hProb2 FiniteDistribution.abelianProd
  simp only
  rw [sum_filter, sum_product_right]
  refine sum_congr rfl fun ω₂ _ => ?_
  rw [sum_filter, mul_sum]
  refine sum_congr rfl fun ω₁ _ => ?_
  split_ifs <;> ring

theorem exists_second_slice_prob_ge (μ₁ : FiniteDistribution Ω₁) (μ₂ : FiniteDistribution Ω₂) (h₂ :
    μ₂.IsProbability) (E : Ω₁ × Ω₂ → Prop) {κ : ℝ}
    (h : κ ≤ (μ₁.abelianProd μ₂).hProb2 E) : ∃ ω₂ ∈ μ₂.supp, κ ≤ μ₁.hProb2 fun ω₁ => E (ω₁, ω₂) := by
  by_contra hNonzero
  push Not at hNonzero
  rw [prod_prob_eq_sum_second_slices] at h
  have hsum : ∑ ω₂ ∈ μ₂.supp, μ₂.w ω₂ * ((μ₁.hProb2 fun ω₁ => E (ω₁, ω₂)) - κ) = 0 := by
    refine le_antisymm ?_ ?_
    · exact sum_nonpos fun ω₂ hω₂ => mul_nonpos_of_nonneg_of_nonpos (h₂.1 ω₂) (by linarith [hNonzero ω₂ hω₂])
    · have : ∑ ω₂ ∈ μ₂.supp, μ₂.w ω₂ * ((μ₁.hProb2 fun ω₁ => E (ω₁, ω₂)) - κ) =
          (∑ ω₂ ∈ μ₂.supp, μ₂.w ω₂ * μ₁.hProb2 fun ω₁ => E (ω₁, ω₂)) - κ * ∑ ω₂ ∈ μ₂.supp, μ₂.w ω₂ := by
        rw [mul_sum, ← sum_sub_distrib]
        exact sum_congr rfl fun _ _ => by ring
      rw [this, h₂.2]
      linarith
  have hZeroTerm := (sum_eq_zero_iff_of_nonpos fun ω₂ hω₂ =>
    mul_nonpos_of_nonneg_of_nonpos (h₂.1 ω₂) (by linarith [hNonzero ω₂ hω₂])).1 hsum
  have hw : ∀ ω₂ ∈ μ₂.supp, μ₂.w ω₂ = 0 := fun ω₂ hω₂ => by
    rcases mul_eq_zero.1 (hZeroTerm ω₂ hω₂) with h0 | h0
    · exact h0
    · linarith [hNonzero ω₂ hω₂]
  have := h₂.2
  rw [sum_eq_zero hw] at this
  norm_num at this

end ArithmeticResults.SumProduct2.ProductProbabilitySlices
