/- Reading edition
Proves Markov-type counting bounds showing that two nonnegative functions on a finite type
are simultaneously at most three times their averages somewhere, plus a logarithmic bound
on distinct prime factors.
-/

module

public import Mathlib

@[expose] public section

open Finset
open scoped BigOperators
namespace AuxiliaryTheory.PrimeCoordinates.InfiniteDepthScaling

theorem markov_card_gt_le {ι : Type*} (s : Finset ι) (u : ι → ℝ) (hu : ∀ i ∈ s, 0 ≤ u i) {a M : ℝ}
    (ha : 0 ≤ a) (hM : 0 ≤ M) (h : ∑ i ∈ s, u i ≤ a * M) :
    ((s.filter fun i => a < u i).card : ℝ) ≤ M := by
  rcases (s.filter fun i => a < u i).eq_empty_or_nonempty with he | hNonzero
  · simpa [he] using hM
  have hlt := sum_lt_sum_of_nonempty hNonzero fun i hi => (mem_filter.1 hi).2
  have hsub : ∑ i ∈ s.filter (fun i => a < u i), u i ≤ ∑ i ∈ s, u i :=
    sum_le_sum_of_subset_of_nonneg (filter_subset _ _) fun i hi _ => hu i hi
  rw [sum_const, nsmul_eq_mul, mul_comm] at hlt
  exact (lt_of_mul_lt_mul_left (hlt.trans_le (hsub.trans h)) ha).le

theorem card_gt_three_mul_avg_le {Θ : Type*} [Fintype Θ] [Nonempty Θ] (u : Θ → ℝ) (hu : ∀ θ, 0 ≤ u θ)
    {A : ℝ} (hA : (𝔼 θ, u θ) ≤ A) :
    ((univ.filter fun θ => 3 * A < u θ).card : ℝ) ≤ Fintype.card Θ / 3 := by
  have hn : (0 : ℝ) < Fintype.card Θ := by exact_mod_cast Fintype.card_pos
  have h0 : 0 ≤ A := (expect_nonneg fun θ _ => hu θ).trans hA
  rw [Fintype.expect_eq_sum_div_card, div_le_iff₀ hn] at hA
  refine markov_card_gt_le univ u (fun θ _ => hu θ) (by positivity) (by positivity) ?_
  linarith

theorem exists_both_le_three_mul_avg {Θ : Type*} [Fintype Θ] [Nonempty Θ] (u v : Θ → ℝ)
    (hu : ∀ θ, 0 ≤ u θ) (hWitness : ∀ θ, 0 ≤ v θ) {A B : ℝ} (hA : (𝔼 θ, u θ) ≤ A) (hB : (𝔼 θ, v θ) ≤ B) :
    ∃ θ, u θ ≤ 3 * A ∧ v θ ≤ 3 * B := by
  classical
  by_contra hNonzero
  push Not at hNonzero
  have hsub : (univ : Finset Θ) ⊆
      (univ.filter fun θ => 3 * A < u θ) ∪ univ.filter fun θ => 3 * B < v θ := by
    intro θ _
    by_cases h : u θ ≤ 3 * A
    · simp [hNonzero θ h]
    · simp [not_le.1 h]
  have hc : ((univ : Finset Θ).card : ℝ) ≤
      (univ.filter fun θ => 3 * A < u θ).card + (univ.filter fun θ => 3 * B < v θ).card := by
    exact_mod_cast (card_le_card hsub).trans (card_union_le _ _)
  have hn : (0 : ℝ) < Fintype.card Θ := by exact_mod_cast Fintype.card_pos
  rw [card_univ] at hc
  linarith [card_gt_three_mul_avg_le u hu hA, card_gt_three_mul_avg_le v hWitness hB]

theorem card_primeFactors_le {m : ℕ} (hm : m ≠ 0) :
    (m.primeFactors.card : ℝ) ≤ 2 * Real.log m := by
  have hTwoPowCardFactorsLeM : 2 ^ m.primeFactors.card ≤ m :=
    (pow_card_le_prod _ _ _ fun p hp => (Nat.prime_of_mem_primeFactors hp).two_le).trans
      (Nat.le_of_dvd (Nat.pos_of_ne_zero hm) (Nat.prod_primeFactors_dvd m))
  have hTwoPowCardFactorsLeMReal : (2 : ℝ) ^ m.primeFactors.card ≤ m := by exact_mod_cast hTwoPowCardFactorsLeM
  have hCardFactorsMulLogTwoLe := Real.log_le_log (by positivity) hTwoPowCardFactorsLeMReal
  rw [Real.log_pow] at hCardFactorsMulLogTwoLe
  have hk : (0 : ℝ) ≤ m.primeFactors.card := by positivity
  nlinarith [Real.log_two_gt_d9]

end AuxiliaryTheory.PrimeCoordinates.InfiniteDepthScaling
