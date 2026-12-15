/- Reading edition
Proves the numeric rules for weights, including scale constant bounds, base weight in [0,
1/4], products of rounded weights with base weight at most 1/4, and weighted degree of a
variable.
-/

import P.NumberFields.E.ExtendedRelationArithmeticRequirements

noncomputable section
namespace ArithmeticCore.NumberFields.PositivelyHomogeneous
open MvPolynomial
open ArithmeticCore.E.PositivelyHomogeneous (hQBound8 stageCount smallSlack ackermannBound2 weightDenominator
    baseWeight3 variableWeights weightedDegree2)

namespace WeightedDegreeRuleProofs

theorem scaleConst_cast (n k : ℕ) : (stageCount n k : ℝ) = 4 * ((n : ℝ) + 1) * (k : ℝ) ^ 2 := by
  simp [stageCount]

theorem hLamSqBound {ι : Type} (n k : ℕ) (τ : ι → ℝ) (l : ι) (h : τ l ≤ 1 / 4) :
    ackermannBound2 n k τ l ≤ (n + 1) * k ^ 2 := by
  unfold ackermannBound2
  rw [Nat.ceil_le, scaleConst_cast]
  push_cast
  have : (0 : ℝ) ≤ 4 * ((n : ℝ) + 1) * (k : ℝ) ^ 2 := by positivity
  nlinarith

theorem small_slack_pos_and_le (k : ℕ) (hk : 1 ≤ k) : 0 < smallSlack k ∧ smallSlack k ≤ 1 / 40 := by
  have hK : (1 : ℝ) ≤ k := by exact_mod_cast hk
  have hKPowSix : (1 : ℝ) ≤ (k : ℝ) ^ 6 := one_le_pow₀ hK
  unfold smallSlack
  exact ⟨div_pos one_pos (by linarith), one_div_le_one_div_of_le (by norm_num) (by linarith)⟩

theorem inv_scale_const_pos_and_le (n k : ℕ) (hk : 1 ≤ k) : 0 < 1 / (stageCount n k : ℝ) ∧ 1 / (stageCount n k : ℝ) ≤ 1 / 4 := by
  have hK : (1 : ℝ) ≤ k := by exact_mod_cast hk
  have h2 : (1 : ℝ) ≤ (k : ℝ) ^ 2 := one_le_pow₀ hK
  have hn : (0 : ℝ) ≤ n := Nat.cast_nonneg n
  have hFourLe : (4 : ℝ) ≤ 4 * ((n : ℝ) + 1) * (k : ℝ) ^ 2 := by nlinarith
  rw [scaleConst_cast]
  exact ⟨div_pos one_pos (by linarith), one_div_le_one_div_of_le (by norm_num) hFourLe⟩

theorem four_le_weight_denominator (k : ℕ) (hk : 1 ≤ k) : (4 : ℝ) ≤ weightDenominator k := by
  have hK : (1 : ℝ) ≤ k := by exact_mod_cast hk
  simp only [weightDenominator, Nat.cast_mul, Nat.cast_ofNat]
  linarith

theorem div_weight_denominator_mem_quarter (k : ℕ) (hk : 1 ≤ k) {a : ℝ} (h0 : 0 ≤ a) (h1 : a ≤ 1) :
    0 ≤ a / weightDenominator k ∧ a / weightDenominator k ≤ 1 / 4 := by
  have h4 := four_le_weight_denominator k hk
  refine ⟨div_nonneg h0 (by linarith), ?_⟩
  rw [div_le_iff₀ (by linarith)]
  nlinarith

theorem base_weight_nonneg_le_quarter (n k : ℕ) (hk : 1 ≤ k) : 0 ≤ baseWeight3 n k ∧ baseWeight3 n k ≤ 1 / 4 := by
  have := small_slack_pos_and_le k hk
  have := inv_scale_const_pos_and_le n k hk
  exact div_weight_denominator_mem_quarter k hk (by linarith) (by linarith)

theorem mul_sq_mul_base_weight_le_quarter (n k : ℕ) (hk : 1 ≤ k) (hnk : n ≤ k) :
    ((n : ℝ) + 1) * (k : ℝ) ^ 2 * baseWeight3 n k ≤ 1 / 4 := by
  have hK : (1 : ℝ) ≤ k := by exact_mod_cast hk
  have hN : (n : ℝ) ≤ k := by exact_mod_cast hnk
  have hn : (0 : ℝ) ≤ n := Nat.cast_nonneg n
  have hKLeKFourth : (k : ℝ) ≤ (k : ℝ) ^ 4 := le_self_pow₀ hK (by norm_num)
  have e : ((n : ℝ) + 1) * (k : ℝ) ^ 2 * baseWeight3 n k =
      (1 / 4 + ((n : ℝ) + 1) / (40 * (k : ℝ) ^ 4)) / (4 * k) := by
    unfold baseWeight3 smallSlack weightDenominator
    rw [scaleConst_cast]
    push_cast
    field_simp
  have h : ((n : ℝ) + 1) / (40 * (k : ℝ) ^ 4) ≤ 1 / 20 := by
    rw [div_le_iff₀ (by linarith)]
    linarith
  rw [e]
  have := div_weight_denominator_mem_quarter k hk (a := 1 / 4 + ((n : ℝ) + 1) / (40 * (k : ℝ) ^ 4)) (by positivity) (by linarith)
  simpa [weightDenominator] using this.2

theorem rounded_weight_mul_base_weight_le_quarter {ι : Type} (n k : ℕ) (hk : 1 ≤ k) (hnk : n ≤ k) (τ : ι → ℝ) (l : ι)
    (h : τ l ≤ 1 / 4) : 0 ≤ (ackermannBound2 n k τ l : ℝ) * baseWeight3 n k ∧ (ackermannBound2 n k τ l :
        ℝ) * baseWeight3 n k ≤ 1 / 4 := by
  have ht := base_weight_nonneg_le_quarter n k hk
  have hκ : (ackermannBound2 n k τ l : ℝ) ≤ ((n : ℝ) + 1) * (k : ℝ) ^ 2 := by exact_mod_cast hLamSqBound n k τ l h
  refine ⟨mul_nonneg (Nat.cast_nonneg _) ht.1, ?_⟩
  calc (ackermannBound2 n k τ l : ℝ) * baseWeight3 n k ≤ ((n : ℝ) + 1) * (k : ℝ) ^ 2 * baseWeight3 n k :=
        mul_le_mul_of_nonneg_right hκ ht.1
    _ ≤ 1 / 4 := mul_sq_mul_base_weight_le_quarter n k hk hnk

theorem weighted_degree_X3 {ι : Type} (w : ι → ℕ) (i : ι) : weightedDegree2 w (X i : MvPolynomial ι ℤ) = w i := by
  simp [weightedDegree2, support_X, Finsupp.weight_apply, Finsupp.sum_single_index]

end WeightedDegreeRuleProofs

open WeightedDegreeRuleProofs in
theorem weighted_degree_rules_holds : ScaleAndWeightBounds := by
  intro ι n s k τ u hn hnk hτ
  have hk : 1 ≤ k := by omega
  have ht := base_weight_nonneg_le_quarter n k hk
  have he := small_slack_pos_and_le k hk
  have hr := inv_scale_const_pos_and_le n k hk
  refine ⟨fun l => ⟨Nat.le_ceil _, hLamSqBound n k τ l (hτ l).2⟩, ?_, fun j => ?_⟩
  · intro l
    rcases l with l | (_ | ⟨⟨j, f⟩, a⟩)
    · exact rounded_weight_mul_base_weight_le_quarter n k hk hnk τ l (hτ l).2
    · exact ht
    · fin_cases a <;> simp only [extendedVariableWeights, variableWeights, selectedVariableFamily, weighted_degree_X3] <;> simp
      · exact inv_le_one_of_one_le₀ (by linarith [four_le_weight_denominator k hk])
      · simpa [one_div] using rounded_weight_mul_base_weight_le_quarter n k hk hnk τ (u j) (hτ (u j)).2
      · simpa [one_div] using div_weight_denominator_mem_quarter k hk (a := 1 / 4 + smallSlack k) (by linarith) (by linarith)
      · simpa [one_div] using div_weight_denominator_mem_quarter k hk (a := 1 / (stageCount n k : ℝ) + 2 *
          smallSlack k) (by linarith) (by linarith)
  · simp [extendedVariableWeights, variableWeights, hQBound8, selectedVariableFamily, weighted_degree_X3]

end ArithmeticCore.NumberFields.PositivelyHomogeneous
