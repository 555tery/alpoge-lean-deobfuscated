/- Reading edition
Bounds the ceiling of scaled weights by (n+1)k⁴, the level exponent by 3k⁵, and base
weight times level exponent by level weight, assembling level exponent and degree budget
estimates.
-/

import P.NumberFields.W.WittHomogenizationTransferStatements

noncomputable section
namespace ArithmeticCore.NumberFields.PositivelyHomogeneous
open ArithmeticCore.E.PositivelyHomogeneous (stageCount ackermannBound2 hSecondCoord baseWeight3 levelWeight3 levelExponent degreeBudget2 smallSlack weightDenominator)

private theorem scale_const_cast (n k : ℕ) : (stageCount n k : ℝ) = 4 * ((n : ℝ) + 1) * (k : ℝ) ^ 2 := by
  unfold stageCount
  push_cast
  ring

private theorem ceil_scaled_le_degree_term {n k : ℕ} {x : ℝ} (hx : x ≤ (k : ℝ) ^ 2 / 4) :
    ⌈(stageCount n k : ℝ) * x⌉₊ ≤ (n + 1) * k ^ 4 := by
  apply Nat.ceil_le.2
  rw [scale_const_cast]
  push_cast
  have hpos : (0 : ℝ) ≤ 4 * ((n : ℝ) + 1) * (k : ℝ) ^ 2 := by positivity
  nlinarith [mul_le_mul_of_nonneg_left hx hpos]

private theorem level_exponent_le_three_mul_pow_five {n k : ℕ} {γ : ℕ → ℝ} {i : ℕ} (hk : 1 ≤ k) (hn : n ≤ k)
    (hγ : γ i ≤ (k : ℝ) ^ 2 / 4) : levelExponent n k γ i ≤ 3 * k ^ 5 := by
  have hc := ceil_scaled_le_degree_term (n := n) hγ
  have a1 : (n + 1) * k ^ 4 ≤ 2 * k ^ 5 := by
    calc (n + 1) * k ^ 4 ≤ (2 * k) * k ^ 4 := Nat.mul_le_mul (by omega) le_rfl
      _ = 2 * k ^ 5 := by ring
  have a2 : n * k ≤ k ^ 5 := by
    calc n * k ≤ k * k := Nat.mul_le_mul hn le_rfl
      _ = k ^ 2 := by ring
      _ ≤ k ^ 5 := Nat.pow_le_pow_right (by omega) (by norm_num)
  unfold levelExponent
  linarith

private theorem base_weight_mul_level_exponent_le {n k : ℕ} {γ : ℕ → ℝ} {i : ℕ} (hk : 1 ≤ k) (hn : n ≤ k) (hGammaNonneg18 : 0 ≤ γ i)
    (hγ : γ i ≤ (k : ℝ) ^ 2 / 4) : baseWeight3 n k * (levelExponent n k γ i : ℝ) ≤ levelWeight3 k γ i := by
  have hK : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
  have hK0 : (k : ℝ) ≠ 0 := by positivity
  have hn1 : (n : ℝ) + 1 ≠ 0 := by positivity
  have hFactorPos : (0 : ℝ) < (stageCount n k : ℝ) := by rw [scale_const_cast]; positivity
  have hr0 : (0 : ℝ) ≤ (stageCount n k : ℝ) * γ i := mul_nonneg hFactorPos.le hGammaNonneg18
  have hD1 : (levelExponent n k γ i : ℝ) ≤ (stageCount n k : ℝ) * γ i + ((n : ℝ) + 1) * (k : ℝ) := by
    unfold levelExponent
    push_cast
    have := Nat.ceil_lt_add_one hr0
    nlinarith
  have hCoeffLeThreeKPowFive : (levelExponent n k γ i : ℝ) ≤ 3 * (k : ℝ) ^ 5 := by
    exact_mod_cast level_exponent_le_three_mul_pow_five hk hn hγ
  have hA : 1 / (stageCount n k : ℝ) * (levelExponent n k γ i : ℝ) ≤ γ i + 1 / (4 * (k : ℝ)) := by
    calc 1 / (stageCount n k : ℝ) * (levelExponent n k γ i : ℝ)
        ≤ 1 / (stageCount n k : ℝ) * ((stageCount n k : ℝ) * γ i + ((n : ℝ) + 1) * (k : ℝ)) :=
          mul_le_mul_of_nonneg_left hD1 (by positivity)
      _ = γ i + 1 / (4 * (k : ℝ)) := by
          rw [scale_const_cast]
          field_simp
  have hB : smallSlack k * (levelExponent n k γ i : ℝ) ≤ 1 / (4 * (k : ℝ)) := by
    have hη : (0 : ℝ) ≤ smallSlack k := by unfold smallSlack; positivity
    calc smallSlack k * (levelExponent n k γ i : ℝ) ≤ smallSlack k * (3 * (k : ℝ) ^ 5) := mul_le_mul_of_nonneg_left hCoeffLeThreeKPowFive hη
      _ = 3 / 40 * (1 / (k : ℝ)) := by
          unfold smallSlack
          field_simp
      _ ≤ 1 / 4 * (1 / (k : ℝ)) := mul_le_mul_of_nonneg_right (by norm_num) (by positivity)
      _ = 1 / (4 * (k : ℝ)) := by ring
  have key : (1 / (stageCount n k : ℝ) + smallSlack k) * (levelExponent n k γ i : ℝ) ≤ γ i + 1 / (2 * (k : ℝ)) := by
    have h2 : 1 / (2 * (k : ℝ)) = 1 / (4 * (k : ℝ)) + 1 / (4 * (k : ℝ)) := by ring
    rw [add_mul, h2]
    linarith
  have hS : (0 : ℝ) < (weightDenominator k : ℝ) := by unfold weightDenominator; push_cast; positivity
  unfold baseWeight3 levelWeight3
  rw [← sub_nonneg]
  have e : (γ i + 1 / (2 * (k : ℝ))) / (weightDenominator k : ℝ) - (1 / (stageCount n k : ℝ) + smallSlack k) / (weightDenominator k : ℝ) * (levelExponent n k γ i : ℝ) =
      (γ i + 1 / (2 * (k : ℝ)) - (1 / (stageCount n k : ℝ) + smallSlack k) * (levelExponent n k γ i : ℝ)) / (weightDenominator k : ℝ) := by ring
  rw [e]
  exact div_nonneg (by linarith) hS.le

theorem lifting_parameter_bounds : LevelExponentAndDegreeBounds := by
  intro ι n s k τ γ g hn hnk hτ hGammaCondition
  have hk : 1 ≤ k := by omega
  have hKPos : 0 < k := by omega
  have e : degreeBudget2 n k = 12 * ((n + 1) * k ^ 5) := by unfold degreeBudget2 stageCount; ring
  refine ⟨fun l => ?_, fun i hi => ?_, ?_⟩
  · obtain ⟨h0, h4⟩ := hτ l
    have hr0 : (0 : ℝ) ≤ (stageCount n k : ℝ) * τ l := mul_nonneg (Nat.cast_nonneg _) h0
    refine ⟨(Nat.ceil_lt_add_one hr0).le, ?_⟩
    unfold ackermannBound2
    apply Nat.ceil_le.2
    rw [scale_const_cast]
    push_cast
    have hpos : (0 : ℝ) ≤ 4 * ((n : ℝ) + 1) * (k : ℝ) ^ 2 := by positivity
    nlinarith [mul_le_mul_of_nonneg_left h4 hpos]
  · obtain ⟨-, hGammaNonneg18, hγ⟩ := hGammaCondition i hi
    refine ⟨?_, ?_, base_weight_mul_level_exponent_le hk hnk hGammaNonneg18 hγ⟩
    · unfold levelExponent
      push_cast
      linarith [Nat.le_ceil ((stageCount n k : ℝ) * γ i)]
    · have hc := ceil_scaled_le_degree_term (n := n) hγ
      have a1 : (n + 1) * k ^ 4 ≤ (n + 1) * k ^ 5 :=
        Nat.mul_le_mul le_rfl (Nat.pow_le_pow_right hKPos (by norm_num))
      have a2 : n * k ≤ (n + 1) * k ^ 5 := by
        apply Nat.mul_le_mul (by omega)
        calc k = k ^ 1 := (pow_one k).symm
          _ ≤ k ^ 5 := Nat.pow_le_pow_right hKPos (by norm_num)
      rw [e]
      unfold levelExponent
      linarith
  · have hMulPowFiveLe : (n + 1) * k ^ 5 ≤ 2 * k ^ 6 := by
      calc (n + 1) * k ^ 5 ≤ (2 * k) * k ^ 5 := Nat.mul_le_mul (by omega) le_rfl
        _ = 2 * k ^ 6 := by ring
    have hPowSixLePowEight : k ^ 6 ≤ k ^ 8 := Nat.pow_le_pow_right hKPos (by norm_num)
    have hKLePowEight : k ≤ k ^ 8 := by
      calc k = k ^ 1 := (pow_one k).symm
        _ ≤ k ^ 8 := Nat.pow_le_pow_right hKPos (by norm_num)
    rw [e]
    unfold hSecondCoord
    linarith

end ArithmeticCore.NumberFields.PositivelyHomogeneous
