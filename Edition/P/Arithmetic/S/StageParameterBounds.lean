/- Reading edition
Extracts bounds 0 ≤ τ ≤ 1/4 and 0 ≤ γ ≤ k²/4 from the arithmetic hypotheses and combines
ceiling and level exponent estimates to prove the stage homogenization parameter bounds.
-/

import P.Arithmetic.W.WittHomogenizationTransferConditions

open scoped BigOperators
noncomputable section
namespace ArithmeticCore.E.PositivelyHomogeneous
open AuxiliaryTheory MvPolynomial

section
variable {ι κ φ : Type} [Fintype ι] [Fintype κ] [Fintype φ]

theorem tau_bounds_of_arithmetic {s k Q : ℕ} {J : ℝ} {z : ι → ℤ} {ρ : κ → MvPolynomial ι ℤ}
    {u : ℕ → φ → MvPolynomial ι ℤ} {g : ℕ → φ → ℕ} {τ : ι → ℝ} {γ : ℕ → ℝ} (hIndexJ : 0 < J)
    (h : ConstantTuple2.arithmeticHypotheses s k Q J z ρ u g τ γ) (l : ι) : 0 ≤ τ l ∧ τ l ≤ 1 / 4 := by
  obtain ⟨h1, h2⟩ := h.1 l
  have h0 : 0 ≤ integerLogHeight (z l) := Real.log_nonneg (le_max_left _ _)
  exact ⟨by nlinarith, h2⟩

theorem gamma_bounds_of_arithmetic {s k Q : ℕ} {J : ℝ} {z : ι → ℤ} {ρ : κ → MvPolynomial ι ℤ}
    {u : ℕ → φ → MvPolynomial ι ℤ} {g : ℕ → φ → ℕ} {τ : ι → ℝ} {γ : ℕ → ℝ} (hIndexJ : 0 < J)
    (hφ : Fintype.card φ ≤ k) (h : ConstantTuple2.arithmeticHypotheses s k Q J z ρ u g τ γ) {j : ℕ} (hj : j < s) :
    0 ≤ γ j ∧ γ j ≤ (k : ℝ) ^ 2 / 4 := by
  obtain ⟨hf, -, hGammaNonneg19, hγ⟩ := h.2.2 j hj
  refine ⟨hGammaNonneg19, ?_⟩
  have hWeightedRatioBound : ∀ f, (g j f : ℝ) * (integerLogHeight (eval z (u j f)) / J) ≤ (k : ℝ) * (1 / 4) := by
    intro f
    obtain ⟨-, hg, -, hl⟩ := hf f
    have h0 : 0 ≤ integerLogHeight (eval z (u j f)) := Real.log_nonneg (le_max_left _ _)
    have hx : integerLogHeight (eval z (u j f)) / J ≤ 1 / 4 := by
      rw [div_le_iff₀ hIndexJ]
      linarith
    exact mul_le_mul (by exact_mod_cast hg) hx (div_nonneg h0 hIndexJ.le) (Nat.cast_nonneg k)
  have hsum : ∑ f, (g j f : ℝ) * (integerLogHeight (eval z (u j f)) / J) ≤
      (Fintype.card φ : ℝ) * ((k : ℝ) * (1 / 4)) := by
    calc _ ≤ ∑ _f : φ, (k : ℝ) * (1 / 4) := Finset.sum_le_sum fun f _ => hWeightedRatioBound f
      _ = _ := by rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  have hcard : (Fintype.card φ : ℝ) * ((k : ℝ) * (1 / 4)) ≤ (k : ℝ) * ((k : ℝ) * (1 / 4)) :=
    mul_le_mul_of_nonneg_right (by exact_mod_cast hφ) (by positivity)
  have hInvKNonneg : (0 : ℝ) ≤ 1 / (k : ℝ) := by positivity
  nlinarith

end

theorem cast_stage_count (n k : ℕ) : (stageCount n k : ℝ) = 4 * ((n : ℝ) + 1) * (k : ℝ) ^ 2 := by
  unfold stageCount
  push_cast
  ring

theorem ceil_stage_count_mul_le {n k : ℕ} {x : ℝ} (hx : x ≤ (k : ℝ) ^ 2 / 4) :
    ⌈(stageCount n k : ℝ) * x⌉₊ ≤ (n + 1) * k ^ 4 := by
  apply Nat.ceil_le.2
  rw [cast_stage_count]
  push_cast
  have hpos : (0 : ℝ) ≤ 4 * ((n : ℝ) + 1) * (k : ℝ) ^ 2 := by positivity
  nlinarith [mul_le_mul_of_nonneg_left hx hpos]

theorem stage_weight_le_three_mul_pow_five {n k : ℕ} {γ : ℕ → ℝ} {i : ℕ} (hk : 1 ≤ k) (hn : n ≤ k)
    (hγ : γ i ≤ (k : ℝ) ^ 2 / 4) : levelExponent n k γ i ≤ 3 * k ^ 5 := by
  have hc := ceil_stage_count_mul_le (n := n) hγ
  have a1 : (n + 1) * k ^ 4 ≤ 2 * k ^ 5 := by
    calc (n + 1) * k ^ 4 ≤ (2 * k) * k ^ 4 := Nat.mul_le_mul (by omega) le_rfl
      _ = 2 * k ^ 5 := by ring
  have a2 : n * k ≤ k ^ 5 := by
    calc n * k ≤ k * k := Nat.mul_le_mul hn le_rfl
      _ = k ^ 2 := by ring
      _ ≤ k ^ 5 := Nat.pow_le_pow_right (by omega) (by norm_num)
  unfold levelExponent
  linarith

theorem scaled_stage_weight_le {n k : ℕ} {γ : ℕ → ℝ} {i : ℕ} (hk : 1 ≤ k) (hn : n ≤ k) (hGammaNonneg19 : 0 ≤ γ i)
    (hγ : γ i ≤ (k : ℝ) ^ 2 / 4) : baseWeight3 n k * (levelExponent n k γ i : ℝ) ≤ levelWeight3 k γ i := by
  have hK : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
  have hK0 : (k : ℝ) ≠ 0 := by positivity
  have hn1 : (n : ℝ) + 1 ≠ 0 := by positivity
  have hFactorPos : (0 : ℝ) < (stageCount n k : ℝ) := by rw [cast_stage_count]; positivity
  have hr0 : (0 : ℝ) ≤ (stageCount n k : ℝ) * γ i := mul_nonneg hFactorPos.le hGammaNonneg19
  have hD1 : (levelExponent n k γ i : ℝ) ≤ (stageCount n k : ℝ) * γ i + ((n : ℝ) + 1) * (k : ℝ) := by
    unfold levelExponent
    push_cast
    have := Nat.ceil_lt_add_one hr0
    nlinarith
  have hCoeffLeThreeKPowFive : (levelExponent n k γ i : ℝ) ≤ 3 * (k : ℝ) ^ 5 := by
    exact_mod_cast stage_weight_le_three_mul_pow_five hk hn hγ
  have hA : 1 / (stageCount n k : ℝ) * (levelExponent n k γ i : ℝ) ≤ γ i + 1 / (4 * (k : ℝ)) := by
    calc 1 / (stageCount n k : ℝ) * (levelExponent n k γ i : ℝ)
        ≤ 1 / (stageCount n k : ℝ) * ((stageCount n k : ℝ) * γ i + ((n : ℝ) + 1) * (k : ℝ)) :=
          mul_le_mul_of_nonneg_left hD1 (by positivity)
      _ = γ i + 1 / (4 * (k : ℝ)) := by
          rw [cast_stage_count]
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

theorem stage_homogenization_parameter_bounds : stageHomogenizationParameterBounds := by
  intro ι κ φ _ _ _ n s k hφ hn hnk hKCondition J z ρ u g τ γ hIndexJ h
  have hk : 1 ≤ k := by omega
  have hKPos : 0 < k := by omega
  refine ⟨fun l => ?_, fun i hi => ?_, ?_⟩
  · obtain ⟨h0, h4⟩ := tau_bounds_of_arithmetic hIndexJ h l
    have hr0 : (0 : ℝ) ≤ (stageCount n k : ℝ) * τ l := mul_nonneg (Nat.cast_nonneg _) h0
    refine ⟨h0, (Nat.ceil_lt_add_one hr0).le, ?_⟩
    unfold ackermannBound2
    apply Nat.ceil_le.2
    rw [cast_stage_count]
    push_cast
    have hpos : (0 : ℝ) ≤ 4 * ((n : ℝ) + 1) * (k : ℝ) ^ 2 := by positivity
    nlinarith [mul_le_mul_of_nonneg_left h4 hpos]
  · obtain ⟨hGammaNonneg19, hγ⟩ := gamma_bounds_of_arithmetic hIndexJ hφ h hi
    refine ⟨hGammaNonneg19, hγ, ?_, ?_, scaled_stage_weight_le hk hnk hGammaNonneg19 hγ⟩
    · unfold levelExponent
      push_cast
      linarith [Nat.le_ceil ((stageCount n k : ℝ) * γ i)]
    · have hc := ceil_stage_count_mul_le (n := n) hγ
      have a1 : (n + 1) * k ^ 4 ≤ (n + 1) * k ^ 5 :=
        Nat.mul_le_mul le_rfl (Nat.pow_le_pow_right hKPos (by norm_num))
      have a2 : n * k ≤ (n + 1) * k ^ 5 := by
        apply Nat.mul_le_mul (by omega)
        calc k = k ^ 1 := (pow_one k).symm
          _ ≤ k ^ 5 := Nat.pow_le_pow_right hKPos (by norm_num)
      have e : degreeBudget2 n k = 12 * ((n + 1) * k ^ 5) := by unfold degreeBudget2 stageCount; ring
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
    have e : degreeBudget2 n k = 12 * ((n + 1) * k ^ 5) := by unfold degreeBudget2 stageCount; ring
    rw [e]
    unfold hSecondCoord
    linarith

end ArithmeticCore.E.PositivelyHomogeneous
