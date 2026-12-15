/- Reading edition
Verifies simple admissibility for the chosen approximation depth, simplifies the resulting
exponent margin, and derives paired truncated radical bound consequences.
-/

module
public import P.Roth.F.FactorAuxiliaryAndCountingReductions

@[expose] public section

namespace ArithmeticCore.Roth2
open MvPolynomial

private theorem simple_admissible_approximation_depth {d : ℕ} (hd : 1 ≤ d) (t : ℕ) : ThueSiegelAdmissibleChernoff
    (chernoffDimensionParameter d t) d (2 + 5 / (6 * ((t : ℝ) + 1))) := by
  unfold ThueSiegelAdmissibleChernoff
  have hOneLeTAddOne : (1 : ℝ) ≤ (t : ℝ) + 1 := by
    have : (0 : ℝ) ≤ t := Nat.cast_nonneg t
    linarith
  have htAddOneNeZero : (t : ℝ) + 1 ≠ 0 := by linarith
  have hFractionPos : 0 < 5 / (6 * ((t : ℝ) + 1)) := by positivity
  have hFractionLeFiveSixths : 5 / (6 * ((t : ℝ) + 1)) ≤ 5 / 6 :=
    div_le_div_of_nonneg_left (by norm_num) (by norm_num) (by linarith)
  refine ⟨by linarith, ?_⟩
  obtain ⟨δ, hδ⟩ : ∃ δ : ℝ, δ = 5 / (6 * ((t : ℝ) + 1)) := ⟨_, rfl⟩
  rw [← hδ] at hFractionPos hFractionLeFiveSixths ⊢
  have hTwoAddDeltaNeZero : (2 + δ) ≠ 0 := by linarith
  obtain ⟨x, hx⟩ : ∃ x : ℝ, x = δ ^ 2 / (2 + δ) ^ 2 := ⟨_, rfl⟩
  have hx0 : 0 ≤ x := by
    rw [hx]
    positivity
  have hq : 4 * (2 + δ - 1) = (2 + δ) ^ 2 * (1 - x) := by
    rw [hx]
    field_simp
    ring
  have hOneSubXNonneg : 0 ≤ 1 - x := by
    have h1x : 1 - x = 4 * (2 + δ - 1) / (2 + δ) ^ 2 := by
      rw [hq]
      field_simp
    rw [h1x]
    exact div_nonneg (by linarith) (by positivity)
  have hOneLeScaledX : 1 ≤ 12 * ((t : ℝ) + 1) ^ 2 * x := by
    have hScaledXEq : 12 * ((t : ℝ) + 1) ^ 2 * x = 25 / (3 * (2 + δ) ^ 2) := by
      rw [hx, hδ]
      field_simp
      ring
    rw [hScaledXEq, le_div_iff₀ (by positivity)]
    nlinarith
  have hOneSubXLeExp : 1 - x ≤ Real.exp (-x) := by linarith [Real.add_one_le_exp (-x)]
  have hExpNegOneLeHalf : Real.exp (-1) ≤ 1 / 2 := by
    rw [Real.exp_neg, inv_eq_one_div]
    exact one_div_le_one_div_of_le (by norm_num) (by linarith [Real.add_one_le_exp (1 : ℝ)])
  have hExponentCast : ((12 * (t + 1) ^ 2 : ℕ) : ℝ) = 12 * ((t : ℝ) + 1) ^ 2 := by
    push_cast
    ring
  have hpPow : (1 - x) ^ (12 * (t + 1) ^ 2) ≤ 1 / 2 :=
    calc (1 - x) ^ (12 * (t + 1) ^ 2) ≤ Real.exp (-x) ^ (12 * (t + 1) ^ 2) := pow_le_pow_left₀ hOneSubXNonneg hOneSubXLeExp _
      _ = Real.exp (((12 * (t + 1) ^ 2 : ℕ) : ℝ) * (-x)) := (Real.exp_nat_mul (-x) _).symm
      _ ≤ Real.exp (-1) := Real.exp_le_exp.mpr (by rw [hExponentCast]; linarith)
      _ ≤ 1 / 2 := hExpNegOneLeHalf
  have hdk : (d : ℝ) < 2 ^ (Nat.log 2 d + 1) := by
    exact_mod_cast Nat.lt_pow_succ_log_self (by norm_num : 1 < 2) d
  have hn : chernoffDimensionParameter d t = 12 * (t + 1) ^ 2 * (Nat.log 2 d + 1) + 2 := by
    unfold chernoffDimensionParameter
    ring
  have hpn : (1 - x) ^ chernoffDimensionParameter d t ≤ (1 / 2) ^ (Nat.log 2 d + 1) :=
    calc (1 - x) ^ chernoffDimensionParameter d t ≤ (1 - x) ^ (12 * (t + 1) ^ 2 * (Nat.log 2 d + 1)) :=
          pow_le_pow_of_le_one hOneSubXNonneg (by linarith) (by omega)
      _ = ((1 - x) ^ (12 * (t + 1) ^ 2)) ^ (Nat.log 2 d + 1) := pow_mul _ _ _
      _ ≤ (1 / 2) ^ (Nat.log 2 d + 1) := pow_le_pow_left₀ (pow_nonneg hOneSubXNonneg _) hpPow _
  have hBasicBound : (d : ℝ) * (1 - x) ^ chernoffDimensionParameter d t ≤ 1 :=
    calc (d : ℝ) * (1 - x) ^ chernoffDimensionParameter d t ≤ d * (1 / 2) ^ (Nat.log 2 d + 1) :=
          mul_le_mul_of_nonneg_left hpn (Nat.cast_nonneg d)
      _ ≤ 2 ^ (Nat.log 2 d + 1) * (1 / 2) ^ (Nat.log 2 d + 1) :=
          mul_le_mul_of_nonneg_right hdk.le (by positivity)
      _ = 1 := by
          rw [← mul_pow]
          norm_num
  rw [hq, mul_pow, pow_mul]
  calc (d : ℝ) * (((2 + δ) ^ 2) ^ chernoffDimensionParameter d t * (1 - x) ^ chernoffDimensionParameter d t)
      = ((2 + δ) ^ 2) ^ chernoffDimensionParameter d t * ((d : ℝ) * (1 - x) ^ chernoffDimensionParameter d t) := by ring
    _ ≤ ((2 + δ) ^ 2) ^ chernoffDimensionParameter d t * 1 := mul_le_mul_of_nonneg_left hBasicBound (by positivity)
    _ = ((2 + δ) ^ 2) ^ chernoffDimensionParameter d t := mul_one _

private theorem exponent_precision_identity (d t : ℕ) :
    (d : ℝ) - (2 + 5 / (6 * ((t : ℝ) + 1))) - 2 * (1 / (((chernoffStepParameter t : ℕ) : ℝ) + 1)) =
      (d : ℝ) - 2 - 2 * (1 / (2 * ((t : ℝ) + 1))) := by
  unfold chernoffStepParameter
  push_cast
  have hT : (t : ℝ) + 1 ≠ 0 := by positivity
  have hT' : 12 * (t : ℝ) + 11 + 1 ≠ 0 := by positivity
  field_simp
  ring

theorem paired_truncated_bound_consequences : pairedTruncatedBoundConsequences := by
  intro C hT hS
  refine ⟨fun d t hd F hF => ?_, fun d t hd F hF => ?_⟩
  · unfold TruncatedRadicalBound
    intro x y hxy hNonzero hC
    have h := hT (chernoffDimensionParameter d t) d (chernoffStepParameter t) (by unfold chernoffDimensionParameter; omega) hd _
      (Or.inl (simple_admissible_approximation_depth (by omega) t)) F hF x y hxy hNonzero hC
    rw [← exponent_precision_identity d t]
    exact h
  · unfold SUnitSplitBound
    intro S hSp x y hxy hNonzero hC
    have h := hS (chernoffDimensionParameter d t) d (chernoffStepParameter t) (by unfold chernoffDimensionParameter; omega) hd _
      (Or.inl (simple_admissible_approximation_depth (by omega) t)) F hF S hSp x y hxy hNonzero hC
    rw [← exponent_precision_identity d t]
    exact h

end ArithmeticCore.Roth2
