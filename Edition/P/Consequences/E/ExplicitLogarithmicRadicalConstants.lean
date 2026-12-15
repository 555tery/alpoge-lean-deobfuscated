/- Reading edition
Combines elementary logarithmic estimates with a radical inequality hypothesis to derive a
further bound using an explicit constant depending on the error parameter.
-/

module
public import P.Consequences.F.FaltingsToNaturalInequalityDefinitions
import Mathlib.Analysis.Complex.ExponentialBounds

@[expose] public section

namespace ArithmeticResults

open StatementData Real

private lemma natural_radical_pos2 (m : ℕ) : 0 < abcRadical m :=
  Finset.prod_pos fun _ hp => (Nat.prime_of_mem_primeFactors hp).pos

private lemma log_le_log_four_add_log {n r : ℕ} (hr : 0 < r) (hn : n ≤ 4 * r) :
    log (n : ℝ) ≤ log 4 + log (r : ℝ) := by
  have hr' : (0 : ℝ) < r := by exact_mod_cast hr
  rw [← Real.log_mul (by norm_num) hr'.ne']
  rcases Nat.eq_zero_or_pos n with h0 | hpos
  · rw [h0, Nat.cast_zero, Real.log_zero]
    exact Real.log_nonneg (by
      have : (1 : ℝ) ≤ r := by exact_mod_cast hr
      linarith)
  · exact Real.log_le_log (by exact_mod_cast hpos) (by exact_mod_cast hn)

private lemma log_explicit_radical_constant (C : ℕ → ℕ) (n : ℕ) :
    log (naturalInequalityConst C n : ℝ) =
      (3 * (C (4 * n + 5) : ℝ) + 14) * log 3 + 2 * log (12 * (n : ℝ) + 18) := by
  unfold naturalInequalityConst
  push_cast
  rw [Real.log_mul (by positivity) (by positivity), Real.log_pow, Real.log_pow]
  push_cast
  ring

private lemma auxiliary_log_constant_bounds (n : ℕ) :
    1 < log 3 ∧ log (1152 * π) ≤ 9 * log 2 + 2 * log 3 ∧
      log 2 + 2 * log 3 ≤ log (12 * (n : ℝ) + 18) := by
  refine ⟨?_, ?_, ?_⟩
  · rw [Real.lt_log_iff_exp_lt (by norm_num)]
    linarith [Real.exp_one_lt_d9]
  · have h : log (1152 * π) ≤ log ((2 : ℝ) ^ 9 * 3 ^ 2) :=
      Real.log_le_log (by positivity) (by nlinarith [Real.pi_le_four])
    have e : log ((2 : ℝ) ^ 9 * 3 ^ 2) = 9 * log 2 + 2 * log 3 := by
      rw [Real.log_mul (by positivity) (by positivity), Real.log_pow, Real.log_pow]
      push_cast
      ring
    rwa [e] at h
  · have h : log ((2 : ℝ) * 3 ^ 2) ≤ log (12 * (n : ℝ) + 18) :=
      Real.log_le_log (by positivity) (by
        have : (0 : ℝ) ≤ n := n.cast_nonneg
        linarith)
    have e : log ((2 : ℝ) * 3 ^ 2) = log 2 + 2 * log 3 := by
      rw [Real.log_mul (by positivity) (by positivity), Real.log_pow]
      push_cast
      ring
    rwa [e] at h

theorem radical_bound_of_log_estimates : NaturalInequalityOfMinimalCurveBound := by
  intro hH C hC n a b c ha hb hab habc
  obtain ⟨η, hη⟩ : ∃ η : ℝ, η = 1 / ((n : ℝ) + 1) := ⟨_, rfl⟩
  rw [← hη]
  have hnNonneg : (0 : ℝ) ≤ n := n.cast_nonneg
  have hEtaPos : 0 < η := by rw [hη]; positivity
  have hEtaLeOne : η ≤ 1 := by
    rw [hη, div_le_one (by positivity)]
    linarith
  obtain ⟨W, hΔ, hWSpec, hN, hc⟩ := hH η hEtaPos a b c ha hb hab habc
  have hh := hC (4 * n + 5) W hΔ hWSpec
  have hEtaIdent : (2 + η) * (1 / 2 + 1 / (((4 * n + 5 : ℕ) : ℝ) + 1)) = 1 + η := by
    rw [hη]
    push_cast
    field_simp
    ring
  have hε : η / (6 * (2 + η)) = 1 / (12 * (n : ℝ) + 18) := by
    rw [hη]
    field_simp
    ring
  have hLogEta : log (η / (6 * (2 + η))) = -log (12 * (n : ℝ) + 18) := by
    rw [hε, one_div, Real.log_inv]
  rw [hLogEta, hε] at hc
  have hLogEight : log (8 : ℝ) = 3 * log 2 := by
    rw [show (8 : ℝ) = 2 ^ 3 by norm_num, Real.log_pow]
    push_cast
    ring
  have hLogFour : log (4 : ℝ) = 2 * log 2 := by
    rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.log_pow]
    push_cast
    ring
  obtain ⟨constC, hP, hL⟩ := auxiliary_log_constant_bounds n
  have hLog2Lt := Real.log_two_lt_d9
  have hLog2Gt := Real.log_two_gt_d9
  have hP0 : 0 ≤ log (1152 * π) :=
    Real.log_nonneg (by nlinarith [Real.pi_gt_three])
  have he0 : 0 ≤ 1 / (12 * (n : ℝ) + 18) := by positivity
  have he1 : 1 / (12 * (n : ℝ) + 18) ≤ 1 / 12 := by
    rw [div_le_div_iff₀ (by positivity) (by norm_num)]
    linarith
  set L := log (12 * (n : ℝ) + 18)
  set constPart := 1 / 2 * log (1152 * π) + 1 / (12 * (n : ℝ) + 18) / 2 - 1 / 2 - 1 / 2 * -L
    with hEDef5
  have hConstNonneg : 0 ≤ constPart := by rw [hEDef5]; linarith
  have hEtaMulLe3 : (2 + η) * constPart ≤ 3 * constPart := mul_le_mul_of_nonneg_right (by linarith) hConstNonneg
  have hCNonneg : (0 : ℝ) ≤ C (4 * n + 5) := (C (4 * n + 5)).cast_nonneg
  have hCBound : (2 + η) * (C (4 * n + 5) : ℝ) ≤ 3 * (C (4 * n + 5) : ℝ) * log 3 := by
    nlinarith
  have h1 : (2 + η) * importedFaltingsHeightInt W ≤
      (1 + η) * log (curveWeightedRadical W : ℝ) + (2 + η) * (C (4 * n + 5) : ℝ) := by
    have := mul_le_mul_of_nonneg_left hh (by linarith : (0 : ℝ) ≤ 2 + η)
    rw [mul_add, ← mul_assoc, hEtaIdent] at this
    exact this
  have hRadBound := log_le_log_four_add_log (natural_radical_pos2 (a * b * c)) hN
  have h2 : (1 + η) * log (curveWeightedRadical W : ℝ) ≤
      (1 + η) * (log 4 + log (abcRadical (a * b * c) : ℝ)) :=
    mul_le_mul_of_nonneg_left hRadBound (by linarith)
  have h4 : (1 + η) * log (4 : ℝ) ≤ 2 * log 4 :=
    mul_le_mul_of_nonneg_right (by linarith) (by rw [hLogFour]; linarith)
  have hRadPos : (0 : ℝ) < abcRadical (a * b * c) := by exact_mod_cast natural_radical_pos2 _
  have hcpos : (0 : ℝ) < c := by exact_mod_cast (by omega : 0 < c)
  have hK : (0 : ℝ) < (naturalInequalityConst C n : ℝ) := by
    unfold naturalInequalityConst
    positivity
  have hLogCLe : log (c : ℝ) ≤ log (naturalInequalityConst C n : ℝ) +
      log (abcRadical (a * b * c) : ℝ) * (1 + η) := by
    rw [log_explicit_radical_constant]
    nlinarith
  rw [Real.rpow_def_of_pos hRadPos]
  calc (c : ℝ) = exp (log c) := (Real.exp_log hcpos).symm
    _ ≤ exp (log (naturalInequalityConst C n : ℝ) + log (abcRadical (a * b * c) : ℝ) * (1 + η)) :=
      Real.exp_le_exp.mpr hLogCLe
    _ = (naturalInequalityConst C n : ℝ) * exp (log (abcRadical (a * b * c) : ℝ) * (1 + η)) := by
      rw [Real.exp_add, Real.exp_log hK]

end ArithmeticResults
