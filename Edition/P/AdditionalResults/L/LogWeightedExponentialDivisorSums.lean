/- Reading edition
Bounds partial sums of σ1(m) log(2m) exp(−m/b) by 20B² log(2B), where B is the maximum of
b and one.
-/

module

public import P.AdditionalResults.E.ExponentialDivisorSumBound
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.Complex.ExponentialBounds

@[expose] public section

open Finset

private lemma log_mul_exp_neg_le_half_decay {b : ℝ} (hb : 1 ≤ b) (m : ℕ) :
    Real.log (2 * m) * Real.exp (-(m : ℝ) / b) ≤
      (Real.log (2 * b) + 1) * Real.exp (-(m : ℝ) / (2 * b)) := by
  have hNonneg6 : 0 < b := by linarith
  have hL : 0 ≤ Real.log (2 * b) := Real.log_nonneg (by linarith)
  rcases Nat.eq_zero_or_pos m with rfl | hm
  · simp only [Nat.cast_zero, mul_zero, Real.log_zero, zero_mul]
    positivity
  have hm0 : (0 : ℝ) < m := Nat.cast_pos.2 hm
  set t := (m : ℝ) / b with ht
  have hPos12 : 0 < t := by positivity
  set E := Real.exp (-(m : ℝ) / (2 * b)) with hEEq
  set F := Real.exp ((m : ℝ) / (2 * b)) with hFDef
  have hENonneg : 0 ≤ E := (Real.exp_pos _).le
  have hEF : E * F = 1 := by
    rw [hEEq, hFDef, ← Real.exp_add, neg_div, neg_add_cancel, Real.exp_zero]
  have hEBound : E ≤ 1 := Real.exp_le_one_iff.2 (by rw [neg_div]; exact neg_nonpos.2 (by positivity))
  have hExpMul : Real.exp (-(m : ℝ) / b) = E * E := by
    rw [hEEq, ← Real.exp_add]
    congr 1
    field_simp
    ring
  have hlog : Real.log (2 * m) = Real.log (2 * b) + Real.log t := by
    rw [← Real.log_mul (by positivity) hPos12.ne']
    congr 1
    rw [ht]
    field_simp
  have hlt := Real.log_le_sub_one_of_pos hPos12
  have hq : t - 1 ≤ F := by
    have h4 := Real.add_one_le_exp (t / 4)
    have h2 : F = Real.exp (t / 4) * Real.exp (t / 4) := by
      rw [hFDef, ← Real.exp_add, ht]
      congr 1
      field_simp
      ring
    rw [h2]
    nlinarith [mul_le_mul h4 h4 (by positivity) (Real.exp_pos _).le, sq_nonneg (t / 4 - 1)]
  have h1 : (t - 1) * E ≤ 1 := by
    calc (t - 1) * E ≤ F * E := mul_le_mul_of_nonneg_right hq hENonneg
      _ = 1 := by rw [mul_comm, hEF]
  rw [hExpMul, hlog]
  calc (Real.log (2 * b) + Real.log t) * (E * E)
      ≤ (Real.log (2 * b) + (t - 1)) * (E * E) :=
        mul_le_mul_of_nonneg_right (by linarith) (by positivity)
    _ = Real.log (2 * b) * E * E + (t - 1) * E * E := by ring
    _ ≤ Real.log (2 * b) * E * 1 + 1 * E := by
        gcongr
    _ = (Real.log (2 * b) + 1) * E := by ring

theorem ArithmeticFunction.sum_sigma_log_exp_le_of_one_le {b : ℝ} (hb : 1 ≤ b) (M : ℕ) :
    ∑ m ∈ range M, (ArithmeticFunction.sigma 1 m : ℝ) * Real.log (2 * m) * Real.exp (-(m : ℝ) / b) ≤
      20 * b ^ 2 * Real.log (2 * b) := by
  have hNonneg6 : 0 < b := by linarith
  have hL2 : Real.log 2 ≤ Real.log (2 * b) := Real.log_le_log (by norm_num) (by linarith)
  have hLogTwo3 := Real.log_two_gt_d9
  calc _
      ≤ ∑ m ∈ range M, (Real.log (2 * b) + 1) *
          ((ArithmeticFunction.sigma 1 m : ℝ) * Real.exp (-(m : ℝ) / (2 * b))) := by
        refine Finset.sum_le_sum fun m _ => ?_
        have hσ : (0 : ℝ) ≤ ArithmeticFunction.sigma 1 m := Nat.cast_nonneg _
        calc _
            = (ArithmeticFunction.sigma 1 m : ℝ) *
                (Real.log (2 * m) * Real.exp (-(m : ℝ) / b)) := by
              ring
          _ ≤ (ArithmeticFunction.sigma 1 m : ℝ) *
              ((Real.log (2 * b) + 1) * Real.exp (-(m : ℝ) / (2 * b))) :=
              mul_le_mul_of_nonneg_left (log_mul_exp_neg_le_half_decay hb m) hσ
          _ = _ := by ring
    _ = (Real.log (2 * b) + 1) *
          ∑ m ∈ range M, (ArithmeticFunction.sigma 1 m : ℝ) * Real.exp (-(m : ℝ) / (2 * b)) := by
        rw [Finset.mul_sum]
    _ ≤ (Real.log (2 * b) + 1) * (2 * (2 * b) ^ 2) :=
        mul_le_mul_of_nonneg_left
          (ArithmeticFunction.sum_sigma_one_exp_neg_le (by positivity) M) (by linarith)
    _ ≤ 20 * b ^ 2 * Real.log (2 * b) := by
        nlinarith [mul_nonneg (sq_nonneg b) (by linarith : (0 : ℝ) ≤ 12 * Real.log (2 * b) - 8)]

theorem ArithmeticFunction.sum_sigma_log_exp_le {b : ℝ} (hb : 0 < b)
    (M : ℕ) :
    ∑ m ∈ range M, (ArithmeticFunction.sigma 1 m : ℝ) * Real.log (2 * m) * Real.exp (-(m : ℝ) / b) ≤
      20 * max b 1 ^ 2 * Real.log (2 * max b 1) := by
  have hB : 1 ≤ max b 1 := le_max_right _ _
  refine le_trans (Finset.sum_le_sum fun m _ => ?_)
    (ArithmeticFunction.sum_sigma_log_exp_le_of_one_le hB M)
  rcases Nat.eq_zero_or_pos m with rfl | hm
  · simp
  have hm1 : (1 : ℝ) ≤ m := Nat.one_le_cast.2 hm
  have hlog : 0 ≤ Real.log (2 * m) := Real.log_nonneg (by linarith)
  have hExp : Real.exp (-(m : ℝ) / b) ≤ Real.exp (-(m : ℝ) / max b 1) := by
    refine Real.exp_le_exp.2 ?_
    rw [neg_div, neg_div, neg_le_neg_iff]
    exact div_le_div_of_nonneg_left (by positivity) hb (le_max_left _ _)
  exact mul_le_mul_of_nonneg_left hExp (by positivity)
