/- Reading edition
Proves rules for propagating absolute bounds by integer powers of Q through exponent
enlargement, multiplication, addition, natural powers, square roots and finite sums.
-/

import P.Arithmetic.L.LimitEstimatesAndPrimeSystemRequirements

open scoped BigOperators
noncomputable section
namespace ArithmeticCore.E.Setup2
open ArithmeticCore.E

theorem power_bound_mono : linearApproachMonotonicity := by
  intro Q x w w' hQ hx hww
  exact ⟨hx.le.trans (zpow_le_zpow_right₀ hQ hww)⟩

theorem power_bound_mul : linearApproachProduct := by
  intro Q x y w w' hQ hx hy
  have hQPos7 : (1:ℝ) ≤ Q := hQ.out
  have hQNe5 : Q ≠ 0 := (lt_of_lt_of_le one_pos hQPos7).ne'
  refine ⟨?_⟩
  rw [abs_mul, zpow_add₀ hQNe5]
  exact mul_le_mul hx.le hy.le (abs_nonneg _) (zpow_nonneg (by linarith) _)

theorem power_bound_add : linearApproachSum := by
  intro Q x y w w' hQ hx hy
  have hTwoLeQ5 : (2:ℝ) ≤ Q := hQ.out
  have hQPos7 : (1:ℝ) ≤ Q := by linarith
  have hQNe5 : Q ≠ 0 := (lt_of_lt_of_le one_pos hQPos7).ne'
  refine ⟨?_⟩
  have h1 : Q ^ w ≤ Q ^ (max w w') := zpow_le_zpow_right₀ hQPos7 (le_max_left _ _)
  have h2 : Q ^ w' ≤ Q ^ (max w w') := zpow_le_zpow_right₀ hQPos7 (le_max_right _ _)
  have h3 : Q ^ (max w w' + 1) = Q ^ (max w w') * Q := by rw [zpow_add₀ hQNe5, zpow_one]
  have h4 : 0 ≤ Q ^ (max w w') := zpow_nonneg (by linarith) _
  have h5 : Q ^ (max w w') * 2 ≤ Q ^ (max w w') * Q := mul_le_mul_of_nonneg_left hTwoLeQ5 h4
  have hx' := abs_le.mp (hx.le.trans h1)
  have hy' := abs_le.mp (hy.le.trans h2)
  rw [h3, abs_le]
  constructor <;> linarith [hx'.1, hx'.2, hy'.1, hy'.2]

theorem power_bound_pow : linearApproachPower := by
  intro Q x w k hQ hx
  refine ⟨?_⟩
  rw [abs_pow, mul_comm, zpow_mul, zpow_natCast]
  gcongr
  exact hx.le

theorem power_bound_sqrt : linearApproachSquareRoot := by
  intro Q x w hQ hx
  have hQPos7 : (1:ℝ) ≤ Q := hQ.out
  have hQNe5 : Q ≠ 0 := (lt_of_lt_of_le one_pos hQPos7).ne'
  refine ⟨?_⟩
  set m : ℤ := (w + 1) / 2 with hm
  have hWLeMM : w ≤ m + m := by omega
  have hQPowNonneg : 0 ≤ Q ^ m := zpow_nonneg (by linarith) _
  rw [abs_of_nonneg (Real.sqrt_nonneg x)]
  have h1 : x ≤ Q ^ m * Q ^ m := by
    calc x ≤ |x| := le_abs_self x
      _ ≤ Q ^ w := hx.le
      _ ≤ Q ^ (m + m) := zpow_le_zpow_right₀ hQPos7 hWLeMM
      _ = Q ^ m * Q ^ m := zpow_add₀ hQNe5 m m
  calc √x ≤ √(Q ^ m * Q ^ m) := Real.sqrt_le_sqrt h1
    _ = Q ^ m := Real.sqrt_mul_self hQPowNonneg

theorem nat_cast_add_one_le_two_pow (n : ℕ) : (n : ℝ) + 1 ≤ 2 ^ n := by
  induction n with
  | zero => norm_num
  | succ n ih =>
    rw [pow_succ]
    push_cast
    have hn : (0:ℝ) ≤ n := Nat.cast_nonneg n
    linarith

theorem power_bound_nat_cast : linearApproachNatCast := by
  intro Q k hQ
  have hTwoLeQ5 : (2:ℝ) ≤ Q := hQ.out
  refine ⟨?_⟩
  rw [zpow_natCast, abs_of_nonneg (Nat.cast_nonneg k)]
  calc (k:ℝ) ≤ 2 ^ k := by linarith [nat_cast_add_one_le_two_pow k]
    _ ≤ Q ^ k := by gcongr

theorem power_bound_finset_sum : linearApproachFiniteSum := by
  intro ι Q s f w k hQ hcard hf
  have hQNe5 : Q ≠ 0 := (lt_of_lt_of_le one_pos hQ).ne'
  have hQPowWNonneg : 0 ≤ Q ^ w := zpow_nonneg (by linarith) _
  refine ⟨?_⟩
  calc |∑ i ∈ s, f i| ≤ ∑ i ∈ s, |f i| := Finset.abs_sum_le_sum_abs f s
    _ ≤ ∑ i ∈ s, Q ^ w := Finset.sum_le_sum fun i hi => (hf i hi).le
    _ = (s.card : ℝ) * Q ^ w := by rw [Finset.sum_const, nsmul_eq_mul]
    _ ≤ Q ^ k * Q ^ w := mul_le_mul_of_nonneg_right hcard hQPowWNonneg
    _ = Q ^ ((k : ℤ) + w) := by rw [zpow_add₀ hQNe5, zpow_natCast]

end ArithmeticCore.E.Setup2
