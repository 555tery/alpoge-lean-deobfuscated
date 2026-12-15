/- Reading edition
Constructs a positive integer of the form 1 + adᴱ with logarithmic height near a
prescribed nonnegative target and explicitly bounds the height of a.
-/

import P.Arithmetic.A.ArithmeticConstraintAndVanishingData

namespace ArithBounds

private theorem integerLogHeight_eq_log_of_ne_zero {x : ℤ} (hx : x ≠ 0) : ArithmeticCore.integerLogHeight x = Real.log x := by
  have h : (1 : ℝ) ≤ |(x : ℝ)| := by exact_mod_cast Int.one_le_abs hx
  rw [ArithmeticCore.integerLogHeight, max_eq_right h, Real.log_abs]

theorem exists_one_add_mul_pow_height_bounds {d : ℤ} (E : ℕ) {X : ℝ} (hd : d ≠ 0) (hX : 0 ≤ X) :
    ∃ a : ℤ, 0 < 1 + a * d ^ E ∧ X ≤ ArithmeticCore.integerLogHeight (1 + a * d ^ E) ∧
      ArithmeticCore.integerLogHeight (1 + a * d ^ E) ≤ X + E * ArithmeticCore.integerLogHeight d + 2 ∧
          ArithmeticCore.integerLogHeight a ≤ X + 1 := by
  have hDPowNeZero : d ^ E ≠ 0 := pow_ne_zero E hd
  set n := ⌈Real.exp X⌉₊
  obtain ⟨a, ha, habs⟩ : ∃ a : ℤ, a * d ^ E = n * |d ^ E| ∧ |a| = n := by
    rcases abs_choice (d ^ E) with h | h
    · exact ⟨n, by rw [h], Nat.abs_cast n⟩
    · exact ⟨-n, by rw [h]; ring, by rw [abs_neg, Nat.abs_cast]⟩
  have hHeightMulEqLogPow : E * ArithmeticCore.integerLogHeight d = Real.log ((|d ^ E| : ℤ) : ℝ) := by
    rw [integerLogHeight_eq_log_of_ne_zero hd, ← Real.log_pow, Int.cast_abs, Real.log_abs, Int.cast_pow]
  set m := |d ^ E|
  have hm : (1 : ℝ) ≤ m := by exact_mod_cast Int.one_le_abs hDPowNeZero
  have hy : 1 ≤ Real.exp X := Real.one_le_exp hX
  have hn : Real.exp X ≤ n := Nat.le_ceil _
  have hn' : (n : ℝ) < Real.exp X + 1 := Nat.ceil_lt_add_one (by positivity)
  have hOneAddNMPos : (0 : ℝ) < 1 + n * m := by positivity
  have hv' : (1 + n * m : ℤ) ≠ 0 := by exact_mod_cast hOneAddNMPos.ne'
  refine ⟨a, by rw [ha]; positivity, ?_, ?_, ?_⟩
  · rw [ha, integerLogHeight_eq_log_of_ne_zero hv', Real.le_log_iff_exp_le (by exact_mod_cast hOneAddNMPos)]
    push_cast
    nlinarith
  · rw [ha, hHeightMulEqLogPow, integerLogHeight_eq_log_of_ne_zero hv', Real.log_le_iff_le_exp
      (by exact_mod_cast hOneAddNMPos), Real.exp_add,
      Real.exp_add, Real.exp_log (by positivity)]
    push_cast
    have h2 : Real.exp X + 2 ≤ Real.exp X * Real.exp 2 := by
      nlinarith [Real.add_one_le_exp 2]
    nlinarith [mul_le_mul_of_nonneg_right h2 (by positivity : (0 : ℝ) ≤ m)]
  · have ha0 : a ≠ 0 := by
      rw [← abs_ne_zero, habs]
      exact_mod_cast Nat.one_le_iff_ne_zero.mp (Nat.one_le_cast.mp (hy.trans hn))
    rw [integerLogHeight_eq_log_of_ne_zero ha0, ← Real.log_abs, ← Int.cast_abs, habs, Real.log_le_iff_le_exp (by positivity),
      Real.exp_add]
    push_cast
    nlinarith [Real.add_one_le_exp 1]

end ArithBounds
