/- Reading edition
Proves basic identities for integer log height and finds a positive multiplier n making 1
+ n·m have log height in a prescribed window, yielding controlled congruence integers.
-/

module
public import P.Arithmetic.W.WittIntegerSpecializationAssembly

@[expose] public section

namespace ArithmeticCore.UniformSelection.HasSmallRelation3

theorem integerLogHeight_eq_log_of_one_le {x : ℤ} (h : 1 ≤ x) : ArithmeticCore.integerLogHeight x = Real.log x := by
  have hx : (1 : ℝ) ≤ x := by exact_mod_cast h
  unfold ArithmeticCore.integerLogHeight
  rw [abs_of_pos (by linarith), max_eq_right hx]

theorem height_neg (x : ℤ) : ArithmeticCore.integerLogHeight (-x) = ArithmeticCore.integerLogHeight x := by
  unfold ArithmeticCore.integerLogHeight
  push_cast
  rw [abs_neg]

theorem height_abs (x : ℤ) : ArithmeticCore.integerLogHeight |x| = ArithmeticCore.integerLogHeight x := by
  unfold ArithmeticCore.integerLogHeight
  push_cast
  rw [abs_abs]

theorem height_pow5 {d : ℤ} (hd : d ≠ 0) (E : ℕ) : ArithmeticCore.integerLogHeight (d ^ E) = E * ArithmeticCore.integerLogHeight d := by
  have h1 : (1 : ℝ) ≤ |(d : ℝ)| := by
    have : (1 : ℤ) ≤ |d| := Int.one_le_abs hd
    exact_mod_cast this
  have h2 : (1 : ℝ) ≤ |(d : ℝ)| ^ E := one_le_pow₀ h1
  unfold ArithmeticCore.integerLogHeight
  push_cast
  rw [abs_pow, max_eq_right h1, max_eq_right h2, Real.log_pow]

theorem exists_congruent_shift_height_window {m : ℤ} (hm : 1 ≤ m) {X : ℝ} (hX : 0 ≤ X) :
    ∃ n : ℤ, 1 ≤ n ∧ X ≤ ArithmeticCore.integerLogHeight (1 + n * m) ∧ ArithmeticCore.integerLogHeight (1 +
        n * m) ≤ X + ArithmeticCore.integerLogHeight m + 2 ∧
      ArithmeticCore.integerLogHeight n ≤ X + 1 := by
  set y := Real.exp X with hy
  have hy1 : 1 ≤ y := by have := Real.add_one_le_exp X; linarith
  have hN1 : y ≤ (⌈y⌉₊ : ℝ) := Nat.le_ceil y
  have hN2 : (⌈y⌉₊ : ℝ) < y + 1 := Nat.ceil_lt_add_one (by linarith)
  have he1 : 2 ≤ Real.exp 1 := by have := Real.add_one_le_exp 1; linarith
  have hESq : 3 ≤ Real.exp 2 := by have := Real.add_one_le_exp 2; linarith
  have hMBound2 : (1 : ℝ) ≤ m := by exact_mod_cast hm
  have hNReal : (1 : ℝ) ≤ (⌈y⌉₊ : ℝ) := le_trans hy1 hN1
  have hNN : 1 ≤ ⌈y⌉₊ := by exact_mod_cast hNReal
  have hNAux2 : (1 : ℤ) ≤ (⌈y⌉₊ : ℤ) := by exact_mod_cast hNN
  have hWitness : (1 : ℤ) ≤ 1 + (⌈y⌉₊ : ℤ) * m := by nlinarith
  refine ⟨⌈y⌉₊, hNAux2, ?_, ?_, ?_⟩
  · rw [integerLogHeight_eq_log_of_one_le hWitness]
    push_cast
    calc X = Real.log y := (Real.log_exp X).symm
      _ ≤ Real.log (1 + (⌈y⌉₊ : ℝ) * m) := Real.log_le_log (by linarith) (by nlinarith)
  · rw [integerLogHeight_eq_log_of_one_le hWitness, integerLogHeight_eq_log_of_one_le hm]
    push_cast
    have ha : 1 + (⌈y⌉₊ : ℝ) * m ≤ (y + 2) * m := by nlinarith
    have hb : (y + 2) * m ≤ y * m * Real.exp 2 := by
      nlinarith [mul_nonneg (sub_nonneg.2 hy1) (by linarith : (0 : ℝ) ≤ m),
        mul_nonneg (sub_nonneg.2 hESq) (mul_nonneg (by linarith : (0 : ℝ) ≤ y) (by linarith : (0 : ℝ) ≤ m))]
    have hc : 1 + (⌈y⌉₊ : ℝ) * m ≤ Real.exp (X + Real.log m + 2) := by
      rw [Real.exp_add, Real.exp_add, Real.exp_log (by linarith)]
      linarith
    calc Real.log (1 + (⌈y⌉₊ : ℝ) * m) ≤ Real.log (Real.exp (X + Real.log m + 2)) :=
          Real.log_le_log (by nlinarith) hc
      _ = X + Real.log m + 2 := Real.log_exp _
  · rw [integerLogHeight_eq_log_of_one_le hNAux2]
    push_cast
    have hc : (⌈y⌉₊ : ℝ) ≤ Real.exp (X + 1) := by
      rw [Real.exp_add]
      nlinarith [mul_nonneg (sub_nonneg.2 he1) (by linarith : (0 : ℝ) ≤ y)]
    calc Real.log (⌈y⌉₊ : ℝ) ≤ Real.log (Real.exp (X + 1)) := Real.log_le_log (by linarith) hc
      _ = X + 1 := Real.log_exp _

end ArithmeticCore.UniformSelection.HasSmallRelation3

theorem ArithmeticCore.UniformSelection.HasSmallRelation3.integral_coefficient_power_bound :
    ArithmeticCore.UniformSelection.HasSmallRelation3.PowerShiftStatement := by
  unfold ArithmeticCore.UniformSelection.HasSmallRelation3.PowerShiftStatement
  intro d E X hd hX
  have hM : d ^ E ≠ 0 := pow_ne_zero E hd
  have hm : (1 : ℤ) ≤ |d ^ E| := Int.one_le_abs hM
  obtain ⟨n, hn, h1, h2, h3⟩ := ArithmeticCore.UniformSelection.HasSmallRelation3.exists_congruent_shift_height_window hm hX
  rw [ArithmeticCore.UniformSelection.HasSmallRelation3.height_abs,
      ArithmeticCore.UniformSelection.HasSmallRelation3.height_pow5 hd] at h2
  rcases lt_or_gt_of_ne hM with hneg | hpos
  · rw [abs_of_neg hneg] at h1 h2
    refine ⟨-n, ?_, ?_, ?_, ?_⟩
    · nlinarith
    · have : 1 + -n * d ^ E = 1 + n * -d ^ E := by ring
      rw [this]; exact h1
    · have : 1 + -n * d ^ E = 1 + n * -d ^ E := by ring
      rw [this]; exact h2
    · rw [ArithmeticCore.UniformSelection.HasSmallRelation3.height_neg]; exact h3
  · rw [abs_of_pos hpos] at h1 h2
    exact ⟨n, by nlinarith, h1, h2, h3⟩
