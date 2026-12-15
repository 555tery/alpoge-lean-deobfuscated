/- Reading edition
Proves monotonicity, linear lower bounds, scalar multiplication and combined weighted
inequalities for the height recursion function under its standard structural hypotheses.
-/

import P.Arithmetic.M.MinorBoundQuotientStatements

namespace ArithmeticCore.PointBounds2.SpecialisedTowerEstimates
open ArithmeticCore.NumberFields ArithmeticCore.NumberFields.Constants2

private theorem heightRecursion_mono (hSLLe : heightScaleProperties) (F : Type) [Field F] [NumberField F] {B B' : ℕ}
    (h : B ≤ B') : parameterBound4 B F ≤ parameterBound4 B' F := by
  obtain ⟨-, hL⟩ := hSLLe F
  obtain ⟨h1, hB, hm⟩ := hL B
  obtain ⟨-, hB', -⟩ := hL B'
  rw [hB, hB']
  exact mul_le_mul (by exact_mod_cast h) (hm B' h) (by linarith) (Nat.cast_nonneg _)

private theorem natCast_le_heightRecursion (hSLLe : heightScaleProperties) (F : Type) [Field F] [NumberField F] (B : ℕ) :
    (B : ℝ) ≤ parameterBound4 B F := by
  obtain ⟨-, hL⟩ := hSLLe F
  obtain ⟨h1, hB, -⟩ := hL B
  rw [hB]
  exact le_mul_of_one_le_right (Nat.cast_nonneg _) h1

private theorem mul_heightRecursion_le (hSLLe : heightScaleProperties) (F : Type) [Field F] [NumberField F] (B c : ℕ) :
    (c : ℝ) * parameterBound4 B F ≤ parameterBound4 (c * B) F := by
  obtain ⟨-, hL⟩ := hSLLe F
  obtain ⟨-, hB, hm⟩ := hL B
  obtain ⟨-, hLEq, -⟩ := hL (c * B)
  rw [hB, hLEq, ← mul_assoc]
  push_cast
  rcases Nat.eq_zero_or_pos c with hc | hc
  · subst hc
    simp
  · exact mul_le_mul_of_nonneg_left (hm _ (Nat.le_mul_of_pos_left B hc)) (by positivity)

theorem weighted_heightRecursion_le (hSLLe : heightScaleProperties) (F : Type) [Field F] [NumberField F] {m R a b : ℕ}
    (h : 2 * (m * a + (m + 2) * R) ≤ b) : (m : ℝ) * parameterBound4 a F + (m + 2) * R ≤ parameterBound4 b F := by
  set s := m * a + (m + 2) * R
  have h1 : (m : ℝ) * parameterBound4 a F ≤ parameterBound4 s F :=
    (mul_heightRecursion_le hSLLe F a m).trans (heightRecursion_mono hSLLe F (Nat.le_add_right _ _))
  have h2 : ((m : ℝ) + 2) * R ≤ parameterBound4 s F := by
    have := natCast_le_heightRecursion hSLLe F ((m + 2) * R)
    push_cast at this
    exact this.trans (heightRecursion_mono hSLLe F (Nat.le_add_left _ (m * a)))
  have h3 : ((2 : ℕ) : ℝ) * parameterBound4 s F ≤ parameterBound4 b F :=
    (mul_heightRecursion_le hSLLe F s 2).trans (heightRecursion_mono hSLLe F h)
  push_cast at h3
  linarith

theorem auxiliary_bound_nonneg (hSLLe : heightScaleProperties) (F : Type) [Field F] [NumberField F] (B : ℕ) : 0 ≤ parameterBound4 B F :=
  (Nat.cast_nonneg B).trans (natCast_le_heightRecursion hSLLe F B)

end ArithmeticCore.PointBounds2.SpecialisedTowerEstimates
