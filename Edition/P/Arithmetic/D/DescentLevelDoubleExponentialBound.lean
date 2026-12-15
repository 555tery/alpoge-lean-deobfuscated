/- Reading edition
Proves by induction on the step count that descent levels stay below doubly exponential
bounds 2^(2^(L+c)), using monotone threshold estimates and a product lemma for doubly
exponential quantities.
-/

import P.Arithmetic.R.RecursiveTangentDescentHeightBounds

namespace ArithmeticCore.FixedDegree2

private theorem double_exp_mono3 {a b : ℕ} (h : a ≤ b) : 2 ^ 2 ^ a ≤ 2 ^ 2 ^ b :=
  Nat.pow_le_pow_right (by norm_num) (Nat.pow_le_pow_right (by norm_num) h)

private theorem recursiveHeightThreshold_mono (d n : ℕ) {L L' : ℕ} (h : L ≤ L') :
    descentBound2 d n L ≤ descentBound2 d n L' := by
  unfold descentBound2 mainScaleExponent
  exact Nat.mul_le_mul_left _ (by omega)

private theorem lt_recursive_height_threshold (d n L : ℕ) : L < descentBound2 d n L := by
  unfold descentBound2 mainScaleExponent
  calc L < L + 8 * (d + 3) + 1 := by omega
    _ ≤ _ := Nat.le_mul_of_pos_left _ (by positivity)

private theorem level_pow_le_double_exp (hDescentGrowth : DescentLevelGrowthBound) (d L : ℕ) :
    (descentProjectiveBound d L + 1) ^ (d + 1) ≤ 2 ^ 2 ^ (L + descentLevelIncrement d) :=
  ((Nat.pow_le_pow_left (by omega) _).trans
    (Nat.pow_le_pow_right (by omega) (by omega))).trans (hDescentGrowth d L)

private theorem initial_level_le_double_exp (baseBound12 : ProjectiveBoundMonotone) (hDescentGrowth : DescentLevelGrowthBound) (n d L : ℕ) :
    recursiveHeightFactor d n 0 L ≤ 2 ^ 2 ^ (L + descentLevelIncrement d) := by
  have h : recursiveHeightFactor d n 0 L ≤ descentProjectiveBound d L := by
    rw [recursiveHeightFactor]
    exact baseBound12 d _ _ (double_exp_mono3 (Nat.le_add_right L (8 * (d + 3))))
  calc recursiveHeightFactor d n 0 L ≤ descentProjectiveBound d L + 2 := by omega
    _ ≤ (descentProjectiveBound d L + 2) ^ (d + 3) := Nat.le_self_pow (by omega) _
    _ ≤ _ := hDescentGrowth d L

private theorem mul_le_of_forall_lt2 {a b c A s : ℕ} (ha : a ≤ 2 ^ 2 ^ A) (hb : b ≤ 2 ^ 2 ^ A)
    (hc : c ≤ 2 ^ 2 ^ (A + s + 2)) : a * b * c ≤ 2 ^ 2 ^ (A + (s + 1) + 2) := by
  have hSumAux : 2 ^ A + 2 ^ A ≤ 2 ^ (A + s + 2) := by
    rw [← two_mul, ← pow_succ']
    exact Nat.pow_le_pow_right (by norm_num) (by omega)
  have hTop : 2 ^ (A + (s + 1) + 2) = 2 ^ (A + s + 2) + 2 ^ (A + s + 2) := by
    rw [show A + (s + 1) + 2 = A + s + 2 + 1 by omega, pow_succ]
    ring
  calc a * b * c ≤ 2 ^ 2 ^ A * 2 ^ 2 ^ A * 2 ^ 2 ^ (A + s + 2) :=
        Nat.mul_le_mul (Nat.mul_le_mul ha hb) hc
    _ = 2 ^ (2 ^ A + 2 ^ A + 2 ^ (A + s + 2)) := by rw [← pow_add, ← pow_add]
    _ ≤ _ := Nat.pow_le_pow_right (by norm_num) (by omega)

theorem descent_level_double_exp_bound : HeightFactorBoundFromGrowth := by
  intro baseBound12 hDescentGrowth d n s
  induction s with
  | zero =>
    intro L
    have h := lt_recursive_height_threshold d n (L + (0 + 1) * descentLevelIncrement d)
    exact (initial_level_le_double_exp baseBound12 hDescentGrowth n d L).trans (double_exp_mono3 (by omega))
  | succ s ih =>
    intro L
    have hAddStep : L + descentLevelIncrement d + (s + 1) * descentLevelIncrement d = L + (s + 1 + 1) * descentLevelIncrement d := by
      ring
    have hIH4 := ih (L + descentLevelIncrement d)
    rw [hAddStep] at hIH4
    have hLAux3 : L + descentLevelIncrement d ≤ L + (s + 1 + 1) * descentLevelIncrement d := by nlinarith
    have hAuxBound17 := lt_recursive_height_threshold d n (L + (s + 1 + 1) * descentLevelIncrement d)
    rw [recursiveHeightFactor]
    exact mul_le_of_forall_lt2 (double_exp_mono3 (recursiveHeightThreshold_mono d n (by omega)))
      ((level_pow_le_double_exp hDescentGrowth d L).trans (double_exp_mono3 (by omega))) hIH4

end ArithmeticCore.FixedDegree2
