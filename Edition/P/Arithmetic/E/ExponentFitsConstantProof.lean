/- Reading edition
Bounds the degree constants by powers of n + 2 and combines these estimates to show the
minor exponent and logarithmic constant fit under the final height constant.
-/

import P.Arithmetic.N.NormalizedHeightBoundSteps

namespace ArithmeticCore.WeightedCopyFamily.IsolatedPointHeightBound

private theorem degree_bound_le_pow {r n : ℕ} (h : r + 1 ≤ n) : degreeBound13 r n ≤ (n + 2) ^ (2 * n) := by
  unfold degreeBound13
  have hb : (r + 1) * n ≤ (n + 2) ^ 2 := by nlinarith
  calc ((r + 1) * n) ^ r ≤ ((n + 2) ^ 2) ^ r := Nat.pow_le_pow_left hb r
    _ ≤ ((n + 2) ^ 2) ^ n := Nat.pow_le_pow_right (by positivity) (by omega)
    _ = (n + 2) ^ (2 * n) := by rw [← pow_mul]

private theorem degree_bound_succ_le_pow {r n : ℕ} (h : r + 1 ≤ n) : rowDegreeBound r n + 1 ≤ (n + 2) ^ (2 * n + 3) := by
  unfold rowDegreeBound
  have hb : (r + 1) * n ≤ (n + 2) ^ 2 := by nlinarith
  have hX : 1 ≤ (n + 2) ^ (2 * n + 2) := Nat.one_le_pow _ _ (by omega)
  calc (r + 1) * n * degreeBound13 r n + 1 ≤ (n + 2) ^ 2 * (n + 2) ^ (2 * n) + 1 := by
        gcongr
        exact degree_bound_le_pow h
    _ = (n + 2) ^ (2 * n + 2) + 1 := by rw [← pow_add]; ring_nf
    _ ≤ (n + 2) ^ (2 * n + 2) * (n + 2) := by nlinarith
    _ = (n + 2) ^ (2 * n + 3) := by rw [← pow_succ]

private theorem row_support_count_le_pow {r n : ℕ} (h : r + 1 ≤ n) : minorSizeBound r n ≤ (n + 2) ^ ((2 * n + 3) * n) := by
  unfold minorSizeBound
  calc (rowDegreeBound r n + 1) ^ r ≤ ((n + 2) ^ (2 * n + 3)) ^ r := Nat.pow_le_pow_left (degree_bound_succ_le_pow h) r
    _ ≤ ((n + 2) ^ (2 * n + 3)) ^ n := Nat.pow_le_pow_right (by positivity) (by omega)
    _ = (n + 2) ^ ((2 * n + 3) * n) := by rw [← pow_mul]

theorem exponent_fits_height_constant_holds : ExponentFitsHeightConstant := by
  intro n r _ h
  have hD := degree_bound_le_pow h
  have hM := degree_bound_succ_le_pow h
  have hR := row_support_count_le_pow h
  have hr : r ≤ n + 2 := by omega
  have hn : n ≤ n + 2 := by omega
  have hN : 1 ≤ n + 2 := by omega
  unfold isolatedPointHeightFactor
  constructor
  · unfold minorExponent
    calc r * (n * r * degreeBound13 r n * minorSizeBound r n)
        ≤ (n + 2) * ((n + 2) * (n + 2) * (n + 2) ^ (2 * n) * (n + 2) ^ ((2 * n + 3) * n)) := by
          gcongr
      _ = (n + 2) ^ ((2 * n + 3) * n + 2 * n + 3) := by ring
      _ ≤ (n + 2) ^ (2 * (n + 2) ^ 2) := Nat.pow_le_pow_right hN (by nlinarith)
  · have h2 : 2 * n * (n + 1) ≤ (n + 2) ^ 3 :=
      calc 2 * n * (n + 1) ≤ (n + 2) * (n + 2) * (n + 2) := by nlinarith
        _ = (n + 2) ^ 3 := by ring
    have hX : 1 ≤ (n + 2) ^ ((2 * n + 3) * n + 2 * n + 4) := Nat.one_le_pow _ _ (by omega)
    have hT1 : minorSizeBound r n * (r * (rowDegreeBound r n + 1)) ≤ (n + 2) ^ ((2 * n + 3) * n + 2 * n + 4) :=
      calc minorSizeBound r n * (r * (rowDegreeBound r n + 1))
          ≤ (n + 2) ^ ((2 * n + 3) * n) * ((n + 2) * (n + 2) ^ (2 * n + 3)) := by gcongr
        _ = (n + 2) ^ ((2 * n + 3) * n + 2 * n + 4) := by ring
    have hUpperBound : r * degreeBound13 r n * minorSizeBound r n * (2 * n * (n + 1)) ≤
        (n + 2) ^ ((2 * n + 3) * n + 2 * n + 4) :=
      calc r * degreeBound13 r n * minorSizeBound r n * (2 * n * (n + 1))
          ≤ (n + 2) * (n + 2) ^ (2 * n) * (n + 2) ^ ((2 * n + 3) * n) * (n + 2) ^ 3 := by gcongr
        _ = (n + 2) ^ ((2 * n + 3) * n + 2 * n + 4) := by ring
    calc r * (minorSizeBound r n * (r * (rowDegreeBound r n + 1)) + r * degreeBound13 r n * minorSizeBound r n * (2 * n * (n + 1)) + 1)
        ≤ (n + 2) * ((n + 2) * (n + 2) ^ ((2 * n + 3) * n + 2 * n + 4)) := by
          gcongr
          nlinarith
      _ = (n + 2) ^ ((2 * n + 3) * n + 2 * n + 6) := by ring
      _ ≤ (n + 2) ^ (2 * (n + 2) ^ 2) := Nat.pow_le_pow_right hN (by nlinarith)

end ArithmeticCore.WeightedCopyFamily.IsolatedPointHeightBound
