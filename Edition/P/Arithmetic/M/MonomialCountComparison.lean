/- Reading edition
Proves the elimination matrix has fewer rows than columns by comparing powers of the row
and column degree bounds when n ≥ 1.
-/

import P.Arithmetic.N.NormalizedHeightBoundSteps

namespace ArithmeticCore.WeightedCopyFamily.IsolatedPointHeightBound

namespace MonomialCountInequality

theorem row_degree_succ_le_mul (r n : ℕ) (hn : 1 ≤ n) :
    rowDegreeBound r n + 1 ≤ (r + 1) * n * (degreeBound13 r n + 1) := by
  have hk : 1 ≤ (r + 1) * n := Nat.one_le_iff_ne_zero.mpr (Nat.mul_ne_zero (Nat.succ_ne_zero r) (by omega))
  unfold rowDegreeBound
  rw [Nat.mul_add, Nat.mul_one]
  omega

theorem row_count_pow_le (r n : ℕ) (hn : 1 ≤ n) :
    (rowDegreeBound r n + 1) ^ r ≤ degreeBound13 r n * (degreeBound13 r n + 1) ^ r := by
  calc (rowDegreeBound r n + 1) ^ r ≤ ((r + 1) * n * (degreeBound13 r n + 1)) ^ r :=
        Nat.pow_le_pow_left (row_degree_succ_le_mul r n hn) r
    _ = degreeBound13 r n * (degreeBound13 r n + 1) ^ r := by rw [mul_pow]; rfl

end MonomialCountInequality

theorem matrix_index_card_bound : MonomialCountInequality := by
  intro r n hn
  simp only [Fintype.card_prod, Fintype.card_fun, Fintype.card_fin]
  calc (rowDegreeBound r n + 1) ^ r ≤ degreeBound13 r n * (degreeBound13 r n + 1) ^ r :=
        MonomialCountInequality.row_count_pow_le r n hn
    _ < (degreeBound13 r n + 1) * (degreeBound13 r n + 1) ^ r :=
        Nat.mul_lt_mul_of_pos_right (Nat.lt_succ_self _) (pow_pos (Nat.succ_pos _) r)
    _ = (degreeBound13 r n + 1) ^ r * (degreeBound13 r n + 1) := Nat.mul_comm _ _

end ArithmeticCore.WeightedCopyFamily.IsolatedPointHeightBound
