/- Reading edition
Proves the instance size bounds, namely that iterated degree bounds are monotone and
dominate the start, the isolated point factor is monotone, and n+3 is at most the expanded
system size.
-/

import P.Arithmetic.Q.QuantitativeDescentStatementsPart2

namespace ArithmeticCore.WeightedCopyFamily.QuantitativeMatrixDescent
open ArithmeticCore.WeightedCopyFamily

private theorem le_tag_coord_map (e : ℕ → ℕ) (n : ℕ) : n ≤ tagCoordMap e n := by
  unfold tagCoordMap
  omega

private theorem iterated_tag_coord_map_le_succ (e : ℕ → ℕ) (U j : ℕ) : iteratedTagCoordMap e U j ≤ iteratedTagCoordMap e U (j + 1) := by
  unfold iteratedTagCoordMap
  rw [Function.iterate_succ_apply']
  exact le_tag_coord_map e _

private theorem local_constant_log_sum_monotone (e : ℕ → ℕ) (U : ℕ) : Monotone (iteratedTagCoordMap e U) :=
  monotone_nat_of_le_succ (iterated_tag_coord_map_le_succ e U)

private theorem le_iterated_tag_coord_map (e : ℕ → ℕ) (U j : ℕ) : U ≤ iteratedTagCoordMap e U j := by
  have h := local_constant_log_sum_monotone e U (Nat.zero_le j)
  simpa [iteratedTagCoordMap] using h

private theorem isolated_point_height_factor_mono {a b : ℕ} (h : a ≤ b) : isolatedPointHeightFactor a ≤ isolatedPointHeightFactor b := by
  unfold isolatedPointHeightFactor
  calc (a + 2) ^ (2 * (a + 2) ^ 2) ≤ (b + 2) ^ (2 * (a + 2) ^ 2) := Nat.pow_le_pow_left (by omega) _
    _ ≤ (b + 2) ^ (2 * (b + 2) ^ 2) :=
        Nat.pow_le_pow_right (by omega) (Nat.mul_le_mul_left 2 (Nat.pow_le_pow_left (by omega) 2))

private theorem iterated_bound_le_lift (e : ℕ → ℕ) (B : ℕ → ℕ → ℕ) (n d j : ℕ) (hj : j ≤ expandedSystemSize n) :
    B (iteratedTagCoordMap e (expandedSystemSize n) j) d ≤ lift e B n d := by
  unfold lift maxIteratedBound
  exact Finset.le_sup (f := fun j => B (iteratedTagCoordMap e (expandedSystemSize n) j) d) (Finset.mem_range.2 (by omega))

private theorem add_three_le_expanded_system_size (n : ℕ) : n + 3 ≤ expandedSystemSize n := by
  unfold expandedSystemSize
  omega

theorem descent_bound_properties : universalRelation2 :=
  ⟨le_iterated_tag_coord_map, fun e U _ _ h => local_constant_log_sum_monotone e U h, fun _ _ h => isolated_point_height_factor_mono h, iterated_bound_le_lift,
    add_three_le_expanded_system_size⟩

end ArithmeticCore.WeightedCopyFamily.QuantitativeMatrixDescent
