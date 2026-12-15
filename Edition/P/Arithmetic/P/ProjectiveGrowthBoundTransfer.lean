/- Reading edition
Transfers an imported growth bound on k to the projective bound function using explicit
exponential estimates for its parameters.
-/

import P.Arithmetic.P.ProjectiveBoundFromSlopeGrowth
import P.Arithmetic.C.CoordinateApproximationTowerCutoff
import P.PrimeSelection.I.IntermediateScaleAndCutoffBoundsPart2

namespace ArithmeticCore.Flat
open E E.TowerArith ArithmeticCore.NumberFields.ExplicitAbc
open HasUniformCoordinateApproximation (below_absorb_offset)
open TowerConstants2 (imported_below_pow_of_le_two_pow)

theorem cubic_bound_le_two_pow_of_le_two_pow {x n : ℕ} (h₀ : 0 < n) (hn : n ≤ 2 ^ x) : projectiveExponent n ≤ 2 ^ (3 * x + 56) :=
  calc projectiveExponent n ≤ 2 ^ 14 * 2 ^ x * (2 ^ 21 * 2 ^ x) ^ 2 :=
        Nat.mul_le_mul (Nat.mul_le_mul (by norm_num) hn)
          (Nat.pow_le_pow_left ((PrimeBounds.growthExponent_le_linear h₀).trans (Nat.mul_le_mul_left _ hn)) 2)
    _ = _ := by ring

theorem projective_growth_imported_below {x n b k : ℕ} (hx : 20 ≤ x) (h₀ : 0 < n) (hn : n ≤ 2 ^ x) (a₁ : b ≤ 2 ^ (2 * x + 6))
    (hk : ImportedBelow 0 (2 * x + 100) 16 k) : ImportedBelow 0 (36 * x + 430) 0 (projectiveBound n b k) := by
  have c := @tower_bound_of_le_two_pow_twenty 0 (2 * x + 100) (by omega)
  have one : ∀ i, 1 ≤ 2 ^ i := fun _ => Nat.one_le_two_pow
  unfold projectiveBound amplifiedCoefficient comparisonCoefficient latticeRealizationSize
  have a₂ : (5 * b ^ 2) ^ 2 ≤ 2 ^ (8 * x + 30) :=
    calc _ = 25 * b ^ 4 := by ring
      _ ≤ 2 ^ 6 * (2 ^ (2 * x + 6)) ^ 4 := Nat.mul_le_mul (by norm_num) (Nat.pow_le_pow_left a₁ 4)
      _ = _ := by ring
  have e : (4 * b + 14) * ((2 * b + 3) * b * n) + 10 * (b + 2) ≤ 2 ^ (7 * x + 25) := by
    have h₁ := one (2 * x + 6)
    have h₂ : 2 ^ (2 * x + 6) ≤ 2 ^ (7 * x + 18) := Nat.pow_le_pow_right two_pos (by omega)
    have h₃ : (4 * b + 14) * ((2 * b + 3) * b * n) ≤ 90 * 2 ^ (7 * x + 18) :=
      calc _ ≤ 18 * 2 ^ (2 * x + 6) * (5 * 2 ^ (2 * x + 6) * 2 ^ (2 * x + 6) * 2 ^ x) :=
            Nat.mul_le_mul (by omega) (Nat.mul_le_mul (Nat.mul_le_mul (by omega) a₁) hn)
        _ = _ := by ring
    rw [show 2 ^ (7 * x + 25) = 128 * 2 ^ (7 * x + 18) by ring]
    omega
  have T : ImportedBelow 0 (9 * x + 145) 0 (AbcCriteria.amplificationFactor b b n k) :=
    below_absorb_offset (imported_below_pow_of_le_two_pow ((((c 2).mul hk).add (c 2)).mono (c' := 20) (by decide)) e) (by omega)
  generalize AbcCriteria.amplificationFactor b b n k = R at T
  have c₁ := @tower_bound_of_le_two_pow_twenty 0 (9 * x + 145) (by omega)
  have h2 : ImportedBelow 0 (x + 4) 0 (2 * (5 * b ^ 2) ^ 2) := by
    refine le_trans (show _ ≤ 2 ^ (8 * x + 30 + 1) by rw [pow_succ 2]; omega) (Nat.pow_le_pow_right two_pos ?_)
    have : x < 2 ^ x := Nat.lt_two_pow_self
    change _ ≤ 2 ^ (x + 4)
    rw [pow_add]
    omega
  have D := HasUniformCoordinateApproximation.comparison_constant_below (y := 9 * x + 145 + 6) (by omega) a₂ (by omega)
    (below_absorb_offset (imported_below_pow_of_le_two_pow h2 a₂) (by omega))
    (((c₁ 20).mul (T.pow 4)).mono (c' := 6) (by decide)).absorb_shift
  have m := ((below_absorb_offset (((c₁ 2).mul T).mono (c' := 2) (by decide)) (by omega)).mul D).mono (c' := 2) (by decide)
  have Q := ((below_absorb_offset (c₁ 200) (by omega)).mul (m.pow 3)).mono (c' := 7) (by decide)
  have M := below_absorb_offset (imported_below_pow_of_le_two_pow Q (cubic_bound_le_two_pow_of_le_two_pow h₀ hn))
      (show _ ≤ 36 * x + 420 by omega)
  have u := @tower_bound_of_le_two_pow_twenty 0 (36 * x + 420) (by omega) 1
  exact below_absorb_offset (((M.add u).mul (below_absorb_offset T (by omega))).mono (c' := 10) (by decide)) (by omega)

end ArithmeticCore.Flat
