/- Reading edition
Bounds a combined polynomial and exponential coefficient by a factorial tower and controls
the corresponding height expression by that coefficient times H + 1.
-/

import Mathlib
set_option autoImplicit false

namespace CanonicalHeights2.P.AsympMonotone

theorem degree_expression_le_tower_factorial {N β x : ℕ} (hXLarge6 : 65536 ≤ x) (h : N + β ≤ x) : N * N * ((N ^ 4 + 1) * (N ^ 4 + 5)) + N ^ β * (N ^ β * (N ^ β + β)) ≤ (x ^ x ^ x ^ x ^ x).factorial := by
  have p : ∀ {a b : ℕ}, a ≤ b → x ^ a ≤ x ^ b := Nat.pow_le_pow_right (by omega)
  have q : ∀ {a : ℕ}, 0 < a → x ≤ x ^ a := fun h => Nat.le_self_pow h.ne' x
  have one_le_y : N ^ 4 ≤ x ^ x := (Nat.pow_le_pow_left (by omega) _).trans (p (by omega))
  have y2 : N ^ β ≤ x ^ x := (Nat.pow_le_pow_left (by omega) _).trans (p (by omega))
  have hCubeAux := q (show 0 < x by omega)
  have hTripleLeQuadruple : (x ^ x) ^ 5 ≤ x ^ x ^ x ^ x ^ x := by
    rw [← pow_mul]
    exact p (((Nat.mul_le_mul_left x (by omega)).trans_eq (sq x).symm).trans (p (le_trans (by omega) (q (by omega)))))
  refine le_trans ?_ (hTripleLeQuadruple.trans (Nat.self_le_factorial _))
  generalize x ^ x = y at *
  calc _ ≤ y * y * (2 * y * (2 * y)) + y * (y * (y * y)) := by gcongr <;> first | omega | nlinarith
    _ = y ^ 4 * 5 := by ring
    _ ≤ y ^ 4 * y := Nat.mul_le_mul_left _ (by omega)

theorem ratio_scalar_descends {N β : ℕ} {H : ℝ} (H0 : 0 ≤ H) : (N * N : ℕ) * ((N ^ 4 + 1 : ℕ) * (4 * H + (N ^ 4 + 1 : ℕ))) + (N ^ β : ℕ) * ((N ^ β : ℕ) * (β * H + (N ^ β : ℕ))) ≤
    (N * N * ((N ^ 4 + 1) * (N ^ 4 + 5)) + N ^ β * (N ^ β * (N ^ β + β)) : ℕ) * (H + 1) := by
  generalize N * N = a, N ^ 4 = u, N ^ β = v
  push_cast
  linarith [show 0 ≤ (a : ℝ) * ((u + 1) * ((u + 1) * H + 4)) by positivity, show 0 ≤ (v : ℝ) * (v * (v * H + β)) by positivity]

end CanonicalHeights2.P.AsympMonotone
