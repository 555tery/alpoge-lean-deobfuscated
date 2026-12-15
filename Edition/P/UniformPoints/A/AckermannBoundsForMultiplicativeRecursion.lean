/- Reading edition
Bounds a multiplicatively defined sequence with controlled growth factors and initial
value one by an explicit expression involving the ninth Ackermann function.
-/

import P.UniformPoints.I.IteratedAckermannBounds
set_option autoImplicit false

namespace UniformPoints2.AckermannRecursionBounds.W
open UniformPoints2.W

theorem exponent_arith_bound {f : ℕ → ℕ → ℕ} (fb : ∀ n m, f n m ≤ E (100 ^ 8) (n + m)) {M : ℕ →
    ℕ} (HasBoundedModelData : ∀ n, M (n + 1) = f n (M n) * M n) (n : ℕ) :
    n + 1 + M (n + 1) ≤ ackIterate 7 (100 ^ 8 + 3) (n + M n) := by
  have h1 : Control 7 (100 ^ 8) (n + M n) (f n (M n)) := fb n (M n)
  have h2 : Control 7 (100 ^ 8) (n + M n) (M n) := Control.pairSub (Nat.le_add_left _ _)
  have h3 : Control 7 (100 ^ 8 + 1) (n + M n) n := Control.pairSub (Nat.le_add_right _ _)
  have h4 : Control 7 (100 ^ 8 + 1 + 1 + 1) (n + M n) (n + f n (M n) * M n + 1) :=
      Control.succ_of_scale_by_q (Control.add h3 (Control.mul h1 h2))
  calc n + 1 + M (n + 1) = n + f n (M n) * M n + 1 := by rw [HasBoundedModelData]; ring
    _ ≤ ackIterate 7 (100 ^ 8 + 1 + 1 + 1) (n + M n) := h4
    _ ≤ ackIterate 7 (100 ^ 8 + 3) (n + M n) := ack_iterate_mono le_rfl (by norm_num) le_rfl

theorem large_constant_le_ack_eight_one : 100 ^ 8 + 12 ≤ ack 8 1 := by
  have e : ack 8 1 = ack 7 (ack 8 0) := ack_succ_succ 7 0
  have h0 : 250 ≤ ack 8 0 := (hundred_le_lam (k := 8) (x := 0) (by norm_num)).2
  rw [e]
  calc 100 ^ 8 + 12 ≤ 252 ^ 252 := by norm_num
    _ ≤ (ack 8 0 + 2) ^ (ack 8 0 + 2) := (Nat.pow_le_pow_left (by omega) 252).trans (Nat.pow_le_pow_right (by omega) (by omega))
    _ ≤ ack 7 (ack 8 0) := (hundred_le_lam (k := 7) (by norm_num)).1

theorem ack_iterate_le_ack_of_mul_recurrence {f : ℕ → ℕ → ℕ} (fb : ∀ n m, f n m ≤ E (100 ^ 8) (n + m)) {M : ℕ →
    ℕ} (M0 : M 0 = 1) (HasBoundedModelData : ∀ n, M (n + 1) = f n (M n) * M n) :
    ∀ n, ackIterate 7 8 (n + 1 + M (n + 1)) ≤ ack 9 (n + 1) := by
  intro n
  induction n with
  | zero =>
    have s := exponent_arith_bound fb HasBoundedModelData 0
    rw [M0] at s
    have e1 : ack 9 (0 + 1) = ack 8 (ack 9 0) := ack_succ_succ 8 0
    have e0 : ack 9 0 = ack 8 1 := ack_succ_zero 8
    calc ackIterate 7 8 (0 + 1 + M (0 + 1)) ≤ ackIterate 7 8 (ackIterate 7 (100 ^ 8 + 3) (0 + 1)) := ack_iterate_mono le_rfl le_rfl s
      _ = ackIterate 7 (8 + (100 ^ 8 + 3)) (0 + 1) := ack_iterate_add
      _ ≤ ack 8 (8 + (100 ^ 8 + 3) + (0 + 1)) := ack_iterate_le_ack_succ
      _ ≤ ack 8 (ack 8 1) := ack_mono_right 8 (by linarith [large_constant_le_ack_eight_one])
      _ = ack 9 (0 + 1) := by rw [e1, e0]
  | succ n ih =>
    have s := exponent_arith_bound fb HasBoundedModelData (n + 1)
    have t : Control 7 (0 + 1 + 1) (n + 1 + M (n + 1)) (100 ^ 8) := Control.pow (Control.discriminant_estimates_le_bound (j :=
        0)) (Control.discriminant_estimates_le_bound (j := 0))
    have u : Control 7 (0 + 1 + 1 + 1 + 1) (n + 1 + M (n + 1)) (100 ^ 8 + (n + 1 + M (n + 1)) + 11) :=
      Control.add (Control.add t (Control.pairSub le_rfl)) (Control.discriminant_estimates_le_bound (j := 0 + 1 + 1))
    have hx : 8 + (100 ^ 8 + 3) + (n + 1 + M (n + 1)) ≤ ackIterate 7 8 (n + 1 + M (n + 1)) := by
      calc 8 + (100 ^ 8 + 3) + (n + 1 + M (n + 1)) = 100 ^ 8 + (n + 1 + M (n + 1)) + 11 := by ring
        _ ≤ ackIterate 7 8 (n + 1 + M (n + 1)) := Control.mono u (by norm_num)
    have e : ack 9 (n + 1 + 1) = ack 8 (ack 9 (n + 1)) := ack_succ_succ 8 (n + 1)
    calc ackIterate 7 8 (n + 1 + 1 + M (n + 1 + 1)) ≤ ackIterate 7 8 (ackIterate 7 (100 ^ 8 + 3) (n + 1 + M (n + 1))) :=
        ack_iterate_mono le_rfl le_rfl s
      _ = ackIterate 7 (8 + (100 ^ 8 + 3)) (n + 1 + M (n + 1)) := ack_iterate_add
      _ ≤ ack 8 (8 + (100 ^ 8 + 3) + (n + 1 + M (n + 1))) := ack_iterate_le_ack_succ
      _ ≤ ack 8 (ack 9 (n + 1)) := ack_mono_right 8 (le_trans hx ih)
      _ = ack 9 (n + 1 + 1) := e.symm

theorem rowSchedule {f : ℕ → ℕ → ℕ} (fb : ∀ n m, f n m ≤ E (100 ^ 8) (n + m)) {M : ℕ → ℕ} (M0 : M 0 =
    1) (HasBoundedModelData : ∀ n, M (n + 1) = f n (M n) * M n) (n : ℕ) :
    (n + 2) * (M (n + 1) + 1) ^ 2 ≤ ack 9 (n + 1) := by
  have a : Control 7 (0 + 1 + 1) (n + 1 + M (n + 1)) (n + 1 + 1) := Control.mono (Control.succ_of_scale_by_q (j :=
      0) (Control.pairSub (Nat.le_add_right _ _))) (by norm_num)
  have b : Control 7 (0 + 1) (n + 1 + M (n + 1)) (M (n + 1) + 1) := Control.succ_of_scale_by_q (j :=
      0) (Control.pairSub (Nat.le_add_left _ _))
  have h : Control 7 (0 + 1 + 1 + 1) (n + 1 + M (n + 1)) ((n + 1 + 1) * ((M (n + 1) + 1) * (M (n + 1) + 1))) :=
      Control.mul a (Control.mul b b)
  calc (n + 2) * (M (n + 1) + 1) ^ 2 = (n + 1 + 1) * ((M (n + 1) + 1) * (M (n + 1) + 1)) := by ring
    _ ≤ ackIterate 7 (0 + 1 + 1 + 1) (n + 1 + M (n + 1)) := h
    _ ≤ ackIterate 7 8 (n + 1 + M (n + 1)) := ack_iterate_mono le_rfl (by norm_num) le_rfl
    _ ≤ ack 9 (n + 1) := ack_iterate_le_ack_of_mul_recurrence fb M0 HasBoundedModelData n
end UniformPoints2.AckermannRecursionBounds.W
