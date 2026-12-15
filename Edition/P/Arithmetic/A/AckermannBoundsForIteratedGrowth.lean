/- Reading edition
Bounds exponential towers and repeated growth amplification by Ackermann iterates, then
derives an Ackermann estimate for iterated lifts of suitable growth functions.
-/

import P.Vojta.G.GrowthIterationAndJumpClosure
import P.Vojta.E.EffectiveTangentAndRadicalBoundTargets

namespace ArithmeticCore.AckermannEstimates
open StatementData ArithmeticCore.V.Vojta ArithmeticCore.V.AtlasAssembly

theorem iterate_ack_le_ack_succ (m n b : ℕ) : (ack m)^[n] b ≤ ack (m + 1) (n + b) := by
  induction n with
  | zero => simpa using (lt_ack_right _ _).le
  | succ n ih =>
    rw [Function.iterate_succ_apply', Nat.add_right_comm, ack_succ_succ]
    exact ack_mono_right m ih

theorem eight_mul_two_pow_le_ack_add_three {m : ℕ} (hm : 3 ≤ m) (x : ℕ) : 8 * 2 ^ x ≤ ack m x + 3 := by
  have h := ack_mono_left x hm
  have h₀ : 0 < 2 ^ x := Nat.two_pow_pos x
  simp only [ack_three, pow_add] at h
  omega

theorem jump_le_iterate_ack_succ {G : ℕ → ℕ} {m : ℕ} (hm : 4 ≤ m) (hG : ∀ b, G b ≤ (ack m)^[5] b) (b : ℕ) :
    jump2 G b ≤ (ack (m + 1))^[5] b := by
  have iter : ∀ n, G^[n] b ≤ ack (m + 1) (5 * n + b) := fun n => by
    refine le_trans (((ack_mono_right m).iterate 5).le_iterate_of_le hG n b) ?_
    rw [← Function.iterate_mul]
    exact iterate_ack_le_ack_succ m _ b
  have mono := ack_mono_right (m + 1)
  have h₁ : b + 6 ≤ ack (m + 1) b := by have := add_add_one_le_ack (m + 1) b; omega
  have h₂ : 5 * 99 + b ≤ ack (m + 1) (ack (m + 1) b) := by
    have h₃ := eight_mul_two_pow_le_ack_add_three (m := m + 1) (by omega) (b + 6)
    have h₄ : b < 2 ^ b := Nat.lt_two_pow_self
    have h₅ := mono h₁
    rw [pow_add] at h₃
    omega
  have h₆ := (iter 99).trans (mono h₂)
  have h₇ : b ≤ ack (m + 1) (ack (m + 1) (ack (m + 1) b)) :=
    le_trans (by omega) (lt_ack_right (m + 1) (ack (m + 1) (ack (m + 1) b))).le
  refine (iter _).trans (mono ?_)
  change _ ≤ ack (m + 1) (ack (m + 1) (ack (m + 1) (ack (m + 1) b)))
  generalize ack (m + 1) (ack (m + 1) (ack (m + 1) b)) = M at h₆ h₇ ⊢
  have h₈ := eight_mul_two_pow_le_ack_add_three (m := m + 1) (by omega) M
  have h₉ : M < 2 ^ M := Nat.lt_two_pow_self
  omega

theorem iterate_jump_le_iterate_ack {G : ℕ → ℕ} (hG : ∀ b, G b ≤ (ack 4)^[5] b) (i b : ℕ) : jump2^[i] G b ≤ (ack (4 + i))^[5] b := by
  induction i generalizing b with
  | zero => exact hG b
  | succ i ih =>
    rw [Function.iterate_succ_apply']
    exact jump_le_iterate_ack_succ (by omega) ih b

theorem tower_le_ack_four (h y : ℕ) : expTower h y ≤ ack 4 (h + y) := by
  refine le_trans ?_ (iterate_ack_le_ack_succ 3 h y)
  induction h with
  | zero => exact le_rfl
  | succ h ih =>
    rw [Function.iterate_succ_apply', expTower]
    have h₁ := eight_mul_two_pow_le_ack_add_three le_rfl (expTower h y)
    have h₂ := ack_mono_right 3 ih
    have h₃ := Nat.two_pow_pos (expTower h y)
    omega

theorem tower_monotone4 (h : ℕ) : Monotone (expTower h) := fun x y hxy => by
  induction h with
  | zero => exact hxy
  | succ h ih => exact Nat.pow_le_pow_right two_pos ih

theorem le_tower (h x : ℕ) : x ≤ expTower h x := by
  induction h with
  | zero => exact le_rfl
  | succ h ih => exact ih.trans Nat.lt_two_pow_self.le

theorem tower_cubic_is_growth_function {h c : ℕ} (hh : 0 < h) (hc : 4 ≤ c) : Good fun g => expTower h (c * (g + 1) ^ 3) := by
  obtain ⟨h, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hh.ne'
  refine ⟨fun a b hab => tower_monotone4 _ (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by omega) 3)), fun b => ?_⟩
  have h₁ : (b + 2) * (b + 2) ≤ c * (b + 1) ^ 3 :=
    le_trans (by nlinarith [Nat.zero_le (b ^ 3), Nat.zero_le (b ^ 2)]) (Nat.mul_le_mul_right _ hc)
  calc (b + 2) ^ (b + 2) ≤ (2 ^ (b + 2)) ^ (b + 2) := Nat.pow_le_pow_left Nat.lt_two_pow_self.le _
    _ = 2 ^ ((b + 2) * (b + 2)) := (pow_mul _ _ _).symm
    _ ≤ 2 ^ expTower h (c * (b + 1) ^ 3) := Nat.pow_le_pow_right two_pos (h₁.trans (le_tower _ _))

theorem tower_cubic_le_five_iterates {A : ℕ → ℕ} (mono : Monotone A) (exp : ∀ x, 8 * 2 ^ x ≤ A x + 3) {h c : ℕ}
    (hA : ∀ y, expTower h y ≤ A (h + y)) (hh : h ≤ 5) (hc : c ≤ 2 ^ 27) (g : ℕ) :
    expTower h (c * (g + 1) ^ 3) ≤ A^[5] g := by
  have lin : ∀ x, 8 * x + 5 ≤ A x := fun x => by
    have := exp x
    have : x < 2 ^ x := Nat.lt_two_pow_self
    omega
  have h₁ : c * (g + 1) ^ 3 ≤ 2 ^ (27 + (g + 1) * 3) := by
    rw [pow_add, pow_mul]
    exact Nat.mul_le_mul hc (Nat.pow_le_pow_left Nat.lt_two_pow_self.le 3)
  have h₂ : 27 + (g + 1) * 3 ≤ A (A g) := by
    have := lin g
    have := lin (A g)
    omega
  have h₃ := Nat.pow_le_pow_right two_pos h₂
  have h₄ := exp (A (A g))
  have h₅ := lin (A (A (A g)))
  have h₆ := Nat.two_pow_pos (A (A g))
  refine (hA _).trans (mono ?_)
  change _ ≤ A (A (A (A g)))
  omega

theorem arithmetic_tower_is_growth_function : Good arithmeticTowerBound := by
  unfold arithmeticTowerBound
  exact tower_cubic_is_growth_function (by norm_num) (by norm_num)

theorem arithmetic_tower_le_ack_four_iterate (g : ℕ) : arithmeticTowerBound g ≤ (ack 4)^[5] g := by
  unfold arithmeticTowerBound
  exact tower_cubic_le_five_iterates (ack_mono_right 4) (eight_mul_two_pow_le_ack_add_three (by norm_num))
      (tower_le_ack_four 5) le_rfl (by norm_num) g

theorem iterated_lift_jump_to_ack {G : ℕ → ℕ} (h : Good G) (small : ∀ b, G b ≤ (ack 4)^[5] b) (k i : ℕ) {m :
    ℕ} (hm : m = 4 + (k + i) + 1) :
    IteratedLift k (jump2^[i] G) fun g => ack m (g + 5) := by
  subst hm
  refine ⟨h.jump_iterate_step_bounded i, fun b => ?_⟩
  rw [← Function.iterate_add_apply]
  exact ((iterate_jump_le_iterate_ack small (k + i) b).trans (iterate_ack_le_ack_succ _ 5 b)).trans_eq (congrArg (ack _)
      (Nat.add_comm 5 b))

end ArithmeticCore.AckermannEstimates
