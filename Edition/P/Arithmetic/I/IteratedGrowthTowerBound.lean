/- Reading edition
Shows that iterating the doubly exponential growth function stays below a size tower, by
induction on the iteration count with a fixed shift per step.
-/

import P.Arithmetic.E.ExplicitGrowthAndCutoffReductions
import P.Arithmetic.E.ExponentialTowerArithmetic

noncomputable section
namespace ArithmeticCore.EffectiveTranscendence
open StatementData ArithmeticCore.V.AtlasAssembly TowerBounds4

namespace IterateTowerBound

theorem growth_add_two_le_size_add {a b L : ℕ} (hb : b + 2 ≤ size L) : card_weightLevel_sqrt_growth a b + 2 ≤
    size (L + (10 ^ 5 * (a + 1) + 1)) := by
  rw [card_weightLevel_sqrt_growth]
  generalize 10 ^ 5 * (a + 1) = E
  change b + 2 ≤ 2 ^ 2 ^ L at hb
  change (b + 2) ^ 2 ^ E + 2 ≤ 2 ^ 2 ^ (L + (E + 1))
  have h1 : (b + 2) ^ 2 ^ E ≤ 2 ^ 2 ^ (L + E) :=
    calc (b + 2) ^ 2 ^ E ≤ (2 ^ 2 ^ L) ^ 2 ^ E := Nat.pow_le_pow_left hb _
      _ = 2 ^ 2 ^ (L + E) := by rw [← pow_mul, ← pow_add]
  have h2 : 2 ≤ 2 ^ 2 ^ (L + E) := Nat.le_self_pow (by positivity) 2
  have h3 : 2 ^ 2 ^ (L + (E + 1)) = 2 ^ 2 ^ (L + E) * 2 ^ 2 ^ (L + E) := by
    rw [← pow_add, ← two_mul, ← pow_succ', Nat.add_assoc]
  rw [h3]
  generalize 2 ^ 2 ^ (L + E) = v at h1 h2 ⊢
  nlinarith

theorem iterate_growth_le_tower {f : ℕ → ℕ} {s : ℕ} (hf : ∀ b L, b + 2 ≤ size L → f b + 2 ≤ size (L + s)) :
    ∀ (m : ℕ) {b L : ℕ}, b + 2 ≤ size L → f^[m] b + 2 ≤ size (L + m * s)
  | 0, b, L, hb => by rw [Function.iterate_zero_apply, Nat.zero_mul, Nat.add_zero]; exact hb
  | m + 1, b, L, hb => by
    rw [Function.iterate_succ_apply, Nat.add_mul, Nat.one_mul, Nat.add_comm (m * s) s, ← Nat.add_assoc]
    exact iterate_growth_le_tower hf m (hf b L hb)

theorem add_two_le_size_self (g : ℕ) : g + 2 ≤ size g := by
  change g + 2 ≤ 2 ^ 2 ^ g
  have h1 : g < 2 ^ g := Nat.lt_two_pow_self
  have h2 : g + 1 < 2 ^ (g + 1) := Nat.lt_two_pow_self
  exact (Nat.succ_le_of_lt h2).trans (Nat.pow_le_pow_right (by norm_num) h1)

end IterateTowerBound

open IterateTowerBound in
theorem iterate_tower_bound : EffectiveTranscendence.IterateTowerBound := by
  intro g
  generalize hK : 99 ^ 9 * (2 * (g + 1) + 1) = K
  intro G
  show ((card_weightLevel_sqrt_growth (g + 1))^[K])^[(2 * (card_weightLevel_sqrt_growth (g + 1))^[K]
      ((card_weightLevel_sqrt_growth (g + 1))^[K] g) + 1) *
    (card_weightLevel_sqrt_growth (g + 1))^[K] g] g ≤ size (depth g)
  rw [← Function.iterate_add_apply, ← Function.iterate_mul]
  obtain ⟨s, hs⟩ : ∃ s, 10 ^ 5 * (g + 1 + 1) + 1 = s := ⟨_, rfl⟩
  have hStep17 : ∀ b L, b + 2 ≤ size L → card_weightLevel_sqrt_growth (g + 1) b + 2 ≤ size (L + s) := by
    intro b L hb
    rw [← hs]
    exact growth_add_two_le_size_add hb
  have huSpec : g + (K + K) * s + 5 ≤ 10 ^ 24 * (g + 2) ^ 2 := by
    rw [← hK, ← hs]
    nlinarith [Nat.zero_le (g * g)]
  have hg0 := add_two_le_size_self g
  have hP : (card_weightLevel_sqrt_growth (g + 1))^[K + K] g ≤ expTower 2 (g + (K + K) * s) := by
    have := iterate_growth_le_tower hStep17 (K + K) hg0
    exact (by omega : (card_weightLevel_sqrt_growth (g + 1))^[K + K] g ≤ size (g + (K + K) * s))
  have hKs : K * s ≤ (K + K) * s := Nat.mul_le_mul_right s (Nat.le_add_right K K)
  have hQ : (card_weightLevel_sqrt_growth (g + 1))^[K] g ≤ expTower 2 (g + (K + K) * s) := by
    have := iterate_growth_le_tower hStep17 K hg0
    exact (by omega : (card_weightLevel_sqrt_growth (g + 1))^[K] g ≤ size (g + K * s)).trans (tower_mono 2 (by omega))
  generalize (card_weightLevel_sqrt_growth (g + 1))^[K + K] g = P at hP ⊢
  generalize (card_weightLevel_sqrt_growth (g + 1))^[K] g = Q at hQ ⊢
  have h3 := iterate_growth_le_tower hStep17 (K * ((2 * P + 1) * Q)) hg0
  have hP4 : P + P ≤ expTower 2 (g + (K + K) * s + 1) := add_le_tower hP hP (by omega) (by omega)
  have hFixTwoP : 2 * P + 1 ≤ expTower 2 (g + (K + K) * s + 2) := by
    rw [two_mul]
    exact succ_le_tower_of_succ_le hP4 (by omega)
  have hN : (2 * P + 1) * Q ≤ expTower 2 (g + (K + K) * s + 3) := mul_le_tower hFixTwoP hQ (by omega) (by omega)
  have hD : K * s ≤ expTower 2 (g + (K + K) * s) := le_tower_of_le (by omega)
  have hND : K * ((2 * P + 1) * Q) * s ≤ expTower 2 (g + (K + K) * s + 4) := by
    rw [show K * ((2 * P + 1) * Q) * s = (2 * P + 1) * Q * (K * s) by ring]
    exact mul_le_tower hN hD (by omega) (by omega)
  have h4 : g + K * ((2 * P + 1) * Q) * s ≤ expTower 2 (10 ^ 24 * (g + 2) ^ 2) :=
    add_le_tower (le_tower_of_le (Nat.le_add_right g ((K + K) * s))) hND (by omega) (by omega)
  exact (Nat.le_add_right _ 2).trans (h3.trans (tower_mono 2 h4))

end ArithmeticCore.EffectiveTranscendence
