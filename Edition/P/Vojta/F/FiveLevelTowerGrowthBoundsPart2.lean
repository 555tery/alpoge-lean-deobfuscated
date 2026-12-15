/- Reading edition
Combines tower composition and monotonicity with a cubic estimate to bound both a scaled
growth expression and its auxiliary size by a five-level tower.
-/

import P.Vojta.E.EndpointWeightAndGermBasicsPart2
import P.Vojta.E.EffectiveTangentAndRadicalBoundTargets

namespace ArithmeticCore.V.AtlasAssembly.ExceptionalSplitStatement
open StatementData (expTower)

theorem tower_add (h k x : ℕ) : expTower (h + k) x = expTower h (expTower k x) := by
  induction h with
  | zero => simp [StatementData.expTower]
  | succ h ih => rw [Nat.add_right_comm, StatementData.expTower, ih, StatementData.expTower]

theorem tower_monotone2 (h : ℕ) : Monotone (expTower h) := by
  induction h with
  | zero => exact fun _ _ hab => hab
  | succ h ih => exact fun _ _ hab => Nat.pow_le_pow_right (by norm_num) (ih hab)

theorem le_tower (h x : ℕ) : x ≤ expTower h x := by
  induction h with
  | zero => exact le_rfl
  | succ h ih => exact ih.trans Nat.lt_two_pow_self.le

def scaledGrowthParameter (g : ℕ) : ℕ := g + 1 + endpointCutWeight (g + 1) 1 + endpointCutWeight (g + 1) 2

theorem cubic_add_scaled_growth_le_cubic {g d : ℕ} (hd : d ≤ g) :
    10 ^ 4 * (g + d + 1) ^ 3 + 4 * (scaledGrowthParameter g + 1) ≤ 10 ^ 8 * (g + 1) ^ 3 := by
  have h1 : (g + d + 1) ^ 3 ≤ 8 * (g + 1) ^ 3 := by
    calc (g + d + 1) ^ 3 ≤ (2 * (g + 1)) ^ 3 := Nat.pow_le_pow_left (by omega) 3
      _ = 8 * (g + 1) ^ 3 := by ring
  have h2 : 1 ≤ g + 1 := by omega
  have h6 : (g + 1) ^ 2 ≤ (g + 1) ^ 3 := Nat.pow_le_pow_right h2 (by norm_num)
  have h7 : g + 1 ≤ (g + 1) ^ 3 := Nat.le_self_pow (by norm_num) _
  have h3 : (g + 2) ^ 2 ≤ 4 * (g + 1) ^ 3 := by nlinarith
  have h4 : g + 2 ≤ 2 * (g + 1) ^ 3 := by linarith
  have h5 : 1 ≤ (g + 1) ^ 3 := Nat.one_le_pow _ _ h2
  simp only [scaledGrowthParameter, endpointCutWeight, pow_one]
  nlinarith

theorem scaled_growth_le_five_level_tower {g d : ℕ} (hd : d ≤ g) : tangentMinorTowerBound (g + d)
    (2 ^ scaledGrowthParameter g) ≤ arithmeticTowerBound g := by
  have he := cubic_add_scaled_growth_le_cubic hd
  unfold tangentMinorTowerBound arithmeticTowerBound
  rw [show (5 : ℕ) = 4 + 1 from rfl, tower_add]
  refine tower_monotone2 4 ?_
  have hb : (2 ^ scaledGrowthParameter g + 1) ^ 4 ≤ 2 ^ (4 * (scaledGrowthParameter g + 1)) := by
    rw [pow_mul']
    exact Nat.pow_le_pow_left (by rw [pow_succ]; have := Nat.one_le_two_pow (n := scaledGrowthParameter g); omega) 4
  calc 2 ^ (10 ^ 4 * (g + d + 1) ^ 3) * (2 ^ scaledGrowthParameter g + 1)
      ≤ 2 ^ (10 ^ 4 * (g + d + 1) ^ 3) * 2 ^ (4 * (scaledGrowthParameter g + 1)) :=
        Nat.mul_le_mul_left _ ((Nat.le_self_pow (by norm_num) _).trans hb)
    _ = 2 ^ (10 ^ 4 * (g + d + 1) ^ 3 + 4 * (scaledGrowthParameter g + 1)) := (pow_add _ _ _).symm
    _ ≤ 2 ^ (10 ^ 8 * (g + 1) ^ 3) := Nat.pow_le_pow_right (by norm_num) he
    _ = expTower 1 (10 ^ 8 * (g + 1) ^ 3) := rfl

theorem size_scaled_parameter_le_tower (g : ℕ) : size (scaledGrowthParameter g) ≤ arithmeticTowerBound g := by
  have he := cubic_add_scaled_growth_le_cubic (le_refl g)
  unfold arithmeticTowerBound
  rw [show (5 : ℕ) = 2 + 3 from rfl, tower_add]
  refine tower_monotone2 2 ?_
  exact (show scaledGrowthParameter g ≤ 10 ^ 8 * (g + 1) ^ 3 by omega).trans (le_tower 3 _)

theorem lt_size_scaled_growth_parameter (g : ℕ) : g < size (scaledGrowthParameter g) :=
  (show g < scaledGrowthParameter g by unfold scaledGrowthParameter; omega).trans_le (le_size _)

end ArithmeticCore.V.AtlasAssembly.ExceptionalSplitStatement
