/- Reading edition
Proves numerical inequalities between iterated growth functions, polynomial expressions
and double and triple exponential towers needed for the specialised polynomial height
bound.
-/

import P.Arithmetic.M.MinorBoundQuotientStatements

namespace ArithmeticCore.PointBounds2.SpecialisedTowerEstimates
open ArithmeticCore.V ArithmeticCore.V.FourPointHypotheses
open StatementData (expTower)

private theorem pow_le_two_pow_mul4 (c n : ℕ) : c ^ n ≤ 2 ^ (c * n) := by
  rw [pow_mul]
  exact Nat.pow_le_pow_left (Nat.lt_two_pow_self (n := c)).le n

private theorem growth_base_le_tower_two (g : ℕ) :
    (g + 1 + g + 2) ^ (g + 1 + 11) ^ (2 * (9 ^ (2 + 1) + 9 ^ (2 + 1))) ≤
      expTower 2 (2918 * (g + 12)) := by
  have hb : g + 1 + g + 2 ≤ (g + 12) ^ 2 := by nlinarith
  have he : (g + 1 + 11) ^ (2 * (9 ^ (2 + 1) + 9 ^ (2 + 1))) = (g + 12) ^ 2916 := by
    norm_num
  rw [he]
  calc (g + 1 + g + 2) ^ (g + 12) ^ 2916 ≤ 2 ^ ((g + 1 + g + 2) * (g + 12) ^ 2916) :=
        pow_le_two_pow_mul4 _ _
    _ ≤ 2 ^ ((g + 12) ^ 2918) := by
        apply Nat.pow_le_pow_right (by norm_num)
        calc (g + 1 + g + 2) * (g + 12) ^ 2916 ≤ (g + 12) ^ 2 * (g + 12) ^ 2916 :=
              Nat.mul_le_mul_right _ hb
          _ = (g + 12) ^ 2918 := by rw [← pow_add]
    _ ≤ 2 ^ 2 ^ ((g + 12) * 2918) :=
        Nat.pow_le_pow_right (by norm_num) (pow_le_two_pow_mul4 _ _)
    _ = expTower 2 (2918 * (g + 12)) := by simp [expTower, mul_comm]

private theorem tower_le_tower (h : ℕ) {x y : ℕ} (hxy : x ≤ y) : expTower h x ≤ expTower h y := by
  induction h with
  | zero => simpa [expTower] using hxy
  | succ h ih => simpa [expTower] using Nat.pow_le_pow_right (by norm_num) ih

private theorem mul_tower_three_le_succ {c Y : ℕ} (hc : c ≤ expTower 2 Y) :
    c * expTower 3 Y ≤ expTower 3 (Y + 1) := by
  have h3 : expTower 3 Y = 2 ^ expTower 2 Y := by simp [expTower]
  have hTowerSucc : expTower 3 (Y + 1) = 2 ^ 2 ^ 2 ^ (Y + 1) := by simp [expTower]
  have h2 : expTower 2 Y = 2 ^ 2 ^ Y := by simp [expTower]
  rw [h3, hTowerSucc]
  calc c * 2 ^ expTower 2 Y ≤ 2 ^ c * 2 ^ expTower 2 Y :=
        Nat.mul_le_mul_right _ (Nat.lt_two_pow_self (n := c)).le
    _ = 2 ^ (c + expTower 2 Y) := by rw [pow_add]
    _ ≤ 2 ^ 2 ^ (2 ^ Y + 1) := by
        apply Nat.pow_le_pow_right (by norm_num)
        rw [pow_succ, ← h2]; omega
    _ ≤ 2 ^ 2 ^ 2 ^ (Y + 1) := by
        apply Nat.pow_le_pow_right (by norm_num)
        apply Nat.pow_le_pow_right (by norm_num)
        rw [pow_succ]
        have := Nat.one_le_two_pow (n := Y)
        omega

private theorem polynomial_exponent_bounds (g : ℕ) :
    10 ^ 15 * ((2 * (g + 1) ^ 4 + 1) ^ 3 + 1) ^ 5 ≤ 2 * 10 ^ 22 * (g + 1) ^ 60 ∧
      2918 * (g + 12) ≤ 2 * 10 ^ 22 * (g + 1) ^ 60 ∧
      2 * (2 * g + 3) ≤ expTower 2 (2 * 10 ^ 22 * (g + 1) ^ 60) ∧
      2 * 10 ^ 22 * (g + 1) ^ 60 + 1 ≤ 10 ^ 23 * (g + 1) ^ 60 := by
  have hu : 1 ≤ (g + 1) ^ 4 := Nat.one_le_pow _ _ (by omega)
  have hLePow : g + 1 ≤ (g + 1) ^ 60 := Nat.le_self_pow (by norm_num) _
  have h1 : (2 * (g + 1) ^ 4 + 1) ^ 3 + 1 ≤ 28 * ((g + 1) ^ 4) ^ 3 := by
    have : 2 * (g + 1) ^ 4 + 1 ≤ 3 * (g + 1) ^ 4 := by omega
    have h3 := Nat.pow_le_pow_left this 3
    have : 1 ≤ ((g + 1) ^ 4) ^ 3 := Nat.one_le_pow _ _ (by omega)
    rw [mul_pow] at h3
    omega
  have h2 := Nat.pow_le_pow_left h1 5
  rw [mul_pow, ← pow_mul, ← pow_mul] at h2
  norm_num at h2
  have hY : 2 * (2 * g + 3) ≤ 2 * 10 ^ 22 * (g + 1) ^ 60 := by nlinarith
  refine ⟨by nlinarith, by nlinarith, ?_, by nlinarith⟩
  have a1 := Nat.lt_two_pow_self (n := 2 * 10 ^ 22 * (g + 1) ^ 60)
  have a2 := Nat.lt_two_pow_self (n := 2 ^ (2 * 10 ^ 22 * (g + 1) ^ 60))
  have : expTower 2 (2 * 10 ^ 22 * (g + 1) ^ 60) = 2 ^ 2 ^ (2 * 10 ^ 22 * (g + 1) ^ 60) := by
    simp [expTower]
  omega

private theorem combined_cost_le_tower {g m R e : ℕ} (hm : m ≤ g)
    (hR : R ≤ expTower 3 (2 * 10 ^ 22 * (g + 1) ^ 60))
    (he : e ≤ expTower 3 (2 * 10 ^ 22 * (g + 1) ^ 60) + 1) :
    2 * (m * e + (m + 2) * R) ≤ expTower 3 (10 ^ 23 * (g + 1) ^ 60) := by
  obtain ⟨-, -, hc, hY⟩ := polynomial_exponent_bounds g
  set Y := 2 * 10 ^ 22 * (g + 1) ^ 60
  have hgt : g + 1 ≤ expTower 3 Y := by
    have : expTower 3 Y = 2 ^ expTower 2 Y := by simp [expTower]
    have := Nat.lt_two_pow_self (n := expTower 2 Y)
    omega
  have h1 : 2 * (m * e + (m + 2) * R) ≤ 2 * (2 * g + 3) * expTower 3 Y := by
    have := Nat.mul_le_mul hm he
    have := Nat.mul_le_mul (show m + 2 ≤ g + 2 by omega) hR
    nlinarith
  exact h1.trans ((mul_tower_three_le_succ hc).trans (tower_le_tower 3 hY))

private theorem iterate_growth_le_tower_two (hAckInput2 : GrowthIterationProperties) (g : ℕ) : g ≤ (baseGrowth (g + 1))^[9 ^ (2 + 1)] g ∧
    (baseGrowth (g + 1))^[9 ^ (2 + 1)] g ≤ expTower 2 (2 * 10 ^ 22 * (g + 1) ^ 60) ∧
      (baseGrowth (g + 1))^[9 ^ (2 + 1)] ((baseGrowth (g + 1))^[9 ^ (2 + 1)] g) ≤
        expTower 2 (2 * 10 ^ 22 * (g + 1) ^ 60) := by
  obtain ⟨hMem, hclosed, hContain⟩ := hAckInput2 (g + 1)
  obtain ⟨hWitness, -⟩ := hContain (baseGrowth (g + 1)) hMem
  obtain ⟨-, hWY, -, -⟩ := polynomial_exponent_bounds g
  have hTripleNormLimit : (baseGrowth (g + 1))^[9 ^ (2 + 1)] ((baseGrowth (g + 1))^[9 ^ (2 + 1)] g) ≤
      expTower 2 (2 * 10 ^ 22 * (g + 1) ^ 60) := by
    rw [← Function.iterate_add_apply]
    exact (hclosed _ g).trans ((growth_base_le_tower_two g).trans (tower_le_tower 2 hWY))
  have hIterLe16 := hWitness 0 (9 ^ (2 + 1)) g g (Nat.zero_le _) le_rfl
  have hS2 := hWitness 0 (9 ^ (2 + 1)) ((baseGrowth (g + 1))^[9 ^ (2 + 1)] g)
    ((baseGrowth (g + 1))^[9 ^ (2 + 1)] g) (Nat.zero_le _) le_rfl
  rw [Function.iterate_zero_apply] at hIterLe16 hS2
  exact ⟨hIterLe16, hS2.trans hTripleNormLimit, hTripleNormLimit⟩

private theorem tower_parameter_bounds2 (g : ℕ) :
    expTower 2 (2 * 10 ^ 22 * (g + 1) ^ 60) + 1 ≤ expTower 3 (10 ^ 23 * (g + 1) ^ 60) ∧
      expTower 3 (10 ^ 15 * ((2 * (g + 1) ^ 4 + 1) ^ 3 + 1) ^ 5) + 1 ≤
        expTower 3 (2 * 10 ^ 22 * (g + 1) ^ 60) + 1 ∧
      expTower 3 (2 * 10 ^ 22 * (g + 1) ^ 60) + 1 ≤ expTower 3 (10 ^ 23 * (g + 1) ^ 60) := by
  obtain ⟨hXY, -, -, -⟩ := polynomial_exponent_bounds g
  set Y := 2 * 10 ^ 22 * (g + 1) ^ 60
  have h3 : expTower 3 Y = 2 ^ expTower 2 Y := by simp [expTower]
  have hTowerLt : expTower 2 Y < expTower 3 Y := by rw [h3]; exact Nat.lt_two_pow_self
  have hTowerLe4 : expTower 3 Y + 1 ≤ expTower 3 (10 ^ 23 * (g + 1) ^ 60) := by
    have := combined_cost_le_tower (g := g) (m := 0) (R := expTower 3 Y) (e := 0) (Nat.zero_le _) le_rfl
      (Nat.zero_le _)
    have h1 : 1 ≤ expTower 3 Y := by rw [h3]; exact Nat.one_le_two_pow
    omega
  exact ⟨by omega, Nat.add_le_add_right (tower_le_tower 3 hXY) 1, hTowerLe4⟩
theorem base_growth_iterate_and_tower_bounds (hAckInput2 : GrowthIterationProperties) {g m : ℕ} (hm : m ≤ g) :
    g ≤ (baseGrowth (g + 1))^[9 ^ (2 + 1)] g ∧
      (baseGrowth (g + 1))^[9 ^ (2 + 1)] ((baseGrowth (g + 1))^[9 ^ (2 + 1)] g) ≤ expTower 3 (10 ^ 23 * (g + 1) ^ 60) ∧
      expTower 3 (10 ^ 15 * ((2 * (g + 1) ^ 4 + 1) ^ 3 + 1) ^ 5) + 1 ≤ expTower 3 (10 ^ 23 * (g + 1) ^ 60) ∧
      ∀ R, R ≤ 2 ^ (baseGrowth (g + 1))^[9 ^ (2 + 1)] g →
        2 * (m * (expTower 3 (10 ^ 15 * ((2 * (g + 1) ^ 4 + 1) ^ 3 + 1) ^ 5) + 1) + (m + 2) * R) ≤
          expTower 3 (10 ^ 23 * (g + 1) ^ 60) := by
  obtain ⟨hIterLe16, hFixLe, hTripleNormLimit⟩ := iterate_growth_le_tower_two hAckInput2 g
  obtain ⟨hDouble, hEPrime, hPowMono⟩ := tower_parameter_bounds2 g
  refine ⟨hIterLe16, hTripleNormLimit.trans (by omega), hEPrime.trans hPowMono, fun R hR => combined_cost_le_tower hm ?_ hEPrime⟩
  have h3 : expTower 3 (2 * 10 ^ 22 * (g + 1) ^ 60) = 2 ^ expTower 2 (2 * 10 ^ 22 * (g + 1) ^ 60) := by
    simp only [expTower]
  rw [h3]
  exact hR.trans (Nat.pow_le_pow_right (by norm_num) hFixLe)

end ArithmeticCore.PointBounds2.SpecialisedTowerEstimates
