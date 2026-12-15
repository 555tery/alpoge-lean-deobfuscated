/- Reading edition
Proves explicit polynomial inequalities in the genus g and rank r, then combines them with
tower monotonicity to show several counting budgets stay below the eighth tower bound
attached to g.
-/

module
public import P.Arithmetic.E.ExplicitLogFormHeightBoundInputs
import P.Arithmetic.E.ExponentialTowerArithmetic

public section

namespace ArithmeticCore.VarietyHeights.LogFormHeightBoundsFromInputs
open StatementData ArithmeticCore.EffectiveTranscendence ArithmeticCore.EffectiveTranscendence.TowerBounds4

private theorem square_poly_le_quartic_bound (g r κ : ℕ) (hκ : κ ≤ g) :
    10 ^ 25 * (4 * (g + 1) ^ 2 + κ * r + 1) ^ 2 + 5 ≤ 10 ^ 27 * (g + r + 1) ^ 4 := by
  have hKappaAux4 : κ * r ≤ g * r := Nat.mul_le_mul_right r hκ
  have h1 : 4 * (g + 1) ^ 2 + κ * r + 1 ≤ 9 * (g + r + 1) ^ 2 := by nlinarith
  have h2 : (4 * (g + 1) ^ 2 + κ * r + 1) ^ 2 ≤ 81 * (g + r + 1) ^ 4 :=
    calc _ ≤ (9 * (g + r + 1) ^ 2) ^ 2 := Nat.pow_le_pow_left h1 2
      _ = 81 * (g + r + 1) ^ 4 := by ring
  have h3 : 1 ≤ (g + r + 1) ^ 4 := Nat.one_le_pow _ _ (by omega)
  generalize (4 * (g + 1) ^ 2 + κ * r + 1) ^ 2 = u at h2 ⊢
  generalize (g + r + 1) ^ 4 = s at h2 h3 ⊢
  omega

private theorem cubic_le_scaled_square_poly (g κ r : ℕ) :
    3 * (g + 2) ^ 3 ≤ 10 ^ 25 * (4 * (g + 1) ^ 2 + κ * r + 1) ^ 2 := by
  have h1 : (g + 1) ^ 2 ≤ 4 * (g + 1) ^ 2 + κ * r + 1 := by omega
  have h2 : ((g + 1) ^ 2) ^ 2 ≤ (4 * (g + 1) ^ 2 + κ * r + 1) ^ 2 := Nat.pow_le_pow_left h1 2
  have h3 : (g + 2) ^ 3 ≤ 8 * ((g + 1) ^ 2) ^ 2 := by
    have h4 : (g + 2) ^ 3 ≤ (2 * (g + 1)) ^ 3 := Nat.pow_le_pow_left (by omega) 3
    have h5 : (g + 1) ^ 3 ≤ ((g + 1) ^ 2) ^ 2 := by
      rw [← pow_mul]; exact Nat.pow_le_pow_right (by omega) (by norm_num)
    calc (g + 2) ^ 3 ≤ (2 * (g + 1)) ^ 3 := h4
      _ = 8 * (g + 1) ^ 3 := by ring
      _ ≤ 8 * ((g + 1) ^ 2) ^ 2 := Nat.mul_le_mul_left 8 h5
  generalize (g + 2) ^ 3 = a at h3 ⊢
  generalize ((g + 1) ^ 2) ^ 2 = b at h2 h3
  generalize (4 * (g + 1) ^ 2 + κ * r + 1) ^ 2 = c at h2 ⊢
  omega

theorem tower_bound_sum_le {g a κ r : ℕ} (ha : a ≤ g) (hκ : κ ≤ g) :
    κ * mainExponent (4 * (g + 1) ^ 2 + κ * r) + (g * cubicExpBound g + (a + 1) * (g * cubicExpBound g)) +
      cubicExpBound g ≤ degreeExponent3 (g + r) := by
  have hY := square_poly_le_quartic_bound g r κ hκ
  have hG := cubic_le_scaled_square_poly g κ r
  generalize hy : 10 ^ 25 * (4 * (g + 1) ^ 2 + κ * r + 1) ^ 2 = y at hY hG
  have hB : mainExponent (4 * (g + 1) ^ 2 + κ * r) ≤ expTower 8 y := by rw [← hy]; exact le_rfl
  have hgy : g + 2 ≤ y := by
    have : g + 2 ≤ 3 * (g + 2) ^ 3 := by nlinarith [Nat.one_le_pow 2 (g + 2) (by omega)]
    omega
  have hS : cubicExpBound g ≤ expTower 8 y :=
    le_tower_of_height_and_base_le (two_pow_le_tower_succ (le_tower2 0 _)) (by norm_num) hG
  have hKappaTower : κ ≤ expTower 8 y := le_tower_of_le (by omega)
  have hGTower : g ≤ expTower 8 y := le_tower_of_le (by omega)
  have hay : a + 1 ≤ expTower 8 y := le_tower_of_le (by omega)
  have t1 : κ * mainExponent (4 * (g + 1) ^ 2 + κ * r) ≤ expTower 8 (y + 1) :=
    mul_le_tower (h := 6) hKappaTower hB (by omega) (by omega)
  have powActRingHom : g * cubicExpBound g ≤ expTower 8 (y + 1) :=
    mul_le_tower (h := 6) hGTower hS (by omega) (by omega)
  have t2 : (a + 1) * (g * cubicExpBound g) ≤ expTower 8 (y + 2) :=
    mul_le_tower (h := 6) hay powActRingHom (by omega) (by omega)
  have hEstimate13 := add_le_tower (h := 7) powActRingHom t2 (z := y + 3) (by omega) (by omega)
  have zilber_pink_of_orthogonal_to_both := add_le_tower (h := 7) t1 hEstimate13 (z := y + 4) (by omega) (by omega)
  have all_statements_of_orthogonal_to_both := add_le_tower (h := 7) zilber_pink_of_orthogonal_to_both hS (z :=
      y + 5) (by omega) (by omega)
  exact all_statements_of_orthogonal_to_both.trans (tower_mono 8 hY)

theorem bound_le_tower {g κ r : ℕ} (hκ : κ ≤ g) :
    mainExponent (4 * (g + 1) ^ 2 + κ * r) ≤ degreeExponent3 (g + r) :=
  tower_mono 8 ((Nat.le_add_right _ 5).trans (square_poly_le_quartic_bound g r κ hκ))

theorem budget_le_tower_bound_rank_zero {g a κ : ℕ} (ha : a ≤ g) (hκ : κ ≤ g) :
    κ * mainExponent (4 * (g + 1) ^ 2) + (g * cubicExpBound g + (a + 1) * (g * cubicExpBound g)) ≤
      degreeExponent3 g := by
  have h := tower_bound_sum_le (r := 0) ha hκ
  simp only [Nat.mul_zero, Nat.add_zero] at h
  exact (Nat.le_add_right _ _).trans h

theorem inner_tower_le_tower_bound (g : ℕ) : mainExponent (4 * (g + 1) ^ 2) ≤ degreeExponent3 g := by
  have h := bound_le_tower (g := g) (κ := 0) (r := 0) (Nat.zero_le g)
  simp only [Nat.mul_zero, Nat.add_zero] at h
  exact h

theorem small_tower_le_tower_bound (g : ℕ) : expTower 2 (10 ^ 6 * (4 * (g + 1) ^ 2 + 1)) ≤ degreeExponent3 g := by
  refine le_tower_of_height_and_base_le le_rfl (by norm_num) ?_
  have h1 : (g + 1) ^ 2 ≤ (g + 1) ^ 4 := Nat.pow_le_pow_right (by omega) (by norm_num)
  have h2 : 1 ≤ (g + 1) ^ 2 := Nat.one_le_pow _ _ (by omega)
  generalize (g + 1) ^ 2 = u at h1 h2 ⊢
  generalize (g + 1) ^ 4 = s at h1 ⊢
  omega

theorem tower_bound_mono {g g' : ℕ} (h : g ≤ g') : degreeExponent3 g ≤ degreeExponent3 g' :=
  tower_mono 8 (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by omega) 4))

end ArithmeticCore.VarietyHeights.LogFormHeightBoundsFromInputs
