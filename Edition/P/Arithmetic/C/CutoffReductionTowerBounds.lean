/- Reading edition
Bounds the depth, count and sized constants appearing in the cutoff argument by explicit
towers of exponentials in a quadratic parameter, then deduces the cutoff reduction.
-/

import P.Arithmetic.E.ExplicitGrowthAndCutoffReductions
import P.Arithmetic.E.ExponentialTowerArithmetic

noncomputable section
namespace ArithmeticCore.EffectiveTranscendence
open StatementData NumberField MvPolynomial Module ArithmeticCore.V ArithmeticCore.V.Vojta ArithmeticCore.V.AtlasAssembly ArithmeticCore.EffectiveHeights ArithmeticCore.ProofSteps
open TowerBounds4

namespace CutoffBoundOfGrowth

variable {g x : ℕ}

theorem log_transfer_cost_le (S : ℕ) : Nat.log 2 ((transferCost 1 S : ℕ+) : ℕ) ≤ S * 2 ^ S * S := by
  have e : ((transferCost 1 S : ℕ+) : ℕ) = (2 ^ S).factorial ^ S := by
    simp only [transferCost, PNat.pow_coe, PNat.mul_coe, PNat.one_coe, one_mul]
    try rfl
  rw [e]
  calc Nat.log 2 ((2 ^ S).factorial ^ S) ≤ Nat.log 2 (2 ^ (S * 2 ^ S * S)) := by
        refine Nat.log_mono_right ?_
        rw [pow_mul, pow_mul]
        exact Nat.pow_le_pow_left (Nat.factorial_le_pow _) S
    _ = S * 2 ^ S * S := Nat.log_pow (by norm_num) _

theorem size_depth_eq_tower (hX : 10 ^ 24 * (g + 2) ^ 2 = x) : size (depth g) = expTower 4 x := by
  rw [depth, hX]
  rfl

theorem cutoff_parameter_lower_bounds (hX : 10 ^ 24 * (g + 2) ^ 2 = x) : 10 ^ 15 ≤ x ∧ 4 * g + 2 ≤ x ∧ endpointCutWeight (g + 1) 2 ≤ x ∧
    (0 + 11) ^ (2 * 9) ≤ x := by
  subst hX
  have hp : 1 ≤ (g + 2) ^ 2 := Nat.one_le_pow _ _ (by omega)
  refine ⟨?_, ?_, ?_, ?_⟩
  · exact le_trans (by norm_num) (Nat.le_mul_of_pos_right (10 ^ 24) hp)
  · nlinarith
  · rw [endpointCutWeight, show (1000 * (g + 1 + 1)) ^ 2 = 10 ^ 6 * (g + 2) ^ 2 by ring]
    exact Nat.mul_le_mul_right _ (by norm_num)
  · exact le_trans (by norm_num) (Nat.le_mul_of_pos_right (10 ^ 24) hp)

theorem depthBudget_le_tower (hX : 10 ^ 24 * (g + 2) ^ 2 = x) : auxiliarySizeBound2 g ≤ expTower 4 (x + 1) := by
  have hc := (cutoff_parameter_lower_bounds hX).2.2.1
  rw [auxiliarySizeBound2, depth, hX]
  have hs : expTower 2 x + endpointCutWeight (g + 1) 2 ≤ expTower 2 (x + 1) :=
    add_le_tower (h := 1) le_rfl (le_tower_of_le hc) le_rfl le_rfl
  exact (tower_mono 2 hs).trans_eq (tower_tower_eq_tower_add 2 (x + 1) 2)

theorem count_le_tower (hX : 10 ^ 24 * (g + 2) ^ 2 = x) : count2 g ≤ expTower 5 (x + 2) := by
  rw [count2]
  exact two_pow_le_tower_succ (succ_le_tower_of_succ_le (depthBudget_le_tower hX) le_rfl)

theorem size_count_cut_le_tower (hX : 10 ^ 24 * (g + 2) ^ 2 = x) :
    size (count2 g + endpointCutWeight (count2 g) 4) ≤ expTower 7 (x + 7) := by
  have hc := count_le_tower hX
  have hBudget9 := (cutoff_parameter_lower_bounds hX).1
  generalize count2 g = C at hc ⊢
  rw [endpointCutWeight]
  have hOneLe2 : C + 1 ≤ expTower 5 (x + 3) := succ_le_tower_of_succ_le hc (by omega)
  have hThousand : 1000 ≤ expTower 5 x := le_tower_of_le (le_trans (by norm_num) hBudget9)
  have hm : 1000 * (C + 1) ≤ expTower 5 (x + 4) := mul_le_tower hThousand hOneLe2 (by omega) (by omega)
  have hHalfBound : 1000 * (C + 1) * (1000 * (C + 1)) ≤ expTower 5 (x + 5) := mul_le_tower hm hm (by omega) (by omega)
  have hmFour : (1000 * (C + 1)) ^ 4 ≤ expTower 5 (x + 6) := by
    calc (1000 * (C + 1)) ^ 4 = 1000 * (C + 1) * (1000 * (C + 1)) * (1000 * (C + 1) * (1000 * (C + 1))) := by
          ring
      _ ≤ expTower 5 (x + 6) := mul_le_tower hHalfBound hHalfBound (by omega) (by omega)
  have hsum : C + (1000 * (C + 1)) ^ 4 ≤ expTower 5 (x + 7) := add_le_tower hc hmFour (by omega) (by omega)
  exact (tower_mono 2 hsum).trans_eq (tower_tower_eq_tower_add 5 (x + 7) 2)

theorem size_mul_sum_le_tower (hX : 10 ^ 24 * (g + 2) ^ 2 = x) :
    size (depth g) * (size (count2 g + 1) + Nat.log 2 (specializationTransferCost g : ℕ) + 3) ≤ expTower 8 (x + 12) := by
  have hBudget9 := (cutoff_parameter_lower_bounds hX).1
  have hc1 : count2 g + 1 ≤ expTower 5 (x + 3) := succ_le_tower_of_succ_le (count_le_tower hX) (by omega)
  have h1 : size (count2 g + 1) ≤ expTower 8 (x + 9) :=
    le_tower_of_height_and_base_le ((tower_mono 2 hc1).trans_eq (tower_tower_eq_tower_add 5 (x + 3) 2)) (by norm_num) (by omega)
  have h2 : Nat.log 2 (specializationTransferCost g : ℕ) ≤ expTower 8 (x + 9) := by
    rw [specializationTransferCost]
    refine (log_transfer_cost_le _).trans ?_
    have hS := size_count_cut_le_tower hX
    generalize size (count2 g + endpointCutWeight (count2 g) 4) = S at hS ⊢
    have hEight : S ≤ expTower 8 (x + 7) := le_tower_of_height_and_base_le hS (by norm_num) le_rfl
    have hTwoS : 2 ^ S ≤ expTower 8 (x + 7) := two_pow_le_tower_succ hS
    have hS2 : S * 2 ^ S ≤ expTower 8 (x + 8) := mul_le_tower hEight hTwoS (by omega) (by omega)
    exact mul_le_tower hS2 hEight (by omega) (by omega)
  have h3 : 3 ≤ expTower 8 x := le_tower_of_le (le_trans (by norm_num) hBudget9)
  have h12 : size (count2 g + 1) + Nat.log 2 (specializationTransferCost g : ℕ) ≤ expTower 8 (x + 10) :=
    add_le_tower h1 h2 (by omega) (by omega)
  have hsum : size (count2 g + 1) + Nat.log 2 (specializationTransferCost g : ℕ) + 3 ≤ expTower 8 (x + 11) :=
    add_le_tower h12 h3 (by omega) (by omega)
  have hd : size (depth g) ≤ expTower 8 (x + 11) := by
    rw [size_depth_eq_tower hX]
    exact le_tower_of_height_and_base_le le_rfl (by norm_num) (by omega)
  exact mul_le_tower hd hsum (by omega) (by omega)

theorem sizedConstant_le_tower (hF : FourPointHypotheses.GrowthIterationProperties) (hX : 10 ^ 24 * (g + 2) ^ 2 = x) : powerDegreeTowerBound g ≤ expTower 8 (x + 13) := by
  obtain ⟨hBudget9, hg, -, hE⟩ := cutoff_parameter_lower_bounds hX
  have hβ := depthBudget_le_tower hX
  have hG := (hF 0).2.1 9 (2 ^ auxiliarySizeBound2 g)
  rw [powerDegreeTowerBound, powerDegreeBound]
  generalize auxiliarySizeBound2 g = β at hβ hG ⊢
  generalize (0 + 11) ^ (2 * 9) = E at hE hG
  have hTwoLe : 0 + 2 ^ β + 2 ≤ 2 ^ (β + 1 + 1) := by
    have e : 2 ^ (β + 1 + 1) = 4 * 2 ^ β := by ring
    have := Nat.one_le_two_pow (n := β)
    omega
  have hBetaLower : β + 1 + 1 ≤ expTower 4 (x + 3) := succ_le_tower_of_succ_le (succ_le_tower_of_succ_le hβ le_rfl) le_rfl
  have hEAux2 : E ≤ expTower 4 x := le_tower_of_le hE
  have hPowLeTower : (0 + 2 ^ β + 2) ^ E ≤ expTower 5 (x + 4) :=
    calc (0 + 2 ^ β + 2) ^ E ≤ (2 ^ (β + 1 + 1)) ^ E := Nat.pow_le_pow_left hTwoLe E
      _ = 2 ^ ((β + 1 + 1) * E) := (pow_mul 2 (β + 1 + 1) E).symm
      _ ≤ expTower 5 (x + 4) := two_pow_le_tower_succ (mul_le_tower hBetaLower hEAux2 (by omega) (by omega))
  have hGEstimate3 := hG.trans hPowLeTower
  generalize (FourPointHypotheses.baseGrowth 0)^[9] (2 ^ β) = F at hGEstimate3 ⊢
  have hB : 2 ^ β ≤ expTower 5 (x + 1) := two_pow_le_tower_succ hβ
  have h1 : 2 ^ β * F ≤ expTower 5 (x + 5) := mul_le_tower hB hGEstimate3 (by omega) (by omega)
  have h2 : 1 + 2 ^ β * F ≤ expTower 5 (x + 6) :=
    add_le_tower (le_tower_of_le (le_trans (by norm_num) hBudget9)) h1 (by omega) (by omega)
  have h3 : 2 ^ β * (1 + 2 ^ β * F) ≤ expTower 5 (x + 7) := mul_le_tower hB h2 (by omega) (by omega)
  have h4 : g + 1 + 2 ^ β * (1 + 2 ^ β * F) ≤ expTower 5 (x + 8) :=
    add_le_tower (le_tower_of_le (by omega : g + 1 ≤ x)) h3 (by omega) (by omega)
  generalize g + 1 + 2 ^ β * (1 + 2 ^ β * F) = p at h4 ⊢
  have h5 : p + 1 ≤ expTower 5 (x + 9) := succ_le_tower_of_succ_le h4 (by omega)
  have hq : (p + 1) * (p + 1) ≤ expTower 5 (x + 10) := mul_le_tower h5 h5 (by omega) (by omega)
  have hq4 : (p + 1) * (p + 1) * ((p + 1) * (p + 1)) ≤ expTower 5 (x + 11) := mul_le_tower hq hq (by omega) (by omega)
  have hPowBound9 : (p + 1) * (p + 1) * ((p + 1) * (p + 1)) * (p + 1) ≤ expTower 5 (x + 12) :=
    mul_le_tower hq4 h5 (by omega) (by omega)
  have h6 : 10 ^ 15 * (p + 1) ^ 5 ≤ expTower 5 (x + 13) :=
    calc 10 ^ 15 * (p + 1) ^ 5 = 10 ^ 15 * ((p + 1) * (p + 1) * ((p + 1) * (p + 1)) * (p + 1)) := by ring
      _ ≤ expTower 5 (x + 13) := mul_le_tower (le_tower_of_le hBudget9) hPowBound9 (by omega) (by omega)
  exact (tower_mono 3 h6).trans_eq (tower_tower_eq_tower_add 5 (x + 13) 3)

end CutoffBoundOfGrowth

open CutoffBoundOfGrowth in
theorem cutoff_reduction2 : EffectiveTranscendence.CutoffBoundOfGrowth := by
  intro hF g d c
  obtain ⟨x, hX⟩ : ∃ x, 10 ^ 24 * (g + 2) ^ 2 = x := ⟨_, rfl⟩
  have hc : c ≤ expTower 8 (x + 12) := size_mul_sum_le_tower hX
  refine ⟨?_, ?_, ?_, ?_⟩
  · have hFour : x + 14 ≤ 10 ^ 25 * (g + 1) ^ 2 := by
      rw [← hX]
      nlinarith [Nat.zero_le (g * g)]
    rw [mainExponent]
    exact (mul_le_tower hc (sizedConstant_le_tower hF hX) (by omega) (by omega)).trans (tower_mono 8 hFour)
  · obtain ⟨m, hM⟩ : ∃ m, 10 ^ 24 * (g + d + 2) ^ 2 = m := ⟨_, rfl⟩
    have hxm : x ≤ m := by
      rw [← hX, ← hM]
      exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by omega) 2)
    have hn : g + 1 + d + 1 ≤ m := by
      rw [← hM]
      nlinarith [Nat.zero_le ((g + d) * (g + d))]
    have h4 : 10 ^ 4 ≤ m := by
      rw [← hM]
      nlinarith [Nat.zero_le ((g + d) * (g + d))]
    have hMBound10 : m + 13 ≤ 10 ^ 25 * (g + d + 1) ^ 2 := by
      rw [← hM]
      nlinarith [Nat.zero_le ((g + d) * (g + d))]
    rw [tangentMinorTowerBound, mainExponent]
    generalize g + 1 + d + 1 = n at hn ⊢
    have h1 : n * n ≤ expTower 2 (m + 1) := mul_le_tower (le_tower_of_le hn) (le_tower_of_le hn) (by omega) (by omega)
    have h2 : n * n * n ≤ expTower 2 (m + 2) := mul_le_tower h1 (le_tower_of_le hn) (by omega) (by omega)
    have hIneq2 : 10 ^ 4 * n ^ 3 ≤ expTower 2 (m + 3) :=
      calc 10 ^ 4 * n ^ 3 = 10 ^ 4 * (n * n * n) := by ring
        _ ≤ expTower 2 (m + 3) := mul_le_tower (le_tower_of_le       h4) h2 (by omega) (by omega)
    have hPowLeTower : 2 ^ (10 ^ 4 * n ^ 3) ≤ expTower 4 (m + 3) :=
      le_tower_of_height_and_base_le (two_pow_le_tower_succ hIneq2) (by norm_num) le_rfl
    have hlog : auxiliarySizeBound2 g + 1 ≤ expTower 4 (m + 3) := succ_le_tower_of_succ_le (depthBudget_le_tower hX) (by omega)
    have hA : 2 ^ (10 ^ 4 * n ^ 3) * (auxiliarySizeBound2 g + 1) ≤ expTower 4 (m + 4) :=
      mul_le_tower hPowLeTower hlog (by omega) (by omega)
    have hAdditionEstimate : expTower 4 (2 ^ (10 ^ 4 * n ^ 3) * (auxiliarySizeBound2 g + 1)) ≤ expTower 8 (m + 12) :=
      le_tower_of_height_and_base_le ((tower_mono 4 hA).trans_eq (tower_tower_eq_tower_add 4 (m + 4) 4)) (by norm_num) (by omega)
    have hc' : c ≤ expTower 8 (m + 12) := le_tower_of_height_and_base_le hc le_rfl (by omega)
    exact (mul_le_tower hc' hAdditionEstimate (by omega) (by omega)).trans (tower_mono 8 hMBound10)
  · rw [size_depth_eq_tower hX]
    exact le_tower_of_le (cutoff_parameter_lower_bounds hX).2.1
  · rw [mainExponent, degreeExponent3]
    refine tower_mono 8 ?_
    have h : (g + 2) ^ 2 + 1 ≤ 10 * (g + 1) ^ 2 := by
      rw [show (g + 2) ^ 2 + 1 = g * g + 4 * g + 5 by ring, show 10 * (g + 1) ^ 2 = 10 * (g * g) + 20 * g + 10 by ring]
      omega
    calc 10 ^ 25 * ((g + 2) ^ 2 + 1) ^ 2 ≤ 10 ^ 25 * (10 * (g + 1) ^ 2) ^ 2 :=
          Nat.mul_le_mul_left _ (Nat.pow_le_pow_left h 2)
      _ = 10 ^ 27 * (g + 1) ^ 4 := by ring

end ArithmeticCore.EffectiveTranscendence
