/- Reading edition
Gathers several logarithmic error terms in the box parameters k, R, a and H and bounds
their sum by a constant multiple of simpler logarithmic expressions.
-/

module

public import Mathlib

@[expose] public section

noncomputable section

namespace ZetaTheory.Probabilistic.LogBound

theorem graded_piece_map_le (logCoeff : ℝ) {k radius8 a H : ℕ} (hk : 1 ≤ k) (hOneLeRadius2 : 1 ≤ radius8) (ha : 1 ≤ a) (hH : 1 ≤ H) {SL : ℝ}
    (hSLBound : SL ≤ k * (k * Real.log (2 * H))) :
    (k * (2 * radius8 : ℕ) ^ 2 * Real.log 4 + logCoeff * (k * (2 * radius8) : ℕ) * Real.log (2 * (k * (2 * radius8) : ℕ))) +
        Real.log a * (k * radius8) + 2 * (2 * radius8 : ℕ) * SL +
        2 * Real.log (Real.exp 1 * k) * ((2 * radius8 : ℕ) * ((k * (2 * radius8)) : ℕ)) ≤
      (max logCoeff 0 + 5) * k * (2 * radius8 : ℕ) ^ 2 * Real.log (Real.exp 1 * k) +
        (max logCoeff 0 + 5) * k ^ 2 * (2 * radius8 : ℕ) * Real.log (2 * a * H * k * (2 * radius8 : ℕ)) := by
  have hOneLeK : (1 : ℝ) ≤ k := by exact_mod_cast hk
  have hKPos : (0 : ℝ) < k := by linarith
  have hTwoLeDoubleR : (2 : ℝ) ≤ ((2 * radius8 : ℕ) : ℝ) := by exact_mod_cast (by omega : 2 ≤ 2 * radius8)
  have hCastLeDouble : (radius8 : ℝ) ≤ ((2 * radius8 : ℕ) : ℝ) := by exact_mod_cast (by omega : radius8 ≤ 2 * radius8)
  have hScaleNonneg : (0 : ℝ) ≤ radius8 := by positivity
  have hCastKDoubleR : (((k * (2 * radius8)) : ℕ) : ℝ) = k * ((2 * radius8 : ℕ) : ℝ) := by push_cast; ring
  have hOneLeA : (1 : ℝ) ≤ a := by exact_mod_cast ha
  have hOneLeH : (1 : ℝ) ≤ H := by exact_mod_cast hH
  set R : ℝ := ((2 * radius8 : ℕ) : ℝ) with hR
  set L1 := Real.log (Real.exp 1 * k) with hExpMulEq
  set L2 := Real.log (2 * a * H * k * R) with hL2Def
  have hOneLeKR : (1 : ℝ) ≤ k * R := one_le_mul_of_one_le_of_one_le hOneLeK (by linarith)
  have hOneLeHKR : (1 : ℝ) ≤ H * (k * R) := one_le_mul_of_one_le_of_one_le hOneLeH hOneLeKR
  have hProductAssoc : 2 * a * H * k * R = 2 * a * (H * (k * R)) := by ring
  have hLogALeLTwo : Real.log a ≤ L2 := Real.log_le_log (by linarith) (by rw [hProductAssoc]; nlinarith)
  have hLogTwoHLe : Real.log (2 * H) ≤ L2 := by
    refine Real.log_le_log (by linarith) ?_
    have : 2 * a * H * k * R = (2 * H) * (a * (k * R)) := by ring
    rw [this]
    have h1 : (1 : ℝ) ≤ a * (k * R) := one_le_mul_of_one_le_of_one_le hOneLeA hOneLeKR
    nlinarith
  have hLogTwoKRLe : Real.log (2 * (k * R)) ≤ L2 := by
    refine Real.log_le_log (by linarith) ?_
    have : 2 * a * H * k * R = (2 * (k * R)) * (a * H) := by ring
    rw [this]
    have h1 : (1 : ℝ) ≤ a * H := one_le_mul_of_one_le_of_one_le hOneLeA hOneLeH
    nlinarith
  have hLogTwoHNonneg : 0 ≤ Real.log (2 * H) := Real.log_nonneg (by linarith)
  have hL2 : 0 ≤ L2 := hLogTwoHNonneg.trans hLogTwoHLe
  have hLogTwoKRNonneg : 0 ≤ Real.log (2 * (k * R)) := Real.log_nonneg (by linarith)
  have hOneLeLOne : 1 ≤ L1 := by
    rw [hExpMulEq, Real.log_mul (Real.exp_pos 1).ne' hKPos.ne', Real.log_exp]
    linarith [Real.log_nonneg hOneLeK]
  have hLogFourLeThree : Real.log 4 ≤ 3 := by
    have := Real.log_le_sub_one_of_pos (show (0 : ℝ) < 4 by norm_num)
    linarith
  rw [hCastKDoubleR]
  have e2 : 2 * L1 * (R * (k * R)) = 2 * (k * R ^ 2 * L1) := by ring
  rw [e2]
  have g1 : k * R ^ 2 * Real.log 4 ≤ 3 * (k * R ^ 2 * L1) := by
    have := mul_le_mul_of_nonneg_left (hLogFourLeThree.trans (by linarith : (3 : ℝ) ≤ 3 * L1))
      (by positivity : (0 : ℝ) ≤ k * R ^ 2)
    linarith
  have hKRLeKSqR : (k : ℝ) * R ≤ k ^ 2 * R := by
    have h : (k : ℝ) ≤ k ^ 2 := by rw [pow_two]; exact le_mul_of_one_le_right hKPos.le hOneLeK
    exact mul_le_mul_of_nonneg_right h (by linarith)
  have hx0 : 0 ≤ k * R * Real.log (2 * (k * R)) := mul_nonneg (by positivity) hLogTwoKRNonneg
  have hx1 : k * R * Real.log (2 * (k * R)) ≤ k ^ 2 * R * L2 := by
    have h1 := mul_le_mul_of_nonneg_left hLogTwoKRLe (by positivity : (0 : ℝ) ≤ k * R)
    have h2 := mul_le_mul_of_nonneg_right hKRLeKSqR hL2
    linarith
  have g2 : logCoeff * (k * R) * Real.log (2 * (k * R)) ≤ max logCoeff 0 * (k ^ 2 * R * L2) := by
    have h3 := mul_le_mul_of_nonneg_right (le_max_left logCoeff 0) hx0
    have h4 := mul_le_mul_of_nonneg_left hx1 (le_max_right logCoeff 0)
    linarith
  have hLogAKRBound : Real.log a * (k * radius8) ≤ k ^ 2 * R * L2 := by
    have h1 : (k : ℝ) * radius8 ≤ k ^ 2 * R := (mul_le_mul_of_nonneg_left hCastLeDouble hKPos.le).trans hKRLeKSqR
    have := mul_le_mul hLogALeLTwo h1 (by positivity) hL2
    linarith
  have hTwoRSLBound : 2 * R * SL ≤ 2 * (k ^ 2 * R * L2) := by
    have h1 : SL ≤ k ^ 2 * L2 := by
      have h2 := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hLogTwoHLe hKPos.le) hKPos.le
      have e : (k : ℝ) * (k * L2) = k ^ 2 * L2 := by ring
      linarith
    have := mul_le_mul_of_nonneg_left h1 (by positivity : (0 : ℝ) ≤ 2 * R)
    linarith
  have hMaxTermNonneg : 0 ≤ max logCoeff 0 * (k * R ^ 2 * L1) := mul_nonneg (le_max_right _ _) (by positivity)
  have hKSqRLTwoNonneg : 0 ≤ k ^ 2 * R * L2 := mul_nonneg (by positivity) hL2
  linarith

end ZetaTheory.Probabilistic.LogBound
