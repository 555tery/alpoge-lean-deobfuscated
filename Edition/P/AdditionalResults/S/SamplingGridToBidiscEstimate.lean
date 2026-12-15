/- Reading edition
Combines periodic strip sampling and circle interpolation with explicit exponential
estimates to extend auxiliary function bounds from the sampling grid to a small bidisc.
-/

import Mathlib
import P.AdditionalResults.A.AuxiliaryFunctionAnalyticReduction
import P.AdditionalResults.A.AuxiliaryInterpolationParameterBounds
import P.AdditionalResults.A.AuxiliaryPolynomialByPigeonhole
import P.AdditionalResults.P.PeriodicStripSamplingEstimate
import P.AdditionalResults.C.CircleNodeInterpolationBound

set_option autoImplicit false
set_option maxSynthPendingDepth 3

noncomputable section

namespace CyclicIsogenyBounds.PeriodMethod.PeriodData2

open CyclicIsogenyBounds.PeriodMethod

theorem le_exp_rho_of_polynomial_bound (ℓ : ℕ) (hℓ : 46000 ≤ ℓ) (x : ℝ) (hx : x ≤ 6 * 10 ^ 5 * (ℓ : ℝ) ^ 23) :
    x ≤ Real.exp (A.rho2 ℓ) := by
  have hL : (46000 : ℝ) ≤ (ℓ : ℝ) := by exact_mod_cast hℓ
  have h0 : (0 : ℝ) ≤ (ℓ : ℝ) := by linarith
  have h := Real.pow_div_factorial_le_exp (A.rho2 ℓ) (by unfold A.rho2; positivity) 20
  have hf : ((Nat.factorial 20 : ℕ) : ℝ) = 2432902008176640000 := by
    norm_num [Nat.factorial]
  rw [hf, A.rho2] at h
  have hPowSeventeenLe : (46000 : ℝ) ^ 17 ≤ (ℓ : ℝ) ^ 17 := pow_le_pow_left₀ (by norm_num) hL 17
  have h23 : 0 ≤ (ℓ : ℝ) ^ 23 := by positivity
  have e : ((ℓ : ℝ) ^ 2) ^ 20 = (ℓ : ℝ) ^ 23 * (ℓ : ℝ) ^ 17 := by ring
  rw [e] at h
  have : 6 * 10 ^ 5 * (ℓ : ℝ) ^ 23 ≤ (ℓ : ℝ) ^ 23 * (ℓ : ℝ) ^ 17 / 2432902008176640000 := by
    rw [le_div_iff₀ (by norm_num)]
    have := mul_le_mul_of_nonneg_left hPowSeventeenLe h23
    nlinarith
  unfold A.rho2
  linarith

theorem combined_interpolation_error_le (ℓ n1 : ℕ) (hℓ : 46000 ≤ ℓ) (hlo : 2 * A.rho2 ℓ * Compat ℓ / A.lambdaVar ℓ ≤ n1)
    (hhi : (n1 : ℝ) ≤ 3 * A.rho2 ℓ * Compat ℓ / A.lambdaVar ℓ) :
    5 * ((2 * Compat ℓ : ℕ) : ℝ) * (24 * n1 * A.firstErrorBound ℓ + 12 * (A.hSqLeCube ℓ + n1 * A.firstErrorBound ℓ *
      Real.exp (Real.pi * n1 * A.lambdaVar ℓ)) / Real.sinh (Real.pi * n1 * A.lambdaVar ℓ)) +
      4 * A.hSqLeCube ℓ * A.taggedConsistencyRows ℓ ^ (2 * Compat ℓ) ≤ Real.exp (-(14 / 10 * A.rho2 ℓ * Compat ℓ)) := by
  have hOneLe39 : 1 ≤ ℓ := by omega
  have hL : (46000 : ℝ) ≤ (ℓ : ℝ) := by exact_mod_cast hℓ
  rw [three_mul_rho_mul_order_div_lambda ℓ hOneLe39] at hhi
  have hY : 0 < A.lambdaVar ℓ := by unfold A.lambdaVar; positivity
  set q := A.rho2 ℓ * Compat ℓ with hq
  have hQEq : q = 2 * 10 ^ 5 * (ℓ : ℝ) ^ 30 := rho_mul_order ℓ
  have hQNonneg : 0 ≤ q := by rw [hQEq]; positivity
  have hTwiceQLe : 2 * q ≤ n1 * A.lambdaVar ℓ := by
    have := (div_le_iff₀ hY).mp hlo
    rw [hq]; linarith
  set x := Real.pi * n1 * A.lambdaVar ℓ with hx
  have hx2 : 2 * Real.pi * q ≤ x := by
    rw [hx, mul_assoc]
    nlinarith [Real.pi_pos]
  have hOneLeQ : 1 ≤ q := by
    rw [hQEq]
    have : (1 : ℝ) ≤ (ℓ : ℝ) ^ 30 := one_le_pow₀ (by linarith)
    nlinarith
  have hx1 : 1 ≤ x := by nlinarith [Real.pi_gt_three]
  have hex : 2 ≤ Real.exp x := by linarith [Real.add_one_le_exp x]
  have hS : Real.exp x / 4 ≤ Real.sinh x := by
    rw [Real.sinh_eq]
    have : Real.exp (-x) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith)
    linarith
  have hS0 : 0 < Real.sinh x := by linarith [Real.exp_pos x]
  have hNOneNonneg : (0 : ℝ) ≤ n1 := Nat.cast_nonneg n1
  have hε : A.firstErrorBound ℓ = Real.exp (-(3 * q)) := by rw [A.firstErrorBound, hq]; ring_nf
  have hScaledExpLe : A.hSqLeCube ℓ * Real.exp (-x) ≤ Real.exp (-(3 * q)) := by
    rw [A.hSqLeCube, ← Real.exp_add, Real.exp_le_exp, ← hq]
    nlinarith [Real.pi_gt_three]
  have hErrorBound21 : 24 * n1 * A.firstErrorBound ℓ + 12 * (A.hSqLeCube ℓ + n1 * A.firstErrorBound ℓ * Real.exp x) / Real.sinh x ≤
      (72 * n1 + 48) * Real.exp (-(3 * q)) := by
    have hinv : 1 / Real.sinh x ≤ 4 * Real.exp (-x) := by
      rw [div_le_iff₀ hS0, Real.exp_neg]
      have : Real.exp x * (Real.exp x)⁻¹ = 1 := mul_inv_cancel₀ (Real.exp_pos x).ne'
      nlinarith [Real.exp_pos x, inv_pos.mpr (Real.exp_pos x)]
    have hnum : 0 ≤ 12 * (A.hSqLeCube ℓ + n1 * A.firstErrorBound ℓ * Real.exp x) := by
      have : 0 < A.hSqLeCube ℓ := Real.exp_pos _
      have : 0 < A.firstErrorBound ℓ := Real.exp_pos _
      positivity
    have h1 : 12 * (A.hSqLeCube ℓ + n1 * A.firstErrorBound ℓ * Real.exp x) / Real.sinh x ≤
        12 * (A.hSqLeCube ℓ + n1 * A.firstErrorBound ℓ * Real.exp x) * (4 * Real.exp (-x)) := by
      rw [div_eq_mul_one_div]
      exact mul_le_mul_of_nonneg_left hinv hnum
    have h2 : Real.exp x * Real.exp (-x) = 1 := by rw [← Real.exp_add]; simp
    have e : 12 * (A.hSqLeCube ℓ + n1 * A.firstErrorBound ℓ * Real.exp x) * (4 * Real.exp (-x)) =
        48 * (A.hSqLeCube ℓ * Real.exp (-x)) + 48 * n1 * A.firstErrorBound ℓ * (Real.exp x * Real.exp (-x)) := by ring
    rw [e, h2] at h1
    rw [hε] at h1 ⊢
    nlinarith [Real.exp_pos (-(3 * q))]
  have hMr : A.hSqLeCube ℓ * A.taggedConsistencyRows ℓ ^ (2 * Compat ℓ) = Real.exp (-(15 / 10 * q)) := by
    rw [A.hSqLeCube, A.taggedConsistencyRows, ← Real.exp_nat_mul, ← Real.exp_add]
    congr 1
    rw [hq]
    push_cast
    ring
  set X := Real.exp (-(14 / 10 * A.rho2 ℓ * Compat ℓ)) with hX
  have hXPos : 0 < X := Real.exp_pos _
  have hExpNegThreeQFactor : Real.exp (-(3 * q)) = X * Real.exp (-(16 / 10 * q)) := by
    rw [hX, ← Real.exp_add]; congr 1; rw [hq]; ring
  have hExpNegThreeHalvesQFactor : Real.exp (-(15 / 10 * q)) = X * Real.exp (-(1 / 10 * q)) := by
    rw [hX, ← Real.exp_add]; congr 1; rw [hq]; ring
  have hT : ((Compat ℓ : ℕ) : ℝ) = 2 * 10 ^ 5 * (ℓ : ℝ) ^ 28 := by
    simp only [Compat, leftKer]; push_cast; ring
  have s1 : Real.exp (-(1 / 10 * q)) ≤ 1 / 8 := by
    rw [Real.exp_neg, inv_le_comm₀ (Real.exp_pos _) (by norm_num)]
    have := Real.add_one_le_exp (1 / 10 * q)
    rw [hQEq] at this ⊢
    have : (1 : ℝ) ≤ (ℓ : ℝ) ^ 30 := one_le_pow₀ (by linarith)
    norm_num
    nlinarith
  have s2 : 10 * ((Compat ℓ : ℕ) : ℝ) * (72 * n1 + 48) * Real.exp (-(16 / 10 * q)) ≤ 1 / 2 := by
    have hQuadraticLeExp := Real.quadratic_le_exp_of_nonneg hQNonneg
    have hExpQLe : Real.exp q ≤ Real.exp (16 / 10 * q) := Real.exp_le_exp.mpr (by linarith)
    rw [Real.exp_neg, ← div_eq_mul_inv, div_le_iff₀ (Real.exp_pos _)]
    have hProductLeQuarterQSq : 10 * ((Compat ℓ : ℕ) : ℝ) * (72 * n1 + 48) ≤ 1 / 2 * (q ^ 2 / 2) := by
      rw [hT, hQEq]
      have h23 : (1 : ℝ) ≤ (ℓ : ℝ) ^ 23 := one_le_pow₀ (by linarith)
      have hn : 72 * (n1 : ℝ) + 48 ≤ 43200048 * (ℓ : ℝ) ^ 23 := by nlinarith
      have hPowNineLe : (46000 : ℝ) ^ 9 ≤ (ℓ : ℝ) ^ 9 := pow_le_pow_left₀ (by norm_num) hL 9
      have hPowTwentyEightNonneg : 0 ≤ (ℓ : ℝ) ^ 28 := by positivity
      have hPowFiftyOneNonneg : 0 ≤ (ℓ : ℝ) ^ 51 := by positivity
      calc 10 * (2 * 10 ^ 5 * (ℓ : ℝ) ^ 28) * (72 * n1 + 48)
          ≤ 10 * (2 * 10 ^ 5 * (ℓ : ℝ) ^ 28) * (43200048 * (ℓ : ℝ) ^ 23) :=
            mul_le_mul_of_nonneg_left hn (by positivity)
        _ = 86400096 * 10 ^ 6 * (ℓ : ℝ) ^ 51 := by ring
        _ ≤ 10 ^ 10 * 46000 ^ 9 * (ℓ : ℝ) ^ 51 :=
            mul_le_mul_of_nonneg_right (by norm_num) hPowFiftyOneNonneg
        _ = 10 ^ 10 * ((ℓ : ℝ) ^ 51 * 46000 ^ 9) := by ring
        _ ≤ 10 ^ 10 * ((ℓ : ℝ) ^ 51 * (ℓ : ℝ) ^ 9) :=
            mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hPowNineLe hPowFiftyOneNonneg) (by norm_num)
        _ = 1 / 2 * ((2 * 10 ^ 5 * (ℓ : ℝ) ^ 30) ^ 2 / 2) := by ring
    linarith
  have hCastTwice : ((2 * Compat ℓ : ℕ) : ℝ) = 2 * ((Compat ℓ : ℕ) : ℝ) := by push_cast; ring
  rw [hCastTwice, mul_assoc 4, hMr, hExpNegThreeHalvesQFactor]
  have hCastNonneg : 0 ≤ ((Compat ℓ : ℕ) : ℝ) := Nat.cast_nonneg _
  have hlhs : 5 * (2 * ((Compat ℓ : ℕ) : ℝ)) *
      (24 * n1 * A.firstErrorBound ℓ + 12 * (A.hSqLeCube ℓ + n1 * A.firstErrorBound ℓ * Real.exp x) / Real.sinh x) ≤
      X * (10 * ((Compat ℓ : ℕ) : ℝ) * (72 * n1 + 48) * Real.exp (-(16 / 10 * q))) := by
    calc 5 * (2 * ((Compat ℓ : ℕ) : ℝ)) *
          (24 * n1 * A.firstErrorBound ℓ + 12 * (A.hSqLeCube ℓ + n1 * A.firstErrorBound ℓ * Real.exp x) / Real.sinh x)
        ≤ 5 * (2 * ((Compat ℓ : ℕ) : ℝ)) * ((72 * n1 + 48) * Real.exp (-(3 * q))) :=
          mul_le_mul_of_nonneg_left hErrorBound21 (by positivity)
      _ = X * (10 * ((Compat ℓ : ℕ) : ℝ) * (72 * n1 + 48) * Real.exp (-(16 / 10 * q))) := by
          rw [hExpNegThreeQFactor]; ring
  have : X * (10 * ((Compat ℓ : ℕ) : ℝ) * (72 * n1 + 48) * Real.exp (-(16 / 10 * q))) +
      4 * (X * Real.exp (-(1 / 10 * q))) ≤ X := by
    have a := mul_le_mul_of_nonneg_left s2 hXPos.le
    have b := mul_le_mul_of_nonneg_left s1 hXPos.le
    linarith
  linarith

theorem grid_to_bidisc_of_interpolation (h1s : A.PeriodicStripSamplingBound) (hSecondCond4 : A.CircleInterpolationBound) (h3f : A.AuxiliaryFunctionAnalyticBounds) : A.GridToBidiscBound := by
  intro l Λ ℓ K1 _ _ ι l1 r H n1 hodd hlo hhi F hFCondition hFAux hg t s ht hs
  have hℓ := H.hEllLarge
  have hOneLe39 : 1 ≤ ℓ := by omega
  have hL : (46000 : ℝ) ≤ (ℓ : ℝ) := by exact_mod_cast hℓ
  obtain ⟨hdt, hds, hper, hFunctionBound⟩ := h3f l Λ ℓ K1 ι l1 r H F hFCondition hFAux
  have hOneLeLambda : 1 ≤ A.lambdaVar ℓ := by
    unfold A.lambdaVar
    exact one_le_pow₀ (by linarith)
  have hNOneLower := hlo
  rw [two_mul_rho_mul_order_div_lambda ℓ hOneLe39] at hNOneLower
  have hNOneUpper := hhi
  rw [three_mul_rho_mul_order_div_lambda ℓ hOneLe39] at hNOneUpper
  have hn1 : (1 : ℝ) ≤ n1 := by
    have : (1 : ℝ) ≤ (ℓ : ℝ) ^ 23 := one_le_pow₀ (by linarith)
    nlinarith
  have hInvNOneLeLambda : 1 / (n1 : ℝ) ≤ A.lambdaVar ℓ := by
    have : 1 / (n1 : ℝ) ≤ 1 := by rw [div_le_one (by linarith)]; exact hn1
    linarith
  have hRadiusPos : 0 < A.taggedConsistencyRows ℓ := Real.exp_pos _
  have hRadiusLeInvNOne : A.taggedConsistencyRows ℓ ≤ 1 / (n1 : ℝ) := by
    have h := le_exp_rho_of_polynomial_bound ℓ hℓ n1 hNOneUpper
    rw [A.taggedConsistencyRows, Real.exp_neg, ← one_div]
    exact one_div_le_one_div_of_le (by linarith) h
  have hrr1 : A.taggedConsistencyRows ℓ ≤ 1 / 2 := by
    rw [A.taggedConsistencyRows]
    have hr1 : 1 ≤ A.rho2 ℓ := by
      unfold A.rho2
      exact one_le_pow₀ (by linarith)
    have h2 : 2 ≤ Real.exp 1 := by linarith [Real.add_one_le_exp 1]
    have h3 : Real.exp (-A.rho2 ℓ) ≤ Real.exp (-1) := Real.exp_le_exp.mpr (by linarith)
    have h4 : Real.exp (-1) ≤ 1 / 2 := by
      rw [Real.exp_neg, inv_le_comm₀ (Real.exp_pos _) (by norm_num)]
      norm_num
      exact h2
    linarith
  have hε0 : 0 ≤ A.firstErrorBound ℓ := (Real.exp_pos _).le
  have hx0 : 0 < Real.pi * n1 * A.lambdaVar ℓ := by
    have := Real.pi_pos
    positivity
  have hErrorBound21 : 0 ≤ 24 * n1 * A.firstErrorBound ℓ + 12 * (A.hSqLeCube ℓ + n1 * A.firstErrorBound ℓ *
      Real.exp (Real.pi * n1 * A.lambdaVar ℓ)) / Real.sinh (Real.pi * n1 * A.lambdaVar ℓ) := by
    have hS := Real.sinh_pos_iff.mpr hx0
    have hM : 0 < A.hSqLeCube ℓ := Real.exp_pos _
    apply add_nonneg (by positivity)
    apply div_nonneg _ hS.le
    positivity
  have hStripBound : ∀ k : ℕ, k < 2 * Compat ℓ → ∀ t' : ℂ, |t'.im| ≤ 1 / (n1 : ℝ) →
      ‖A.auxiliaryFunction Λ ℓ F t' ((A.taggedConsistencyRows ℓ : ℂ) * Complex.exp (2 * (Real.pi : ℂ) * Complex.I * (k : ℂ) /
        ((2 * Compat ℓ : ℕ) : ℂ)))‖ ≤
      24 * n1 * A.firstErrorBound ℓ + 12 * (A.hSqLeCube ℓ + n1 * A.firstErrorBound ℓ * Real.exp (Real.pi * n1 * A.lambdaVar ℓ)) /
        Real.sinh (Real.pi * n1 * A.lambdaVar ℓ) := by
    intro k hk t' ht'
    have hsk := circle_sample_norm_le_one ℓ (2 * Compat ℓ) k
    exact h1s (fun t => A.auxiliaryFunction Λ ℓ F t ((A.taggedConsistencyRows ℓ : ℂ) * Complex.exp (2 * (Real.pi : ℂ) *
      Complex.I * (k : ℂ) / ((2 * Compat ℓ : ℕ) : ℂ)))) (A.lambdaVar ℓ) (A.hSqLeCube ℓ) (A.firstErrorBound ℓ) n1 hodd hInvNOneLeLambda hε0
      (hdt _ hsk) (fun t _ => hper t _) (fun t ht => hFunctionBound t _ ht hsk)
      (fun j hj => hg j hj k hk) t' ht'
  have hImBound : |t.im| ≤ 1 / (n1 : ℝ) := (Complex.abs_im_le_norm t).trans (ht.trans hRadiusLeInvNOne)
  have htY : |t.im| ≤ A.lambdaVar ℓ := hImBound.trans hInvNOneLeLambda
  have hTwiceOrderPos : 0 < 2 * Compat ℓ := by unfold Compat leftKer; positivity
  have hSectionBound := hSecondCond4 (fun s => A.auxiliaryFunction Λ ℓ F t s) (A.hSqLeCube ℓ) _ (A.taggedConsistencyRows ℓ) (2 * Compat ℓ) hTwiceOrderPos hRadiusPos hrr1 hErrorBound21
    (hds t htY) (fun s hs => hFunctionBound t s htY hs) (fun j hj => hStripBound j hj t hImBound) s hs
  exact hSectionBound.trans (combined_interpolation_error_le ℓ n1 hℓ hlo hhi)

theorem grid_to_bidisc_bound (h3f : A.AuxiliaryFunctionAnalyticBounds) : A.GridToBidiscBound :=
  grid_to_bidisc_of_interpolation CyclicIsogenyBounds.PeriodMethod.periodic_strip_sampling_bound CyclicIsogenyBounds.PeriodMethod.circle_interpolation_bound h3f

end CyclicIsogenyBounds.PeriodMethod.PeriodData2
