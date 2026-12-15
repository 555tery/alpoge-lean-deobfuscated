/- Reading edition
Gives a closed natural-number form for the threshold parameter, proves its denominator is
at least two and the parameter positive, and bounds the initial tail threshold below one.
-/

import P.Arithmetic.S.StageSubmoduleDefinition
import P.Arithmetic.R.RecursiveBoundMonotonicityAndGrowthPart2

open scoped BigOperators
noncomputable section
namespace ArithmeticCore.ConstantTuple2

theorem theta_eq_inv_nat (k s : ℕ) (hk : 1 ≤ k) :
    errorThreshold2 k s = 1 / ((960 * k ^ 4 * (k ^ 2 + k) * (12 * k ^ 4) ^ (s - 1) : ℕ) : ℝ) := by
  have hkReal : (k : ℝ) ≠ 0 := by exact_mod_cast (show k ≠ 0 by omega)
  have hr : hEvalAux7 k / (k : ℝ) ^ 2 = 1 / (12 * (k : ℝ) ^ 4) := by unfold hEvalAux7; field_simp
  unfold errorThreshold2 growthScale quadraticFactor
  rw [if_neg one_ne_zero, hr, div_pow, one_pow]
  unfold hEvalAux7
  push_cast
  field_simp
  ring

theorem two_le_thetaDenom (k s : ℕ) (hk : 1 ≤ k) : 2 ≤
    960 * k ^ 4 * (k ^ 2 + k) * (12 * k ^ 4) ^ (s - 1) := by
  have h1 : 1 ≤ k ^ 4 := Nat.one_le_pow _ _ hk
  have h2 : 2 ≤ k ^ 2 + k := by nlinarith
  have h3 : 1 ≤ (12 * k ^ 4) ^ (s - 1) := Nat.one_le_pow _ _ (by omega)
  calc 2 ≤ 960 * 1 * 2 * 1 := by norm_num
    _ ≤ _ := Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul le_rfl h1) h2) h3

theorem auxScale_eq_mul_thetaDenom (k s : ℕ) (hk : 1 ≤ k) :
    depthScaleCeiling k s = k * (960 * k ^ 4 * (k ^ 2 + k) * (12 * k ^ 4) ^ (s - 1)) := by
  unfold depthScaleCeiling
  rw [theta_eq_inv_nat k s hk, one_div, div_inv_eq_mul, ← Nat.cast_mul, Nat.ceil_natCast]

theorem tailThreshold_zero_lt_one (k s : ℕ) (hk : 1 ≤ k) (hs : s ≤ k) : tailOffsetBound k s 0 < 1 := by
  have hk' : (1 : ℝ) ≤ k := by exact_mod_cast hk
  have hkReal : (0 : ℝ) < k := by linarith
  have hq : 0 < quadraticFactor k := by unfold quadraticFactor; positivity
  have hDivKSqEq : hEvalAux7 k / (k : ℝ) ^ 2 = 1 / (12 * (k : ℝ) ^ 4) := by unfold hEvalAux7; field_simp
  have hr0 : 0 ≤ hEvalAux7 k / (k : ℝ) ^ 2 := by rw [hDivKSqEq]; positivity
  have hKLeKPowFour : (k : ℝ) ≤ (k : ℝ) ^ 4 := by
    calc (k : ℝ) = k * 1 := by ring
      _ ≤ k * (k : ℝ) ^ 3 := by gcongr; exact one_le_pow₀ hk'
      _ = (k : ℝ) ^ 4 := by ring
  have hr1 : hEvalAux7 k / (k : ℝ) ^ 2 ≤ 1 := by
    rw [hDivKSqEq, div_le_one (by positivity)]; linarith
  have hKMulLeInvTwelve : (k : ℝ) * (hEvalAux7 k / (k : ℝ) ^ 2) ≤ 1 / 12 := by
    rw [hDivKSqEq, mul_one_div, div_le_div_iff₀ (by positivity) (by norm_num)]; linarith
  have hIocTermLe : ∀ i ∈ Finset.Ioc 0 s,
      growthScale k s i ≤ 1 / (4 * quadraticFactor k) * (hEvalAux7 k / (k : ℝ) ^ 2 + if i = s then 1 else 0) := by
    intro i hi
    rw [Finset.mem_Ioc] at hi
    unfold growthScale
    rw [if_neg (by omega)]
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    by_cases h : i = s
    · subst h; simp [hr0]
    · rw [if_neg h, add_zero]
      exact pow_le_of_le_one hr0 hr1 (by omega)
  have hsum : ∑ i ∈ Finset.Ioc 0 s, growthScale k s i ≤ 1 / (4 * quadraticFactor k) * (k * (hEvalAux7 k / (k : ℝ) ^ 2) + 1) := by
    refine (Finset.sum_le_sum hIocTermLe).trans ?_
    rw [← Finset.mul_sum, Finset.sum_add_distrib, Finset.sum_const, Nat.card_Ioc,
        Finset.sum_ite_eq']
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    have hs' : ((s - 0 : ℕ) : ℝ) ≤ k := by exact_mod_cast (by omega : s - 0 ≤ k)
    rw [nsmul_eq_mul]
    have := mul_le_mul_of_nonneg_right hs' hr0
    split_ifs <;> linarith
  have hProd : errorThreshold2 k s ≤ 1 / 2 := by
    rw [theta_eq_inv_nat k s hk]
    apply one_div_le_one_div_of_le (by norm_num)
    exact_mod_cast two_le_thetaDenom k s hk
  have hqs : quadraticFactor k * ∑ i ∈ Finset.Ioc 0 s, growthScale k s i ≤ (k * (hEvalAux7 k / (k : ℝ) ^ 2) + 1) / 4 := by
    calc _ ≤ quadraticFactor k * (1 / (4 * quadraticFactor k) * (k * (hEvalAux7 k / (k : ℝ) ^ 2) + 1)) :=
          mul_le_mul_of_nonneg_left hsum hq.le
      _ = _ := by field_simp
  unfold tailOffsetBound
  linarith

theorem theta_pos2 (k s : ℕ) (hk : 1 ≤ k) : 0 < errorThreshold2 k s := by
  have hX2 := two_le_thetaDenom k s hk
  have hCastProductPos : (0 : ℝ) < ((960 * k ^ 4 * (k ^ 2 + k) * (12 * k ^ 4) ^ (s - 1) : ℕ) : ℝ) := by
    exact_mod_cast (by omega : 0 < 960 * k ^ 4 * (k ^ 2 + k) * (12 * k ^ 4) ^ (s - 1))
  rw [theta_eq_inv_nat k s hk]
  exact one_div_pos.mpr hCastProductPos

end ArithmeticCore.ConstantTuple2
