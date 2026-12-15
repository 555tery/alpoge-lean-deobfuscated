/- Reading edition
Establishes explicit numerical inequalities showing the triple exponential constant
dominates the threshold denominators, depth bounds, logarithmic terms and growth
quantities, assembling the full constant statement.
-/

import P.Arithmetic.C.ConstantTupleReductionStatements
import P.Arithmetic.R.RecursiveBoundMonotonicityAndGrowth

open scoped BigOperators
noncomputable section
namespace ArithmeticCore.ConstantTuple2

theorem lt_two_pow_self3 (k : ℕ) : k < 2 ^ k := Nat.lt_two_pow_self

theorem sq_le_two_mul_two_pow : ∀ k : ℕ, k * k ≤ 2 * 2 ^ k
  | 0 => by norm_num
  | 1 => by norm_num
  | 2 => by norm_num
  | 3 => by norm_num
  | k + 4 => by
    have ih := sq_le_two_mul_two_pow (k + 3)
    rw [pow_succ]
    nlinarith

theorem mul_three_pow_add_lt_tower (k a b : ℕ) (hk : 1 ≤ k) (ha : a ≤ 1024 * (2 ^ k) ^ 3)
    (hb : b ≤ 1024 * (2 ^ k) ^ 6) : a * 3 ^ (k * k) + b < 2 ^ 2 ^ (k + 4) := by
  have hTwoLeTwoPow : 2 ≤ 2 ^ k := by
    calc 2 = 2 ^ 1 := by norm_num
      _ ≤ 2 ^ k := Nat.pow_le_pow_right (by norm_num) hk
  have hAuxK2 := sq_le_two_mul_two_pow k
  have hP : 3 ^ (k * k) ≤ 2 ^ (4 * 2 ^ k) := by
    calc 3 ^ (k * k) ≤ 4 ^ (k * k) := Nat.pow_le_pow_left (by norm_num) _
      _ = 2 ^ (2 * (k * k)) := by rw [show (4:ℕ) = 2 ^ 2 by norm_num, ← pow_mul]
      _ ≤ 2 ^ (4 * 2 ^ k) := Nat.pow_le_pow_right (by norm_num) (by omega)
  have hCubeLe14 : (2 ^ k) ^ 3 ≤ 2 ^ (4 * 2 ^ k) := by
    calc (2 ^ k) ^ 3 ≤ (2 ^ 2 ^ k) ^ 3 := Nat.pow_le_pow_left (lt_two_pow_self3 _).le _
      _ = 2 ^ (2 ^ k * 3) := by rw [pow_mul]
      _ ≤ 2 ^ (4 * 2 ^ k) := Nat.pow_le_pow_right (by norm_num) (by omega)
  have hY : 256 ≤ 2 ^ (4 * 2 ^ k) := by
    calc 256 = 2 ^ 8 := by norm_num
      _ ≤ 2 ^ (4 * 2 ^ k) := Nat.pow_le_pow_right (by norm_num) (by omega)
  have hL : 2 ^ 2 ^ (k + 4) = (2 ^ (4 * 2 ^ k)) ^ 4 := by
    rw [← pow_mul]; congr 1; rw [pow_add]; ring
  rw [hL]
  set Y := 2 ^ (4 * 2 ^ k) with hYDef
  set w := 2 ^ k with hw
  have h1 : a * 3 ^ (k * k) ≤ 1024 * Y ^ 2 := by
    calc a * 3 ^ (k * k) ≤ (1024 * w ^ 3) * Y := Nat.mul_le_mul ha hP
      _ ≤ (1024 * Y) * Y := Nat.mul_le_mul (Nat.mul_le_mul le_rfl hCubeLe14) le_rfl
      _ = 1024 * Y ^ 2 := by ring
  have h2 : b ≤ 1024 * Y ^ 2 := by
    calc b ≤ 1024 * w ^ 6 := hb
      _ = 1024 * (w ^ 3) ^ 2 := by ring
      _ ≤ 1024 * Y ^ 2 := Nat.mul_le_mul le_rfl (Nat.pow_le_pow_left hCubeLe14 2)
  have h3 : 2048 * Y ^ 2 < Y ^ 4 := by
    have h4 : 65536 ≤ Y ^ 2 := by nlinarith
    have : Y ^ 4 = Y ^ 2 * Y ^ 2 := by ring
    rw [this]; nlinarith
  linarith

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

theorem thetaDenom_le_two_pow (k s : ℕ) (hs : s ≤ k) :
    960 * k ^ 4 * (k ^ 2 + k) * (12 * k ^ 4) ^ (s - 1) ≤ 2 ^ (4 * k ^ 2 + 10 * k + 11) := by
  have hw := (lt_two_pow_self3 k).le
  have h4 : k ^ 4 ≤ 2 ^ (4 * k) := by
    calc k ^ 4 ≤ (2 ^ k) ^ 4 := Nat.pow_le_pow_left hw 4
      _ = 2 ^ (4 * k) := by rw [← pow_mul, mul_comm]
  have h2 : k ^ 2 + k ≤ 2 ^ (2 * k + 1) := by
    have ha : k ^ 2 ≤ 2 ^ (2 * k) := by
      calc k ^ 2 ≤ (2 ^ k) ^ 2 := Nat.pow_le_pow_left hw 2
        _ = 2 ^ (2 * k) := by rw [← pow_mul, mul_comm]
    have hb : k ≤ 2 ^ (2 * k) := hw.trans (Nat.pow_le_pow_right (by norm_num) (by omega))
    calc k ^ 2 + k ≤ 2 * 2 ^ (2 * k) := by omega
      _ = 2 ^ (2 * k + 1) := by rw [pow_succ]; ring
  have h12 : 12 * k ^ 4 ≤ 2 ^ (4 * k + 4) := by
    calc 12 * k ^ 4 ≤ 16 * 2 ^ (4 * k) := by omega
      _ = 2 ^ (4 * k + 4) := by rw [pow_add]; ring
  have hPolyPowLe : (12 * k ^ 4) ^ (s - 1) ≤ 2 ^ ((4 * k + 4) * k) := by
    rw [pow_mul]
    calc (12 * k ^ 4) ^ (s - 1) ≤ (2 ^ (4 * k + 4)) ^ (s - 1) := Nat.pow_le_pow_left h12 _
      _ ≤ (2 ^ (4 * k + 4)) ^ k := Nat.pow_le_pow_right (by positivity) (by omega)
  calc 960 * k ^ 4 * (k ^ 2 + k) * (12 * k ^ 4) ^ (s - 1)
      ≤ 2 ^ 10 * 2 ^ (4 * k) * 2 ^ (2 * k + 1) * 2 ^ ((4 * k + 4) * k) :=
        Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (by norm_num) h4) h2) hPolyPowLe
    _ = 2 ^ (4 * k ^ 2 + 10 * k + 11) := by
        rw [← pow_add, ← pow_add, ← pow_add]; congr 1; ring

theorem two_le_thetaDenom (k s : ℕ) (hk : 1 ≤ k) : 2 ≤ 960 * k ^ 4 * (k ^ 2 + k) * (12 * k ^ 4) ^ (s - 1) := by
  have h1 : 1 ≤ k ^ 4 := Nat.one_le_pow _ _ hk
  have h2 : 2 ≤ k ^ 2 + k := by nlinarith
  have h3 : 1 ≤ (12 * k ^ 4) ^ (s - 1) := Nat.one_le_pow _ _ (by omega)
  calc 2 ≤ 960 * 1 * 2 * 1 := by norm_num
    _ ≤ _ := Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul le_rfl h1) h2) h3

theorem auxScale_eq_mul_thetaDenom (k s : ℕ) (hk : 1 ≤ k) :
    depthScaleCeiling k s = k * (960 * k ^ 4 * (k ^ 2 + k) * (12 * k ^ 4) ^ (s - 1)) := by
  unfold depthScaleCeiling
  rw [theta_eq_inv_nat k s hk, one_div, div_inv_eq_mul, ← Nat.cast_mul, Nat.ceil_natCast]

theorem depthBound_le_two_pow (d n k s : ℕ) (hk : 1 ≤ k) (hs : s ≤ k) (hd : d ≤ k) (hn : n ≤ k) :
    hRename2 d n k s ≤ 2 ^ ((k + (4 * k ^ 2 + 10 * k + 11) + 4) * 3 ^ (k * k)) := by
  have h1 : hRename2 d n k s ≤ recursiveBound (k * k) (depthScaleCeiling k s) :=
    recursive_bound_statement_holds.1 (n * d) (k * k) (depthScaleCeiling k s) (depthScaleCeiling k s) (Nat.mul_le_mul hn hd) le_rfl
  have h2 := recursive_bound_statement_holds.2 (k * k) (depthScaleCeiling k s)
  have hX := thetaDenom_le_two_pow k s hs
  have hw := (lt_two_pow_self3 k).le
  have h3 : 8 * depthScaleCeiling k s + 8 ≤ 2 ^ (k + (4 * k ^ 2 + 10 * k + 11) + 4) := by
    rw [auxScale_eq_mul_thetaDenom k s hk]
    have hA : k * (960 * k ^ 4 * (k ^ 2 + k) * (12 * k ^ 4) ^ (s - 1)) ≤ 2 ^ (k + (4 * k ^ 2 + 10 * k + 11)) := by
      rw [pow_add]; exact Nat.mul_le_mul hw hX
    have hOneLeTwoPow : 1 ≤ 2 ^ (k + (4 * k ^ 2 + 10 * k + 11)) := Nat.one_le_two_pow
    have hE : 2 ^ (k + (4 * k ^ 2 + 10 * k + 11) + 4) = 16 * 2 ^ (k + (4 * k ^ 2 + 10 * k + 11)) := by
      rw [pow_add]; ring
    omega
  calc hRename2 d n k s ≤ (8 * depthScaleCeiling k s + 8) ^ 3 ^ (k * k) := h1.trans h2
    _ ≤ (2 ^ (k + (4 * k ^ 2 + 10 * k + 11) + 4)) ^ 3 ^ (k * k) := Nat.pow_le_pow_left h3 _
    _ = _ := by rw [← pow_mul]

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
    rw [← Finset.mul_sum, Finset.sum_add_distrib, Finset.sum_const, Nat.card_Ioc, Finset.sum_ite_eq']
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    have hs' : ((s - 0 : ℕ) : ℝ) ≤ k := by exact_mod_cast (by omega : s - 0 ≤ k)
    rw [nsmul_eq_mul]
    have := mul_le_mul_of_nonneg_right hs' hr0
    split_ifs <;> linarith
  have hThetaLeHalf : errorThreshold2 k s ≤ 1 / 2 := by
    rw [theta_eq_inv_nat k s hk]
    apply one_div_le_one_div_of_le (by norm_num)
    exact_mod_cast two_le_thetaDenom k s hk
  have hqs : quadraticFactor k * ∑ i ∈ Finset.Ioc 0 s, growthScale k s i ≤ (k * (hEvalAux7 k / (k : ℝ) ^ 2) + 1) / 4 := by
    calc _ ≤ quadraticFactor k * (1 / (4 * quadraticFactor k) * (k * (hEvalAux7 k / (k : ℝ) ^ 2) + 1)) :=
          mul_le_mul_of_nonneg_left hsum hq.le
      _ = _ := by field_simp
  unfold tailOffsetBound
  linarith

theorem stageGrowth_top_le_two_pow (k s : ℕ) (hk : 1 ≤ k) (hs : s ≤ k) :
    baseSet2 k s s ≤ (2 : ℝ) ^ ((4 * k + 3) * (k + 1) + (4 * k ^ 2 + 10 * k + 11)) := by
  have hkReal : (k : ℝ) ≠ 0 := by exact_mod_cast (show k ≠ 0 by omega)
  have hkOneLe : (1 : ℝ) ≤ k := by exact_mod_cast hk
  have he : (k : ℝ) ^ 2 / (3 * hEvalAux7 k) = 4 * (k : ℝ) ^ 4 := by unfold hEvalAux7; field_simp; ring
  have hc : growthScale k s 1 * hEvalAux7 k = 20 * (k : ℝ) ^ 2 * errorThreshold2 k s := by unfold errorThreshold2; field_simp
  have hDenomPos2 : (0 : ℝ) < ((960 * k ^ 4 * (k ^ 2 + k) * (12 * k ^ 4) ^ (s - 1) : ℕ) : ℝ) := by
    have := two_le_thetaDenom k s hk
    exact_mod_cast (by omega : 0 < 960 * k ^ 4 * (k ^ 2 + k) * (12 * k ^ 4) ^ (s - 1))
  unfold baseSet2
  rw [he, hc, theta_eq_inv_nat k s hk]
  have h1 : (4 * (k : ℝ) ^ 4 + 2) ^ (s + 1) /
      (20 * (k : ℝ) ^ 2 * (1 / ((960 * k ^ 4 * (k ^ 2 + k) * (12 * k ^ 4) ^ (s - 1) : ℕ) : ℝ))) =
      (4 * (k : ℝ) ^ 4 + 2) ^ (s + 1) * ((960 * k ^ 4 * (k ^ 2 + k) * (12 * k ^ 4) ^ (s - 1) : ℕ) : ℝ) /
        (20 * (k : ℝ) ^ 2) := by
    field_simp
  rw [h1]
  refine (div_le_self (by positivity) (by nlinarith)).trans ?_
  have hN : (4 * k ^ 4 + 2) ^ (s + 1) * (960 * k ^ 4 * (k ^ 2 + k) * (12 * k ^ 4) ^ (s - 1)) ≤
      2 ^ ((4 * k + 3) * (k + 1) + (4 * k ^ 2 + 10 * k + 11)) := by
    rw [pow_add (2 : ℕ) ((4 * k + 3) * (k + 1))]
    refine Nat.mul_le_mul ?_ (thetaDenom_le_two_pow k s hs)
    have hw := (lt_two_pow_self3 k).le
    have h4 : 4 * k ^ 4 + 2 ≤ 2 ^ (4 * k + 3) := by
      have : k ^ 4 ≤ 2 ^ (4 * k) := by
        calc k ^ 4 ≤ (2 ^ k) ^ 4 := Nat.pow_le_pow_left hw 4
          _ = 2 ^ (4 * k) := by rw [← pow_mul, mul_comm]
      have : 1 ≤ 2 ^ (4 * k) := Nat.one_le_two_pow
      calc 4 * k ^ 4 + 2 ≤ 8 * 2 ^ (4 * k) := by omega
        _ = 2 ^ (4 * k + 3) := by rw [pow_add]; ring
    rw [pow_mul]
    calc (4 * k ^ 4 + 2) ^ (s + 1) ≤ (2 ^ (4 * k + 3)) ^ (s + 1) := Nat.pow_le_pow_left h4 _
      _ ≤ (2 ^ (4 * k + 3)) ^ (k + 1) := Nat.pow_le_pow_right (by positivity) (by omega)
  exact_mod_cast hN

theorem exponent_succ_lt_tower (k : ℕ) (hk : 1 ≤ k) : 4 * k ^ 2 + 10 * k + 11 + 1 < 2 ^ 2 ^ (k + 4) := by
  have hSixthPowLe : (k + 1) ^ 6 ≤ (2 ^ k) ^ 6 := Nat.pow_le_pow_left (lt_two_pow_self3 k) 6
  have topGram := Nat.zero_le (k ^ 2)
  have hCubeNonneg3 := Nat.zero_le (k ^ 3)
  have hFourthNonneg2 := Nat.zero_le (k ^ 4)
  have hFifthNonneg := Nat.zero_le (k ^ 5)
  have hSixthNonneg := Nat.zero_le (k ^ 6)
  have := mul_three_pow_add_lt_tower k 0 (4 * k ^ 2 + 10 * k + 11 + 1) hk (by simp) (by nlinarith)
  simpa using this

theorem combined_exponent_lt_tower (k : ℕ) (hk : 1 ≤ k) : (4 * k + 3) * (k + 1) + (4 * k ^ 2 + 10 * k + 11) +
    (4 * k ^ 2 + 10 * k + 11 + 1) * ((4 * k ^ 2 + 2 * k + 1) * k) < 2 ^ 2 ^ (k + 4) := by
  have hSixthPowLe : (k + 1) ^ 6 ≤ (2 ^ k) ^ 6 := Nat.pow_le_pow_left (lt_two_pow_self3 k) 6
  have topGram := Nat.zero_le (k ^ 2)
  have hCubeNonneg3 := Nat.zero_le (k ^ 3)
  have hFourthNonneg2 := Nat.zero_le (k ^ 4)
  have hFifthNonneg := Nat.zero_le (k ^ 5)
  have hSixthNonneg := Nat.zero_le (k ^ 6)
  have := mul_three_pow_add_lt_tower k 0 ((4 * k + 3) * (k + 1) + (4 * k ^ 2 + 10 * k + 11) +
    (4 * k ^ 2 + 10 * k + 11 + 1) * ((4 * k ^ 2 + 2 * k + 1) * k)) hk (by simp) (by nlinarith)
  simpa using this

theorem depthExponent_mul_lt_tower (k : ℕ) (hk : 1 ≤ k) :
    (k + (4 * k ^ 2 + 10 * k + 11) + 4) * (2 * k + 5) * 3 ^ (k * k) < 2 ^ 2 ^ (k + 4) := by
  have hCubeLe14 : (k + 1) ^ 3 ≤ (2 ^ k) ^ 3 := Nat.pow_le_pow_left (lt_two_pow_self3 k) 3
  have topGram := Nat.zero_le (k ^ 2)
  have hCubeNonneg3 := Nat.zero_le (k ^ 3)
  have := mul_three_pow_add_lt_tower k ((k + (4 * k ^ 2 + 10 * k + 11) + 4) * (2 * k + 5)) 0 hk (by nlinarith) (by simp)
  simpa using this

theorem linear_add_two_pow_lt_tower (k : ℕ) (hk : 1 ≤ k) : 5 * k + 4 + 2 ^ (k + 4) < 2 ^ 2 ^ (k + 4) := by
  have hw := lt_two_pow_self3 k
  have hTwoPowAddFour : 2 ^ (k + 4) = 16 * 2 ^ k := by rw [pow_add]; ring
  have h1 : 2 ^ k ≤ (2 ^ k) ^ 6 := Nat.le_self_pow (by norm_num) _
  have := mul_three_pow_add_lt_tower k 0 (5 * k + 4 + 2 ^ (k + 4)) hk (by simp) (by rw [hTwoPowAddFour]; omega)
  simpa using this

theorem constantSize_cast_eq (k : ℕ) : (importedConstantSizeC k : ℝ) = (2 : ℝ) ^ (2 ^ 2 ^ (k + 4)) := by simp [importedConstantSizeC]

theorem stageGrowth_div_lt_theta_pow (k s : ℕ) (hk : 1 ≤ k) (hs : s ≤ k) :
    baseSet2 k s s / importedConstantSizeC k < (errorThreshold2 k s / 2) ^ ((4 * k ^ 2 + 2 * k + 1) * k) := by
  have hXD := thetaDenom_le_two_pow k s hs
  have hThetaLeHalf := theta_eq_inv_nat k s hk
  have E2 := combined_exponent_lt_tower k hk
  have hθ : (1 : ℝ) / 2 ^ (4 * k ^ 2 + 10 * k + 11 + 1) ≤ errorThreshold2 k s / 2 := by
    rw [hThetaLeHalf, pow_succ, div_div]
    apply one_div_le_one_div_of_le (by positivity)
    have : ((960 * k ^ 4 * (k ^ 2 + k) * (12 * k ^ 4) ^ (s - 1) : ℕ) : ℝ) ≤ 2 ^ (4 * k ^ 2 + 10 * k + 11) := by
      exact_mod_cast hXD
    linarith
  rw [div_lt_iff₀ (by rw [constantSize_cast_eq]; positivity)]
  calc baseSet2 k s s ≤ (2 : ℝ) ^ ((4 * k + 3) * (k + 1) + (4 * k ^ 2 + 10 * k + 11)) := stageGrowth_top_le_two_pow k s hk hs
    _ < ((1 : ℝ) / 2 ^ (4 * k ^ 2 + 10 * k + 11 + 1)) ^ ((4 * k ^ 2 + 2 * k + 1) * k) *
          (2 : ℝ) ^ (2 ^ 2 ^ (k + 4)) := by
        rw [div_pow, one_pow, ← pow_mul, div_mul_eq_mul_div, one_mul, lt_div_iff₀ (by positivity),
          ← pow_add]
        exact pow_lt_pow_right₀ (by norm_num) E2
    _ ≤ (errorThreshold2 k s / 2) ^ ((4 * k ^ 2 + 2 * k + 1) * k) * (importedConstantSizeC k : ℝ) := by
        rw [constantSize_cast_eq]; gcongr

theorem two_le_theta_mul_constant (k s : ℕ) (hk : 1 ≤ k) (hs : s ≤ k) : 2 ≤ errorThreshold2 k s * importedConstantSizeC k := by
  have hXD := thetaDenom_le_two_pow k s hs
  have hX2 := two_le_thetaDenom k s hk
  have hKPow := exponent_succ_lt_tower k hk
  have hDenomPos2 : (0 : ℝ) < ((960 * k ^ 4 * (k ^ 2 + k) * (12 * k ^ 4) ^ (s - 1) : ℕ) : ℝ) := by
    exact_mod_cast (by omega : 0 < 960 * k ^ 4 * (k ^ 2 + k) * (12 * k ^ 4) ^ (s - 1))
  rw [theta_eq_inv_nat k s hk, div_mul_eq_mul_div, one_mul, le_div_iff₀ hDenomPos2]
  have hN : 2 * (960 * k ^ 4 * (k ^ 2 + k) * (12 * k ^ 4) ^ (s - 1)) ≤ importedConstantSizeC k := by
    calc 2 * (960 * k ^ 4 * (k ^ 2 + k) * (12 * k ^ 4) ^ (s - 1))
        ≤ 2 * 2 ^ (4 * k ^ 2 + 10 * k + 11) := Nat.mul_le_mul le_rfl hXD
      _ = 2 ^ (4 * k ^ 2 + 10 * k + 11 + 1) := by rw [pow_succ]; ring
      _ ≤ 2 ^ 2 ^ 2 ^ (k + 4) := Nat.pow_le_pow_right (by norm_num) hKPow.le
  exact_mod_cast hN

theorem exponent_auxiliary_bounds (k : ℕ) (hk : 1 ≤ k) :
    3 * k + 4 ≤ k + (4 * k ^ 2 + 10 * k + 11) + 4 ∧
    (k + 1) * (2 * k + 2) ≤ k + (4 * k ^ 2 + 10 * k + 11) + 4 ∧
    k + 1 ≤ 12 * k ^ 3 ∧ 3 ≤ k + (4 * k ^ 2 + 10 * k + 11) + 4 ∧
    (4 * k ^ 2 + 2 * k + 1) * k ≤ 12 * k ^ 3 := by
  have h1 : k ≤ k ^ 3 := Nat.le_self_pow (by norm_num) k
  have h2 : k ^ 2 ≤ k ^ 3 := Nat.pow_le_pow_right hk (by norm_num)
  refine ⟨by nlinarith, by nlinarith, by omega, by omega, by nlinarith⟩

theorem cubic_le_two_pow (k : ℕ) : 12 * k ^ 3 ≤ 2 ^ (3 * k + 4) := by
  have a : k ^ 3 ≤ 2 ^ (3 * k) := by
    calc k ^ 3 ≤ (2 ^ k) ^ 3 := Nat.pow_le_pow_left (lt_two_pow_self3 k).le 3
      _ = 2 ^ (3 * k) := by rw [← pow_mul, mul_comm]
  calc 12 * k ^ 3 ≤ 16 * 2 ^ (3 * k) := by omega
    _ = 2 ^ (3 * k + 4) := by rw [pow_add]; ring

theorem tower_absorbs_bounds (k g e : ℕ) (hk : 1 ≤ k) (hg : g ≤ 2 ^ e) (hExpLarge : 3 * k + 4 ≤ e)
    (hExpLower2 : (k + 1) * (2 * k + 2) ≤ e) (he : e * (2 * k + 5) < 2 ^ 2 ^ (k + 4)) :
    g < importedConstantSizeC k ∧ ((k + 1) * ((g + 2) * (k + 1)) + 2) * (12 * k ^ 3) ≤ importedConstantSizeC k ∧
    (k + 2) ^ (2 * k + 2) * ((g + 2) ^ k + 8) ≤ importedConstantSizeC k := by
  obtain ⟨H, hH⟩ : ∃ H, H = 2 ^ e := ⟨_, rfl⟩
  rw [← hH] at hg
  have hHL : H ^ (2 * k + 5) ≤ importedConstantSizeC k := by
    rw [hH, ← pow_mul]
    exact Nat.pow_le_pow_right (by norm_num) he.le
  have heLtTower : e < 2 ^ 2 ^ (k + 4) := by
    have : e ≤ e * (2 * k + 5) := Nat.le_mul_of_pos_right e (by omega)
    omega
  have hHGe8 : 8 ≤ H := by
    rw [hH]
    calc 8 = 2 ^ 3 := by norm_num
      _ ≤ 2 ^ e := Nat.pow_le_pow_right (by norm_num) (by omega)
  have h12 : 12 * k ^ 3 ≤ H := by
    rw [hH]; exact (cubic_le_two_pow k).trans (Nat.pow_le_pow_right (by norm_num) hExpLarge)
  have hKSuccLeH : k + 1 ≤ H := by
    have : k + 1 ≤ 12 * k ^ 3 := (exponent_auxiliary_bounds k hk).2.2.1
    omega
  have hKAddTwoPowLeH : (k + 2) ^ (2 * k + 2) ≤ H := by
    have a : k + 2 ≤ 2 ^ (k + 1) := lt_two_pow_self3 (k + 1)
    rw [hH]
    calc (k + 2) ^ (2 * k + 2) ≤ (2 ^ (k + 1)) ^ (2 * k + 2) := Nat.pow_le_pow_left a _
      _ = 2 ^ ((k + 1) * (2 * k + 2)) := by rw [← pow_mul]
      _ ≤ 2 ^ e := Nat.pow_le_pow_right (by norm_num) hExpLower2
  have hHPowFiveLe : H ^ 5 ≤ H ^ (2 * k + 5) := Nat.pow_le_pow_right (by omega) (by omega)
  refine ⟨?_, ?_, ?_⟩
  · calc g ≤ H := hg
      _ = 2 ^ e := hH
      _ < 2 ^ 2 ^ 2 ^ (k + 4) := Nat.pow_lt_pow_right (by norm_num) heLtTower
  · have a : (k + 1) * ((g + 2) * (k + 1)) + 2 ≤ H * ((H + H) * H) + H :=
      Nat.add_le_add (Nat.mul_le_mul hKSuccLeH (Nat.mul_le_mul (Nat.add_le_add hg (by omega)) hKSuccLeH)) (by omega)
    have b1 : 8 * H ^ 3 ≤ H * H ^ 3 := Nat.mul_le_mul_right _ hHGe8
    have b2 : H ≤ H ^ 3 := Nat.le_self_pow (by norm_num) H
    have b : H * ((H + H) * H) + H ≤ H ^ 4 := by
      have e1 : H ^ 4 = H * H ^ 3 := by ring
      have e2 : H * ((H + H) * H) = 2 * H ^ 3 := by ring
      omega
    calc ((k + 1) * ((g + 2) * (k + 1)) + 2) * (12 * k ^ 3) ≤ H ^ 4 * H :=
          Nat.mul_le_mul (a.trans b) h12
      _ = H ^ 5 := by ring
      _ ≤ H ^ (2 * k + 5) := hHPowFiveLe
      _ ≤ importedConstantSizeC k := hHL
  · have hGAddTwoLeHSq : g + 2 ≤ H * H := by
      have : 2 * H ≤ H * H := Nat.mul_le_mul_right _ (by omega)
      omega
    have b1 : (g + 2) ^ k ≤ H ^ (2 * k) := by
      calc (g + 2) ^ k ≤ (H * H) ^ k := Nat.pow_le_pow_left hGAddTwoLeHSq k
        _ = H ^ (2 * k) := by ring
    have b2 : H ≤ H ^ (2 * k) := Nat.le_self_pow (by omega) H
    have hGPowAddLeHPow : (g + 2) ^ k + 8 ≤ H ^ (2 * k + 1) := by
      have e1 : H ^ (2 * k + 1) = H ^ (2 * k) * H := pow_succ _ _
      have e2 : H ^ (2 * k) * 2 ≤ H ^ (2 * k) * H := Nat.mul_le_mul le_rfl (by omega)
      omega
    calc (k + 2) ^ (2 * k + 2) * ((g + 2) ^ k + 8) ≤ H * H ^ (2 * k + 1) := Nat.mul_le_mul hKAddTwoPowLeH hGPowAddLeHPow
      _ = H ^ (2 * k + 2) := by ring
      _ ≤ H ^ (2 * k + 5) := Nat.pow_le_pow_right (by omega) (by omega)
      _ ≤ importedConstantSizeC k := hHL

theorem depthBound_constant_bounds (k s : ℕ) (hk : 1 ≤ k) (hs : s ≤ k) : ∀ d n : ℕ, d ≤ k → n ≤ k →
    hRename2 d n k s < importedConstantSizeC k ∧
    (k + 1 : ℝ) * Real.log ((hRename2 d n k s + 2) * (k + 1)) + 2 ≤ hEvalAux7 k / k * importedConstantSizeC k ∧
    (k + 2) ^ (2 * k + 2) * ((hRename2 d n k s + 2) ^ k + 8) ≤ importedConstantSizeC k := by
  intro d n hd hn
  have hP1 : 1 ≤ 3 ^ (k * k) := Nat.one_le_pow _ _ (by norm_num)
  have hp := exponent_auxiliary_bounds k hk
  have hExpLeMulThreePow : k + (4 * k ^ 2 + 10 * k + 11) + 4 ≤ (k + (4 * k ^ 2 + 10 * k + 11) + 4) * 3 ^ (k * k) :=
    Nat.le_mul_of_pos_right _ hP1
  have hE : (k + (4 * k ^ 2 + 10 * k + 11) + 4) * 3 ^ (k * k) * (2 * k + 5) < 2 ^ 2 ^ (k + 4) := by
    have := depthExponent_mul_lt_tower k hk
    rw [mul_right_comm]; exact this
  obtain ⟨h1, h2, h3⟩ := tower_absorbs_bounds k (hRename2 d n k s) _ hk (depthBound_le_two_pow d n k s hk hs hd hn)
    (hp.1.trans hExpLeMulThreePow) (hp.2.1.trans hExpLeMulThreePow) hE
  refine ⟨h1, ?_, h3⟩
  have hkOneLe : (1 : ℝ) ≤ k := by exact_mod_cast hk
  have hx : (0 : ℝ) < ((hRename2 d n k s : ℝ) + 2) * (k + 1) := by positivity
  have hLogLeSubOne := Real.log_le_sub_one_of_pos hx
  have heq : hEvalAux7 k / k * (importedConstantSizeC k : ℝ) = (importedConstantSizeC k : ℝ) / (12 * (k : ℝ) ^ 3) := by
    unfold hEvalAux7; field_simp
  rw [heq, le_div_iff₀ (by positivity)]
  have hN' : (((k : ℝ) + 1) * (((hRename2 d n k s : ℝ) + 2) * (k + 1)) + 2) * (12 * (k : ℝ) ^ 3) ≤ importedConstantSizeC k := by
    exact_mod_cast h2
  refine le_trans ?_ hN'
  gcongr
  linarith

theorem coordCount_le_constantSize (k : ℕ) (hk : 1 ≤ k) : (4 * k ^ 2 + 2 * k + 1) * k ≤ importedConstantSizeC k := by
  have hKPow := exponent_succ_lt_tower k hk
  have hp := (exponent_auxiliary_bounds k hk).2.2.2.2
  have h3 := cubic_le_two_pow k
  have hTwoPowLeTower : 2 ^ (3 * k + 4) ≤ 2 ^ 2 ^ 2 ^ (k + 4) := by
    apply Nat.pow_le_pow_right (by norm_num)
    have : 3 * k + 4 ≤ 4 * k ^ 2 + 10 * k + 11 + 1 := by omega
    omega
  unfold importedConstantSizeC
  omega

theorem log_terms_le_constant_div (k : ℕ) (hk : 1 ≤ k) :
    (k : ℝ) * Real.log (importedConstantSizeC k) + k * Real.log (k + 1) + 2 ≤ importedConstantSizeC k / (12 * (k : ℝ) ^ 3) := by
  have hw := lt_two_pow_self3 k
  have hAuxK3 := linear_add_two_pow_lt_tower k hk
  have hkOneLe : (1 : ℝ) ≤ k := by exact_mod_cast hk
  have hLogTwoLtOne : Real.log 2 < 1 := by have := Real.log_two_lt_d9; linarith
  have hTowerNonneg : (0 : ℝ) ≤ ((2 ^ 2 ^ (k + 4) : ℕ) : ℝ) := by positivity
  have hLogLe17 : Real.log (importedConstantSizeC k : ℝ) ≤ ((2 ^ 2 ^ (k + 4) : ℕ) : ℝ) := by
    rw [constantSize_cast_eq, Real.log_pow]
    exact mul_le_of_le_one_right hTowerNonneg hLogTwoLtOne.le
  have hlk : Real.log ((k : ℝ) + 1) ≤ k := by
    have := Real.log_le_sub_one_of_pos (show (0 : ℝ) < k + 1 by positivity); linarith
  rw [le_div_iff₀ (by positivity)]
  have hN : (k * 2 ^ 2 ^ (k + 4) + k * k + 2) * (12 * k ^ 3) ≤ importedConstantSizeC k := by
    have hAuxK := cubic_le_two_pow k
    have hL2 : 2 ≤ 2 ^ 2 ^ (k + 4) := by
      calc 2 = 2 ^ 1 := by norm_num
        _ ≤ 2 ^ 2 ^ (k + 4) := Nat.pow_le_pow_right (by norm_num) Nat.one_le_two_pow
    have a1 : k * 2 ^ 2 ^ (k + 4) + k * k + 2 ≤ (k + 1) ^ 2 * 2 ^ 2 ^ (k + 4) := by nlinarith
    have a2 : (k + 1) ^ 2 ≤ 2 ^ (2 * k) := by
      calc (k + 1) ^ 2 ≤ (2 ^ k) ^ 2 := Nat.pow_le_pow_left hw 2
        _ = 2 ^ (2 * k) := by rw [← pow_mul, mul_comm]
    calc (k * 2 ^ 2 ^ (k + 4) + k * k + 2) * (12 * k ^ 3)
        ≤ (2 ^ (2 * k) * 2 ^ 2 ^ (k + 4)) * 2 ^ (3 * k + 4) :=
          Nat.mul_le_mul (a1.trans (Nat.mul_le_mul a2 le_rfl)) hAuxK
      _ = 2 ^ (5 * k + 4 + 2 ^ (k + 4)) := by rw [← pow_add, ← pow_add]; congr 1; ring
      _ ≤ importedConstantSizeC k := Nat.pow_le_pow_right (by norm_num) hAuxK3.le
  have hN' : ((k : ℝ) * ((2 ^ 2 ^ (k + 4) : ℕ) : ℝ) + k * k + 2) * (12 * (k : ℝ) ^ 3) ≤ importedConstantSizeC k := by
    exact_mod_cast hN
  refine le_trans ?_ hN'
  gcongr

theorem theta_pos2 (k s : ℕ) (hk : 1 ≤ k) : 0 < errorThreshold2 k s := by
  have hX2 := two_le_thetaDenom k s hk
  have hDenomPos2 : (0 : ℝ) < ((960 * k ^ 4 * (k ^ 2 + k) * (12 * k ^ 4) ^ (s - 1) : ℕ) : ℝ) := by
    exact_mod_cast (by omega : 0 < 960 * k ^ 4 * (k ^ 2 + k) * (12 * k ^ 4) ^ (s - 1))
  rw [theta_eq_inv_nat k s hk]
  exact one_div_pos.mpr hDenomPos2

theorem constant_statement_holds : ConstantTupleScaleBounds := by
  intro k s hk hs
  exact ⟨stageGrowth_div_lt_theta_pow k s hk hs, theta_pos2 k s hk, two_le_theta_mul_constant k s hk hs, tailThreshold_zero_lt_one k s hk hs, depthBound_constant_bounds k s hk hs, coordCount_le_constantSize k hk, log_terms_le_constant_div k hk⟩

end ArithmeticCore.ConstantTuple2
