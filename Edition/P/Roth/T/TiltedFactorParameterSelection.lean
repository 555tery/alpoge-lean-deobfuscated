/- Reading edition
Constructs tilted factor system parameters for simple admissible exponents and verifies
the associated exponential volume inequality from two auxiliary real estimates.
-/

module
public import P.Roth.F.FactorAuxiliaryAndCountingReductions

@[expose] public section

noncomputable section
namespace ArithmeticCore.Roth2


private theorem two_mul_kappa_sq_le_three_mul_gap_sq {n : ℕ} {d κ : ℝ} (hd : 3 ≤ d) (hTwoLeKappa : 2 ≤ κ)
    (hPowLe25 : d * (4 * (κ - 1)) ^ n ≤ κ ^ (2 * n)) : 2 * κ ^ 2 ≤ 3 * n * (κ - 2) ^ 2 := by
  have hKappaPos : 0 < κ := by linarith
  have hKappaSqPos : 0 < κ ^ 2 := by positivity
  set a : ℝ := (κ - 2) ^ 2 / κ ^ 2 with hA6
  have ha : 1 + -a = 4 * (κ - 1) / κ ^ 2 := by
    rw [hA6]
    field_simp
    ring
  have haLeOne : a ≤ 1 := by
    rw [hA6, div_le_one hKappaSqPos]
    nlinarith
  have hb := one_add_mul_le_pow (show -2 ≤ -a by linarith) n
  have hPowEq8 : (1 + -a) ^ n = (4 * (κ - 1)) ^ n / κ ^ (2 * n) := by
    rw [ha, div_pow, pow_mul]
  have hle : d * (1 + -a) ^ n ≤ 1 := by
    rw [hPowEq8, mul_div_assoc', div_le_one (by positivity)]
    exact hPowLe25
  have hna : 2 ≤ 3 * (n * a) := by
    by_contra hc
    push_neg at hc
    have h1 : 0 ≤ 1 - n * a := by linarith
    have e1 := mul_le_mul_of_nonneg_left hb (show (0 : ℝ) ≤ d by linarith)
    have e2 := mul_le_mul_of_nonneg_right hd h1
    linarith
  have hScaledAEq : n * a * κ ^ 2 = n * (κ - 2) ^ 2 := by
    rw [hA6]
    field_simp
  nlinarith [mul_le_mul_of_nonneg_right hna hKappaSqPos.le]

private theorem auxiliary_dimension_strict_inequality {n : ℕ} {d κ e ν η : ℝ} (hn : 1 ≤ n) (hd : 3 ≤ d) (hTwoLeKappa : 2 ≤ κ)
    (hKappaLtD : κ < d) (hPowLe25 : d * (4 * (κ - 1)) ^ n ≤ κ ^ (2 * n)) (he : 0 < e) (hν : 0 ≤ ν)
    (hKappaNu : κ * ν ≤ (1 - η) * e) (hKappaEta : κ * (η * e) = 8 * n * d ^ 2) :
    d * (e + (κ - 2) * ν + 2 * (2 + (κ - 2))) ^ (2 * n) < (1 + (κ - 2)) ^ n * e ^ (2 * n) := by
  have hKappaPos : 0 < κ := by linarith
  have hnNonneg : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hsq := two_mul_kappa_sq_le_three_mul_gap_sq hd hTwoLeKappa hPowLe25
  set lam : ℝ := κ - 2 with hLamLowerBound
  have hLamNonneg : 0 ≤ lam := by linarith
  have hLamPos : 0 < lam := by
    rcases hLamNonneg.lt_or_eq with h | h
    · exact h
    · rw [← h] at hsq
      nlinarith
  have hCubeLt : 2 * κ ^ 3 < 8 * n * lam * d ^ 2 := by
    have h1 : 2 * κ ^ 3 ≤ 3 * n * lam ^ 2 * κ := by nlinarith
    have hlk : lam * κ < d ^ 2 := by nlinarith
    have hnl : 0 < (n : ℝ) * lam := by positivity
    nlinarith [mul_lt_mul_of_pos_left hlk hnl]
  have hKappaMulLt : κ * (e + lam * ν + 2 * (2 + lam)) < 2 * (1 + lam) * e := by
    have h1 : κ * (lam * ν) ≤ lam * ((1 - η) * e) := by
      have := mul_le_mul_of_nonneg_left hKappaNu hLamNonneg
      linarith
    have h2 : κ * (2 * κ ^ 2) < κ * (lam * (η * e)) := by
      have : κ * (lam * (η * e)) = lam * (8 * n * d ^ 2) := by rw [← hKappaEta]; ring
      rw [this]
      nlinarith
    have h3 : 2 * κ ^ 2 < lam * (η * e) := lt_of_mul_lt_mul_left h2 hKappaPos.le
    have h4 : 2 + lam = κ := by rw [hLamLowerBound]; ring
    rw [h4]
    nlinarith
  have hKappaMulNonneg : 0 ≤ κ * (e + lam * ν + 2 * (2 + lam)) := by positivity
  have hKappaMulSqLt : (κ * (e + lam * ν + 2 * (2 + lam))) ^ 2 < (2 * (1 + lam) * e) ^ 2 :=
    pow_lt_pow_left₀ hKappaMulLt hKappaMulNonneg two_ne_zero
  have hPowEq8 : ((κ * (e + lam * ν + 2 * (2 + lam))) ^ 2) ^ n < ((2 * (1 + lam) * e) ^ 2) ^ n :=
    pow_lt_pow_left₀ hKappaMulSqLt (by positivity) (by omega)
  have hL : ((κ * (e + lam * ν + 2 * (2 + lam))) ^ 2) ^ n =
      κ ^ (2 * n) * (e + lam * ν + 2 * (2 + lam)) ^ (2 * n) := by
    rw [← pow_mul, mul_pow]
  have hR : ((2 * (1 + lam) * e) ^ 2) ^ n = (4 * (κ - 1)) ^ n * ((1 + lam) ^ n * e ^ (2 * n)) := by
    have : (2 * (1 + lam) * e) ^ 2 = (4 * (κ - 1)) * ((1 + lam) * e ^ 2) := by rw [hLamLowerBound]; ring
    rw [this, mul_pow, mul_pow (1 + lam), ← pow_mul]
  rw [hL, hR] at hPowEq8
  have hdNonneg : 0 < d := by linarith
  have hKappaEvenPowPos : 0 < κ ^ (2 * n) := by positivity
  have hB : 0 ≤ (1 + lam) ^ n * e ^ (2 * n) := by positivity
  have hEvenPowProductLt : κ ^ (2 * n) * (d * (e + lam * ν + 2 * (2 + lam)) ^ (2 * n)) <
      κ ^ (2 * n) * ((1 + lam) ^ n * e ^ (2 * n)) := by
    calc κ ^ (2 * n) * (d * (e + lam * ν + 2 * (2 + lam)) ^ (2 * n))
        = d * (κ ^ (2 * n) * (e + lam * ν + 2 * (2 + lam)) ^ (2 * n)) := by ring
      _ < d * ((4 * (κ - 1)) ^ n * ((1 + lam) ^ n * e ^ (2 * n))) := mul_lt_mul_of_pos_left hPowEq8 hdNonneg
      _ = (d * (4 * (κ - 1)) ^ n) * ((1 + lam) ^ n * e ^ (2 * n)) := by ring
      _ ≤ κ ^ (2 * n) * ((1 + lam) ^ n * e ^ (2 * n)) := mul_le_mul_of_nonneg_right hPowLe25 hB
  exact lt_of_mul_lt_mul_left hEvenPowProductLt hKappaEvenPowPos.le

theorem tilted_factor_parameter_selection : tiltedFactorParameterSelection := by
  intro n d t hn hd κ hκ hβ
  obtain ⟨hTwoLeKappa, hPowLe25⟩ := hκ
  set β : ℝ := 1 / ((t : ℝ) + 1) with hBetaDef
  set e : ℕ := rothBaseParameter n d t with he
  set K : ℕ := rothDegreeCorrection n d t with hK
  set h : ℕ := hTwoBound n d t with hh
  set r : ℕ := factorGroupingRadius n d t with hr
  set k : ℕ := truncatedAuxDegreeBound n d t with hk
  have heDef : e = 32 * n * d ^ 2 * (t + 1) := rfl
  have hKDef2 : K = (d - 1) * (n + 2) * (e + 1) := rfl
  have hDef3 : h = certificateDegreeBound (2 * (n - 1)) e + K + 4 * n := rfl
  have hStepGapEq : rothIndexBound n d t = 6 * h + e + 8 * (d + 2) := rfl
  have hrDef4 : r = 2 * n * (d + 1) * (t + 1) := rfl
  have hkDef3 : k = (r ^ 2 + 1) * (rothIndexBound n d t + (d + 2 * auxiliaryDegreeParameter d t + 2) ^ 8 + 1) + 2 * r ^ 2 + 7 := rfl
  have hMulStepGapLe : (r ^ 2 + 1) * rothIndexBound n d t ≤ k := by
    have := Nat.mul_le_mul_left (r ^ 2 + 1)
      (show rothIndexBound n d t ≤ rothIndexBound n d t + (d + 2 * auxiliaryDegreeParameter d t + 2) ^ 8 + 1 by omega)
    omega
  have hStepGapLe : rothIndexBound n d t ≤ k := le_trans (Nat.le_mul_of_pos_left _ (Nat.succ_pos _)) hMulStepGapLe
  have hR5 : 2 ≤ r := by
    rw [hrDef4]
    calc 2 = 2 * 1 * 1 * 1 := by norm_num
      _ ≤ 2 * n * (d + 1) * (t + 1) := by gcongr <;> omega
  have hDSqScaledLeE : 64 * d ^ 2 ≤ e := by
    rw [heDef]
    calc 64 * d ^ 2 = 32 * 2 * d ^ 2 * 1 := by ring
      _ ≤ 32 * n * d ^ 2 * (t + 1) := by gcongr <;> omega
  have hNineLeDSq : 9 ≤ d ^ 2 := le_trans (by norm_num) (Nat.pow_le_pow_left hd 2)
  have hFourLeE : 4 ≤ e := by omega
  have hCubeLt : (2 * d) ^ 3 ≤ K := by
    have hEightDLe : 8 * d ≤ 256 * (d - 1) := by omega
    calc (2 * d) ^ 3 = 8 * d * d ^ 2 := by ring
      _ ≤ 256 * (d - 1) * d ^ 2 := Nat.mul_le_mul_right _ hEightDLe
      _ = (d - 1) * 4 * (64 * d ^ 2) := by ring
      _ ≤ (d - 1) * (n + 2) * (e + 1) :=
          Nat.mul_le_mul (Nat.mul_le_mul_left (d - 1) (by omega)) (Nat.le_succ_of_le hDSqScaledLeE)
      _ = K := hKDef2.symm
  have htCastNonneg : (0 : ℝ) ≤ t := Nat.cast_nonneg t
  have htAddOnePos : (0 : ℝ) < (t : ℝ) + 1 := by linarith
  have hBeta : 0 < β := by rw [hBetaDef]; positivity
  have hBetaLeOne : β ≤ 1 := by
    have := one_div_le_one_div_of_le one_pos (show (1 : ℝ) ≤ t + 1 by linarith)
    rw [div_one] at this
    exact this
  have hnNonneg : (3 : ℝ) ≤ n := by exact_mod_cast hn
  have hdNonneg : (3 : ℝ) ≤ d := by exact_mod_cast hd
  have hKappaPos : 0 < κ := by linarith
  have hKappaAddBetaLeD : κ + β ≤ d := by linarith
  have hKappaLeD : κ ≤ d := by linarith
  have hKappaLtD : κ < d := by linarith
  have heR : (e : ℝ) = 32 * n * d ^ 2 * (t + 1) := by rw [heDef]; push_cast; ring
  have heCastPos : (0 : ℝ) < e := by
    have : (4 : ℝ) ≤ e := by exact_mod_cast hFourLeE
    linarith
  have hBetaMulE : β * e = 32 * n * d ^ 2 := by
    rw [heR, hBetaDef, div_mul_eq_mul_div, one_mul, mul_div_assoc, div_self htAddOnePos.ne', mul_one]
  have hrR : (r : ℝ) = 2 * n * (d + 1) * (t + 1) := by rw [hrDef4]; push_cast; ring
  have hComparison35 : β * r = 2 * n * (d + 1) := by
    rw [hrR, hBetaDef, div_mul_eq_mul_div, one_mul, mul_div_assoc, div_self htAddOnePos.ne', mul_one]
  set η : ℝ := β / (4 * κ) with hEtaDef
  have hFourKappaEtaEq : 4 * κ * η = β := by
    rw [hEtaDef, mul_div_assoc']
    exact mul_div_cancel_left₀ β (mul_pos (by norm_num) hKappaPos).ne'
  have hEta : 0 < η := div_pos hBeta (by linarith)
  have hEightEq : 8 * η ≤ 1 := by linarith [mul_le_mul_of_nonneg_right hTwoLeKappa hEta.le]
  have hq : κ + β / 2 ≤ (κ + β) * (1 - η) := by
    linarith [mul_nonneg hBeta.le (show (0 : ℝ) ≤ 1 / 4 - η by linarith)]
  set x : ℝ := (1 - η) * (e : ℝ) / κ with hxDef
  have hKappaMulX : κ * x = (1 - η) * (e : ℝ) := by
    rw [hxDef, mul_div_assoc']
    exact mul_div_cancel_left₀ _ hKappaPos.ne'
  have hx0 : 0 ≤ x := div_nonneg (mul_nonneg (by linarith) heCastPos.le) hKappaPos.le
  have hScaledXLower : κ * ((e : ℝ) + 16 * n * d) ≤ κ * ((κ + β) * x) := by
    calc κ * ((e : ℝ) + 16 * n * d) ≤ κ * (e : ℝ) + 16 * n * d ^ 2 := by
          have : κ * (16 * n * d) ≤ d * (16 * n * d) :=
            mul_le_mul_of_nonneg_right hKappaLeD (by positivity)
          nlinarith
      _ = κ * (e : ℝ) + β * e / 2 := by rw [hBetaMulE]; ring
      _ = (κ + β / 2) * (e : ℝ) := by ring
      _ ≤ ((κ + β) * (1 - η)) * (e : ℝ) := mul_le_mul_of_nonneg_right hq heCastPos.le
      _ = κ * ((κ + β) * x) := by linear_combination (-(κ + β)) * hKappaMulX
  have hXProductLower : (e : ℝ) + 16 * n * d ≤ (κ + β) * x := le_of_mul_le_mul_left hScaledXLower hKappaPos
  have hdx : (e : ℝ) + 16 * n * d ≤ d * x :=
    le_trans hXProductLower (mul_le_mul_of_nonneg_right hKappaAddBetaLeD hx0)
  have hSixteenNLeX : 16 * (n : ℝ) ≤ x := by
    have : (d : ℝ) * (16 * n) ≤ d * x := by linarith
    exact le_of_mul_le_mul_left this (by linarith)
  set ν : ℕ := ⌊x⌋₊ with hNuDef
  have hNuLeX : (ν : ℝ) ≤ x := Nat.floor_le hx0
  have hXLtNuAddOne : x < (ν : ℝ) + 1 := Nat.lt_floor_add_one x
  have hNuLower : 4 * n + 2 ≤ ν := by
    have : ((4 * n + 1 : ℕ) : ℝ) < ν := by push_cast; linarith
    have : 4 * n + 1 < ν := by exact_mod_cast this
    omega
  set t₀ : ℕ := ν - 4 * (n - 1) with ht0Def
  have ht0Sum : t₀ + 4 * n = ν + 4 := by omega
  have htZeroAux : (t₀ : ℝ) + 4 * n = ν + 4 := by exact_mod_cast ht0Sum
  have hκν : κ * ν ≤ κ * x := mul_le_mul_of_nonneg_left hNuLeX hKappaPos.le
  have hTwoNuLeE2 : (2 : ℝ) * ν ≤ e := by
    linarith [mul_le_mul_of_nonneg_right hTwoLeKappa (Nat.cast_nonneg ν : (0 : ℝ) ≤ ν), mul_nonneg hEta.le heCastPos.le]
  have hTwoNuLeE : 2 * ν ≤ e := by exact_mod_cast hTwoNuLeE2
  have htZeroLeE : t₀ ≤ e := by omega
  have hdt : d * t₀ ≤ K := by
    calc d * t₀ ≤ d * e := Nat.mul_le_mul_left d htZeroLeE
      _ ≤ ((d - 1) * 4) * e := Nat.mul_le_mul_right e (by omega)
      _ ≤ ((d - 1) * (n + 2)) * (e + 1) :=
          Nat.mul_le_mul (Nat.mul_le_mul_left (d - 1) (by omega)) (Nat.le_succ e)
      _ = K := hKDef2.symm
  have hEightDAddTwoLeK : 8 * ((d : ℝ) + 2) ≤ k := by
    have : 8 * (d + 2) ≤ k := by omega
    exact_mod_cast this
  have hkCastPos : (0 : ℝ) < k := by linarith
  have hRatioLeOne : 4 * ((d : ℝ) + 2) / k ≤ 1 := by
    rw [div_le_iff₀ hkCastPos]
    linarith
  have hKappaEta : κ * (η * e) = 8 * n * d ^ 2 := by
    linear_combination ((e : ℝ) / 4) * hFourKappaEtaEq + (1 / 4 : ℝ) * hBetaMulE
  have hKappaEstimate := auxiliary_dimension_strict_inequality (n := n) (d := (d : ℝ)) (by omega) hdNonneg hTwoLeKappa hKappaLtD hPowLe25 heCastPos
    (Nat.cast_nonneg ν) (by linarith) hKappaEta
  refine ⟨K, h, e, t₀, ν, κ - 2, ?_, ?_, by omega, by linarith, hKappaEstimate⟩
  · unfold factorParameterConditions
    refine ⟨by omega, by omega, by omega, by omega, by omega, by omega, by omega, by omega, by omega,
      le_trans (Nat.mul_le_mul_left _ (show K + e ≤ rothIndexBound n d t by omega)) hMulStepGapLe,
      le_trans (Nat.mul_le_mul_left d (Nat.sub_le t₀ 1)) (by omega), hR5, hBeta, ?_, by linarith, ?_⟩
    · push_cast
      linarith
    · have hScaledLe : (κ + β) * (x - 4 * n + 1) ≤ (κ + β) * ((t₀ : ℝ) - 2) :=
        mul_le_mul_of_nonneg_left (by linarith) (by linarith)
      have hnd : (κ + β) * (4 * n - 1) ≤ d * (4 * n - 1) :=
        mul_le_mul_of_nonneg_right hKappaAddBetaLeD (by linarith)
      linarith [mul_le_mul_of_nonneg_right hnNonneg (Nat.cast_nonneg d : (0 : ℝ) ≤ d)]
  · unfold BinaryCertificateParameters
    exact ⟨by omega, by omega, Nat.mul_le_mul_left _ (by omega), by omega, by omega, by omega⟩

end ArithmeticCore.Roth2
