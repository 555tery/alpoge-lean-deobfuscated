/- Reading edition
Collects explicit real inequalities for primes p ≥ 2^(2^160), bounding exponential,
logarithmic and square-root expressions by 1/10 across small, middle and large ranges of
an auxiliary parameter y.
-/

module
public import P.Consequences.T.ThetaSeriesAndCyclotomicHeightEstimates

@[expose] public section

namespace ArithmeticResults

open Matrix Real UpperHalfPlane
open scoped MatrixGroups ComplexConjugate

namespace CuspNonvanishingOfThetaEstimates

namespace HugePrimeNumerics

variable {p : ℕ} [Fact p.Prime]


private def twoPow (m : ℕ) : ℕ := 2 ^ m

private theorem two_pow_le_twoPow {k m : ℕ} (h : k ≤ m) : (2 : ℕ) ^ k ≤ twoPow m :=
  Nat.pow_le_pow_right (by norm_num) h

omit [Fact p.Prime] in
theorem ten_pow_eleven_le_log_of_threshold_le (hp : hugePrimeThreshold ≤ p) : (10 : ℝ) ^ 11 ≤ Real.log p := by
  have h : (2 : ℕ) ^ (2 ^ 40) ≤ twoPow (2 ^ 160) := two_pow_le_twoPow (by norm_num)
  have h' : (((2 : ℕ) ^ (2 ^ 40) : ℕ) : ℝ) ≤ p := Nat.cast_le.mpr (h.trans hp)
  rw [Nat.cast_pow, Nat.cast_ofNat] at h'
  have hl := Real.log_le_log (by positivity) h'
  rw [Real.log_pow] at hl
  have h2 := Real.log_two_gt_d9
  push_cast at hl
  clear h h' hp
  norm_num at hl ⊢
  linarith

omit [Fact p.Prime] in
theorem ten_pow_four_le_of_huge (hp : hugePrimeThreshold ≤ p) : 10 ^ 4 ≤ p := by
  have h : (2 : ℕ) ^ 14 ≤ twoPow (2 ^ 160) := two_pow_le_twoPow (by norm_num)
  have h' : (2 : ℕ) ^ 14 ≤ p := h.trans hp
  calc 10 ^ 4 ≤ (2 : ℕ) ^ 14 := by norm_num
    _ ≤ p := h'

omit [Fact p.Prime] in
private theorem exp_log_and_log_lower_bound (hp : hugePrimeThreshold ≤ p) :
    (p : ℝ) = Real.exp (Real.log p) ∧ (10 : ℝ) ^ 11 ≤ Real.log p := by
  refine ⟨(Real.exp_log ?_).symm, ten_pow_eleven_le_log_of_threshold_le hp⟩
  have := ten_pow_four_le_of_huge hp
  positivity

private theorem sq_div_two_le_exp {x : ℝ} (hx : 0 ≤ x) : x ^ 2 / 2 ≤ Real.exp x := by
  have := Real.pow_div_factorial_le_exp x hx 2
  norm_num [Nat.factorial] at this
  linarith

omit [Fact p.Prime] in
private theorem huge_prime_basic_bounds (hp : hugePrimeThreshold ≤ p) :
    (10 : ℝ) ^ 11 ≤ Real.log p ∧ (10 : ℝ) ^ 11 ≤ p ∧ 200 * Real.log p ≤ p ∧
      Real.exp (5 * Real.log p) = (p : ℝ) ^ 5 ∧ Real.exp (6 * Real.log p) = (p : ℝ) ^ 6 := by
  obtain ⟨hpe, hL⟩ := exp_log_and_log_lower_bound hp
  clear hp
  have hsq := sq_div_two_le_exp (le_trans (by norm_num) hL : (0 : ℝ) ≤ Real.log p)
  rw [← hpe] at hsq
  have h1 := Real.add_one_le_exp (Real.log p)
  rw [← hpe] at h1
  refine ⟨hL, by linarith, by nlinarith, ?_, ?_⟩
  · rw [show 5 * Real.log p = Real.log p + Real.log p + Real.log p + Real.log p + Real.log p by ring]
    simp only [Real.exp_add]
    rw [← hpe]
    ring
  · rw [show 6 * Real.log p = Real.log p + Real.log p + Real.log p + Real.log p + Real.log p + Real.log p by ring]
    simp only [Real.exp_add]
    rw [← hpe]
    ring

omit [Fact p.Prime] in
theorem small_y_exponential_ratio_le (hp : hugePrimeThreshold ≤ p) {y : ℝ} (hy : 1 ≤ y) :
    48 ^ 3 * (Real.exp (-(π * y * ((p : ℝ) ^ 2 / 2) / (48 * p))) * (40 * p) ^ 2 / (Real.exp (-(200 * π * y / p)) / 4))
      ≤ 1 / 10 := by
  obtain ⟨hL, hP, hPL, h5, -⟩ := huge_prime_basic_bounds hp
  clear hp
  set L := Real.log p
  set P : ℝ := (p : ℝ)
  have hP0 : 0 < P := by linarith
  have hpi := Real.pi_gt_three
  have hc : P / 100 ≤ P / 96 - 200 / P := by
    have : 200 / P ≤ P / 2400 := by
      rw [div_le_div_iff₀ hP0 (by norm_num)]
      nlinarith
    linarith
  have hAux : -(π * y * (P ^ 2 / 2) / (48 * P)) - -(200 * π * y / P) = -(π * y * (P / 96 - 200 / P)) := by
    field_simp
    ring
  have hExp : -(π * y * (P ^ 2 / 2) / (48 * P)) - -(200 * π * y / P) ≤ -(5 * L) := by
    rw [hAux, neg_le_neg_iff]
    have h0 : 0 ≤ P / 100 := by positivity
    have : 3 * 1 * (P / 100) ≤ π * y * (P / 96 - 200 / P) := by
      exact mul_le_mul (by nlinarith) hc h0 (by positivity)
    linarith
  have hrw : Real.exp (-(π * y * (P ^ 2 / 2) / (48 * P))) * (40 * P) ^ 2 / (Real.exp (-(200 * π * y / P)) / 4) =
      6400 * P ^ 2 * Real.exp (-(π * y * (P ^ 2 / 2) / (48 * P)) - -(200 * π * y / P)) := by
    rw [Real.exp_sub]
    field_simp
    ring
  rw [hrw]
  have hE : Real.exp (-(π * y * (P ^ 2 / 2) / (48 * P)) - -(200 * π * y / P)) ≤ 1 / P ^ 5 := by
    calc _ ≤ Real.exp (-(5 * L)) := Real.exp_le_exp.mpr hExp
      _ = 1 / P ^ 5 := by rw [Real.exp_neg, h5, one_div]
  have hPowLe3 : (10 : ℝ) ^ 33 ≤ P ^ 3 := by
    calc (10 : ℝ) ^ 33 = ((10 : ℝ) ^ 11) ^ 3 := by norm_num
      _ ≤ P ^ 3 := pow_le_pow_left₀ (by norm_num) hP 3
  calc 48 ^ 3 * (6400 * P ^ 2 * Real.exp _) ≤ 48 ^ 3 * (6400 * P ^ 2 * (1 / P ^ 5)) := by gcongr
    _ = 48 ^ 3 * 6400 / P ^ 3 := by field_simp
    _ ≤ 1 / 10 := by
      rw [div_le_div_iff₀ (by positivity) (by norm_num)]
      nlinarith

omit [Fact p.Prime] in
theorem log_pow_y_exponential_ratio_le (hp : hugePrimeThreshold ≤ p) {y : ℝ} (hy : Real.log p ^ 20 ≤ y) :
    4 * p * (48 ^ 3 * (Real.exp (-(π * y * p / (48 * p))) * (40 * p) ^ 2 / (Real.exp (-(200 * π * y / p)) / 4)))
      ≤ 1 / 10 := by
  obtain ⟨hL, hP, hPL, -, h6⟩ := huge_prime_basic_bounds hp
  clear hp
  set L := Real.log p
  set P : ℝ := (p : ℝ)
  have hP0 : 0 < P := by linarith
  have hpi := Real.pi_gt_three
  have hLBound2 : 1 ≤ L := le_trans (by norm_num) hL
  have hLLePow : L ≤ L ^ 19 := le_self_pow₀ hLBound2 (by norm_num)
  have hLeLPowTwenty : L * L ≤ L ^ 20 := by
    calc L * L ≤ L * L ^ 19 := mul_le_mul_of_nonneg_left hLLePow (by linarith)
      _ = L ^ 20 := by ring
  have hy0 : 0 ≤ y := le_trans (by positivity) hy
  have hc : 1 / 96 ≤ 1 / 48 - 200 / P := by
    have : 200 / P ≤ 1 / 96 := by
      rw [div_le_div_iff₀ hP0 (by norm_num)]
      nlinarith
    linarith
  have hAux : -(π * y * P / (48 * P)) - -(200 * π * y / P) = -(π * y * (1 / 48 - 200 / P)) := by
    field_simp
    ring
  have hExp : -(π * y * P / (48 * P)) - -(200 * π * y / P) ≤ -(6 * L) := by
    rw [hAux, neg_le_neg_iff]
    have : 3 * y * (1 / 96) ≤ π * y * (1 / 48 - 200 / P) :=
      mul_le_mul (mul_le_mul_of_nonneg_right hpi.le hy0) hc (by norm_num) (by positivity)
    nlinarith
  have hrw : Real.exp (-(π * y * P / (48 * P))) * (40 * P) ^ 2 / (Real.exp (-(200 * π * y / P)) / 4) =
      6400 * P ^ 2 * Real.exp (-(π * y * P / (48 * P)) - -(200 * π * y / P)) := by
    rw [Real.exp_sub]
    field_simp
    ring
  rw [hrw]
  have hE : Real.exp (-(π * y * P / (48 * P)) - -(200 * π * y / P)) ≤ 1 / P ^ 6 := by
    calc _ ≤ Real.exp (-(6 * L)) := Real.exp_le_exp.mpr hExp
      _ = 1 / P ^ 6 := by rw [Real.exp_neg, h6, one_div]
  have hPowLe3 : (10 : ℝ) ^ 33 ≤ P ^ 3 := by
    calc (10 : ℝ) ^ 33 = ((10 : ℝ) ^ 11) ^ 3 := by norm_num
      _ ≤ P ^ 3 := pow_le_pow_left₀ (by norm_num) hP 3
  calc 4 * P * (48 ^ 3 * (6400 * P ^ 2 * Real.exp _)) ≤ 4 * P * (48 ^ 3 * (6400 * P ^ 2 * (1 / P ^ 6))) := by
        gcongr
    _ = 4 * 48 ^ 3 * 6400 / P ^ 3 := by field_simp
    _ ≤ 1 / 10 := by
      rw [div_le_div_iff₀ (by positivity) (by norm_num)]
      nlinarith

omit [Fact p.Prime] in
private theorem exp_log_div_twenty_facts (hp : hugePrimeThreshold ≤ p) :
    Real.exp (Real.log p / 20) ^ 20 = p ∧ Real.exp (Real.log p / 20) ^ 10 = √p ∧
      (10 : ℝ) ^ 9 ≤ Real.exp (Real.log p / 20) := by
  obtain ⟨hpe, hL⟩ := exp_log_and_log_lower_bound hp
  clear hp
  have hPow20 : Real.exp (Real.log p / 20) ^ 20 = p := by
    rw [← Real.exp_nat_mul, show ((20 : ℕ) : ℝ) * (Real.log p / 20) = Real.log p by push_cast; ring]
    exact hpe.symm
  refine ⟨hPow20, ?_, ?_⟩
  · rw [← Real.exp_nat_mul, show ((10 : ℕ) : ℝ) * (Real.log p / 20) = Real.log p / 2 by push_cast; ring,
      Real.exp_half, ← hpe]
  · have := Real.add_one_le_exp (Real.log p / 20)
    linarith

omit [Fact p.Prime] in
theorem large_y_sqrt_ratio_le (hp : hugePrimeThreshold ≤ p) {y : ℝ} (hy : (p : ℝ) ^ (9 / 10 : ℝ) < y) :
    48 ^ 3 * (4 * p * (48 ^ 2 * (10 ^ 4 * (1 + √(p / y)) ^ 2 / p))) * √(48 ^ 2 * (10 ^ 4 * (1 + √(p / y)) ^ 2 / p))
      ≤ 1 / 10 := by
  obtain ⟨hpe, hL⟩ := exp_log_and_log_lower_bound hp
  obtain ⟨hIndexNeZero, hQPowerBound, hq⟩ := exp_log_div_twenty_facts hp
  clear hp
  set L := Real.log p
  set P : ℝ := (p : ℝ)
  set q := Real.exp (L / 20)
  have hqPos2 : 0 < q := Real.exp_pos _
  have hP0 : 0 < P := by rw [hpe]; exact Real.exp_pos _
  have hGrowth : P ^ (9 / 10 : ℝ) = q ^ 18 := by
    rw [Real.rpow_def_of_pos hP0, ← Real.exp_nat_mul]
    congr 1
    push_cast
    ring
  rw [hGrowth] at hy
  have hy0 : 0 < y := lt_trans (by positivity) hy
  set r := √(P / y)
  have hr0 : 0 ≤ r := Real.sqrt_nonneg _
  have hr : r < q := by
    rw [Real.sqrt_lt' hqPos2, div_lt_iff₀ hy0, ← hIndexNeZero]
    have : q ^ 2 * q ^ 18 < q ^ 2 * y := mul_lt_mul_of_pos_left hy (by positivity)
    calc q ^ 20 = q ^ 2 * q ^ 18 := by ring
      _ < _ := this
  have hsq : √(48 ^ 2 * (10 ^ 4 * (1 + r) ^ 2 / P)) = 4800 * (1 + r) / q ^ 10 := by
    rw [show 48 ^ 2 * (10 ^ 4 * (1 + r) ^ 2 / P) = (4800 * (1 + r) / q ^ 10) ^ 2 by
      rw [← hIndexNeZero]
      field_simp
      ring]
    exact Real.sqrt_sq (by positivity)
  rw [hsq]
  have hqLower : 1 ≤ q := le_trans (by norm_num) hq
  have h1r : 1 + r ≤ 2 * q := by linarith
  calc 48 ^ 3 * (4 * P * (48 ^ 2 * (10 ^ 4 * (1 + r) ^ 2 / P))) * (4800 * (1 + r) / q ^ 10)
        = 48 ^ 5 * 4 * 10 ^ 4 * 4800 * (1 + r) ^ 3 / q ^ 10 := by
          field_simp
    _ ≤ 48 ^ 5 * 4 * 10 ^ 4 * 4800 * (2 * q) ^ 3 / q ^ 10 := by gcongr
    _ = 48 ^ 5 * 4 * 10 ^ 4 * 4800 * 8 / q ^ 7 := by
          rw [div_eq_div_iff (by positivity) (by positivity)]
          ring
    _ ≤ 1 / 10 := by
      have : ((10 : ℝ) ^ 9) ^ 7 ≤ q ^ 7 := pow_le_pow_left₀ (by norm_num) hq 7
      rw [div_le_div_iff₀ (by positivity) (by norm_num)]
      nlinarith

private theorem one_add_sq_le_four_sq {r : ℝ} (h : 1 ≤ r) : (1 + r) ^ 2 ≤ 4 * r ^ 2 := by nlinarith

private theorem sqrt_ratio_le_of_log_pow_le {P y L : ℝ} (hP0 : 0 < P) (hy0 : 0 < y) (hLBound2 : 1 ≤ L) (hy : L ^ 20 ≤ y)
    (hr1 : 1 ≤ √(P / y)) : √(48 ^ 2 * (10 ^ 4 * (1 + √(P / y)) ^ 2 / P)) ≤ 9600 / L ^ 10 := by
  have hLBound : 0 < L := by linarith
  rw [show 9600 / L ^ 10 = √((9600 / L ^ 10) ^ 2) from (Real.sqrt_sq (by positivity)).symm]
  apply Real.sqrt_le_sqrt
  have h1 : (1 + √(P / y)) ^ 2 ≤ 4 * (P / y) := by
    rw [← Real.sq_sqrt (div_nonneg hP0.le hy0.le), Real.sqrt_sq (Real.sqrt_nonneg _)]
    exact one_add_sq_le_four_sq hr1
  have h2 : 1 / y ≤ 1 / L ^ 20 := one_div_le_one_div_of_le (by positivity) hy
  calc 48 ^ 2 * (10 ^ 4 * (1 + √(P / y)) ^ 2 / P) ≤ 48 ^ 2 * (10 ^ 4 * (4 * (P / y)) / P) := by gcongr
    _ = 9600 ^ 2 * (1 / y) := by field_simp; ring
    _ ≤ 9600 ^ 2 * (1 / L ^ 20) := by gcongr
    _ = (9600 / L ^ 10) ^ 2 := by field_simp

private theorem middle_range_term_bound {P A B L : ℝ} (hP1 : 1 ≤ P) (hLBound2 : 1 ≤ L) (hNonneg : 0 ≤ A) (hB0 : 0 ≤ B)
    (hAB : A * B ≤ 100 * L ^ 2 * P) (hLogNonneg : 0 ≤ Real.log A) (hlog : Real.log A ≤ 3 / 2 * L - 1) :
    (4 * P * (2 * P ^ 2 / P ^ 9) + (4 * P + 4 * (10 ^ 5 * (1 + A * B / P) * (A * B) * (1 + Real.log A) ^ 2))) / P
      ≤ 17 * 10 ^ 9 * L ^ 6 := by
  have hP0 : 0 < P := by linarith
  have e1 : (4 * P * (2 * P ^ 2 / P ^ 9) + (4 * P + 4 * (10 ^ 5 * (1 + A * B / P) * (A * B) * (1 + Real.log A) ^ 2))) / P
      = 8 / P ^ 7 + 4 + 4 * 10 ^ 5 * (1 + A * B / P) * (A * B / P) * (1 + Real.log A) ^ 2 := by
    field_simp
    ring
  rw [e1]
  have f1 : 8 / P ^ 7 ≤ 8 := div_le_self (by norm_num) (one_le_pow₀ hP1)
  have f2 : A * B / P ≤ 100 * L ^ 2 := by rw [div_le_iff₀ hP0]; linarith
  have hCombined3 : (1 + Real.log A) ^ 2 ≤ 4 * L ^ 2 := by
    have g1 : 0 ≤ 1 + Real.log A := by linarith
    have g2 : 1 + Real.log A ≤ 2 * L := by linarith
    calc (1 + Real.log A) ^ 2 ≤ (2 * L) ^ 2 := pow_le_pow_left₀ g1 g2 2
      _ = 4 * L ^ 2 := by ring
  have hConstraint : 0 ≤ A * B / P := by positivity
  have hPowLe15 : 1 ≤ L ^ 2 := one_le_pow₀ hLBound2
  have hSpec12 : 1 + A * B / P ≤ 101 * L ^ 2 := by linarith
  have hWeight4 : 1 ≤ L ^ 6 := one_le_pow₀ hLBound2
  have hDist8_2 : (4 : ℝ) * 10 ^ 5 * (101 * L ^ 2) * (100 * L ^ 2) * (4 * L ^ 2) = 16160000000 * L ^ 6 := by ring
  calc 8 / P ^ 7 + 4 + 4 * 10 ^ 5 * (1 + A * B / P) * (A * B / P) * (1 + Real.log A) ^ 2
      ≤ 8 + 4 + 4 * 10 ^ 5 * (101 * L ^ 2) * (100 * L ^ 2) * (4 * L ^ 2) := by gcongr
    _ ≤ 17 * 10 ^ 9 * L ^ 6 := by rw [hDist8_2]; linarith

private theorem combined_middle_constant_le {T S L : ℝ} (hL : (10 : ℝ) ^ 11 ≤ L) (hT : T ≤ 17 * 10 ^ 9 * L ^ 6)
    (hS0 : 0 ≤ S) (hS : S ≤ 9600 / L ^ 10) : 48 ^ 3 * (48 ^ 2 * T * S) ≤ 1 / 10 := by
  have hLBound : 0 < L := lt_of_lt_of_le (by norm_num) hL
  have hFourthLe : ((10 : ℝ) ^ 11) ^ 4 ≤ L ^ 4 := pow_le_pow_left₀ (by norm_num) hL 4
  calc 48 ^ 3 * (48 ^ 2 * T * S) ≤ 48 ^ 3 * (48 ^ 2 * (17 * 10 ^ 9 * L ^ 6) * (9600 / L ^ 10)) := by
        apply mul_le_mul_of_nonneg_left _ (by norm_num)
        exact mul_le_mul (mul_le_mul_of_nonneg_left hT (by norm_num)) hS hS0 (by positivity)
    _ = 48 ^ 5 * 17 * 10 ^ 9 * 9600 / L ^ 4 := by field_simp
    _ ≤ 1 / 10 := by
        rw [div_le_div_iff₀ (by positivity) (by norm_num)]
        norm_num at hFourthLe ⊢
        linarith

omit [Fact p.Prime] in
theorem middle_range_parameters_valid (hp : hugePrimeThreshold ≤ p) {y : ℝ} (hy : Real.log p ^ 20 ≤ y) (hy' :
    y ≤ (p : ℝ) ^ (9 / 10 : ℝ)) :
    1 ≤ ⌊Real.log p * √(p / y)⌋₊ ∧ ⌊Real.log p * √(p / y)⌋₊ ≤ ⌊100 * Real.log p * √(p * y)⌋₊ ∧
      4 * ⌊100 * Real.log p * √(p * y)⌋₊ < p ∧ 48 * ⌊Real.log p * √(p / y)⌋₊ < p ∧
      48 ^ 3 * (48 ^ 2 * ((4 * p * (2 * (p : ℝ) ^ 2 / (p : ℝ) ^ 9) + (4 * p + 4 * (10 ^ 5 *
        (1 + ⌊Real.log p * √(p / y)⌋₊ * ⌊100 * Real.log p * √(p * y)⌋₊ / p) *
        (⌊Real.log p * √(p / y)⌋₊ * ⌊100 * Real.log p * √(p * y)⌋₊) * (1 + Real.log ⌊Real.log p * √(p / y)⌋₊) ^ 2))) / p) *
        √(48 ^ 2 * (10 ^ 4 * (1 + √(p / y)) ^ 2 / p))) ≤ 1 / 10 := by
  obtain ⟨hpe, hL⟩ := exp_log_and_log_lower_bound hp
  obtain ⟨hIndexNeZero, hQPowerBound, hq⟩ := exp_log_div_twenty_facts hp
  clear hp
  set L := Real.log p
  set P : ℝ := (p : ℝ)
  set q := Real.exp (L / 20)
  have hqPos2 : 0 < q := Real.exp_pos _
  have hP0 : 0 < P := by rw [hpe]; exact Real.exp_pos _
  have hLBound2 : 1 ≤ L := le_trans (by norm_num) hL
  have hGrowth : P ^ (9 / 10 : ℝ) = q ^ 18 := by
    rw [Real.rpow_def_of_pos hP0, ← Real.exp_nat_mul]
    congr 1
    push_cast
    ring
  rw [hGrowth] at hy'
  have hLamDeg : L ^ 2 / 800 ≤ q := by
    have := sq_div_two_le_exp (by linarith : (0 : ℝ) ≤ L / 20)
    linarith [show (L / 20) ^ 2 / 2 = L ^ 2 / 800 by ring]
  have hqLower : 1 ≤ q := le_trans (by norm_num) hq
  have hqLower4 : 400 * L < q := by nlinarith
  have hy1 : 1 ≤ y := le_trans (one_le_pow₀ hLBound2) hy
  have hy0 : 0 < y := by linarith
  have hPy : P / y ≤ P := div_le_self hP0.le hy1
  have hr1 : 1 ≤ √(P / y) := by
    rw [Real.one_le_sqrt, le_div_iff₀ hy0, one_mul, ← hIndexNeZero]
    calc y ≤ q ^ 18 := hy'
      _ ≤ q ^ 20 := pow_le_pow_right₀ hqLower (by norm_num)
  have hrAux2 : √(P / y) ≤ q ^ 10 := by rw [hQPowerBound]; exact Real.sqrt_le_sqrt hPy
  have hbq : √(P * y) ≤ q ^ 19 := by
    rw [show q ^ 19 = √((q ^ 19) ^ 2) from (Real.sqrt_sq (by positivity)).symm]
    apply Real.sqrt_le_sqrt
    rw [← hIndexNeZero]
    calc q ^ 20 * y ≤ q ^ 20 * q ^ 18 := mul_le_mul_of_nonneg_left hy' (by positivity)
      _ = (q ^ 19) ^ 2 := by ring
  have hrSq : √(P / y) * √(P * y) = P := by
    rw [← Real.sqrt_mul (div_nonneg hP0.le hy0.le), show P / y * (P * y) = P ^ 2 by field_simp]
    exact Real.sqrt_sq hP0.le
  set a := L * √(P / y) with ha
  set b := 100 * L * √(P * y) with hb
  have hA7 : 1 ≤ a := by nlinarith
  have hab : a ≤ b := by
    have : √(P / y) ≤ √(P * y) := Real.sqrt_le_sqrt (by nlinarith)
    nlinarith
  have hNonneg6 : 0 ≤ b := by positivity
  have hAa : (⌊a⌋₊ : ℝ) ≤ a := Nat.floor_le (by linarith)
  have hBb : (⌊b⌋₊ : ℝ) ≤ b := Nat.floor_le hNonneg6
  have hA1 : 1 ≤ ⌊a⌋₊ := (Nat.one_le_floor_iff a).mpr hA7
  have hAAux7 : (1 : ℝ) ≤ ⌊a⌋₊ := by exact_mod_cast hA1
  refine ⟨hA1, Nat.floor_le_floor hab, ?_, ?_, ?_⟩
  · have : (4 * ⌊b⌋₊ : ℝ) < P := by
      rw [← hIndexNeZero]
      calc (4 * ⌊b⌋₊ : ℝ) ≤ 4 * b := by linarith
        _ ≤ 4 * (100 * L * q ^ 19) := by rw [hb]; gcongr
        _ < q * q ^ 19 := by nlinarith [pow_pos hqPos2 19]
        _ = q ^ 20 := by ring
    exact (Nat.cast_lt (α := ℝ)).mp (by push_cast; exact this)
  · have : (48 * ⌊a⌋₊ : ℝ) < P := by
      rw [← hIndexNeZero]
      have hPowBound26 : q ≤ q ^ 10 := le_self_pow₀ hqLower (by norm_num)
      calc (48 * ⌊a⌋₊ : ℝ) ≤ 48 * a := by linarith
        _ ≤ 48 * (L * q ^ 10) := by rw [ha]; gcongr
        _ < q ^ 10 * q ^ 10 := by nlinarith [pow_pos hqPos2 10]
        _ = q ^ 20 := by ring
    exact (Nat.cast_lt (α := ℝ)).mp (by push_cast; exact this)
  · set A : ℝ := (⌊a⌋₊ : ℝ)
    set B : ℝ := (⌊b⌋₊ : ℝ)
    have hAB : A * B ≤ 100 * L ^ 2 * P := by
      calc A * B ≤ a * b := mul_le_mul hAa hBb (by positivity) (by linarith)
        _ = 100 * L ^ 2 * (√(P / y) * √(P * y)) := by rw [ha, hb]; ring
        _ = 100 * L ^ 2 * P := by rw [hrSq]
    have hLogA : 0 ≤ Real.log A := Real.log_nonneg hAAux7
    have hAEstimate3 : Real.log A ≤ 3 / 2 * L - 1 := by
      have h1 : Real.log A ≤ Real.log (L * q ^ 10) :=
        Real.log_le_log (by linarith) (hAa.trans (by rw [ha]; gcongr))
      rw [Real.log_mul (by positivity) (by positivity), Real.log_pow, Real.log_exp] at h1
      have h2 := Real.log_le_sub_one_of_pos (by linarith : (0 : ℝ) < L)
      push_cast at h1
      linarith
    have hP1 : 1 ≤ P := by rw [← hIndexNeZero]; exact one_le_pow₀ hqLower
    exact combined_middle_constant_le hL
      (middle_range_term_bound hP1 hLBound2 (by positivity) (by positivity) hAB hLogA hAEstimate3)
      (Real.sqrt_nonneg _) (sqrt_ratio_le_of_log_pow_le hP0 hy0 hLBound2 hy hr1)


end HugePrimeNumerics

end CuspNonvanishingOfThetaEstimates

end ArithmeticResults
