/- Reading edition
Splits local sieve coefficients at primes at least five into differences of discriminant
divisibility indicators and finitely supported corrections using truncated coefficient
valuations.
-/

module

public import P.Consequences.S.SieveEulerProductSpecifications

@[expose] public section

namespace ArithmeticResults.ConductorCount2

open ArithmeticResults.DiscriminantCounting

private theorem not_dvd_four_of_five_le {p : ℕ} (hFifth : 5 ≤ p) : ¬ (p : ℤ) ∣ 4 := fun h => by
  have h4 : p ∣ 4 := by exact_mod_cast h
  have := Nat.le_of_dvd (by norm_num) h4
  omega

private theorem large_prime_not_dvd_twenty_seven {p : ℕ} (hp : p.Prime) (hFifth : 5 ≤ p) : ¬ (p : ℤ) ∣ 27 :=
  fun h => by
    have hPow27 : p ∣ 3 ^ 3 := by norm_num; exact_mod_cast h
    have := Nat.le_of_dvd (by norm_num) (hp.dvd_of_dvd_pow hPow27)
    omega

private theorem not_dvd_succ_pow_mul_exact_order {p : ℕ} (hp : p.Prime) {c A : ℤ} (hc : ¬ (p : ℤ) ∣ c)
    {a e : ℕ} (ha : (p : ℤ) ^ a ∣ A) (ha' : ¬ (p : ℤ) ^ (a + 1) ∣ A) :
    ¬ (p : ℤ) ^ (e * a + 1) ∣ c * A ^ e := by
  obtain ⟨A', rfl⟩ := ha
  have hA' : ¬ (p : ℤ) ∣ A' := fun h => ha' (by rw [pow_succ]; exact mul_dvd_mul_left _ h)
  have hpPrimeInt : Prime (p : ℤ) := Nat.prime_iff_prime_int.mp hp
  rw [show c * ((p : ℤ) ^ a * A') ^ e = (p : ℤ) ^ (e * a) * (c * A' ^ e) by
      rw [mul_pow, pow_mul']; ring,
    pow_succ, mul_dvd_mul_iff_left (pow_ne_zero _ (by exact_mod_cast hp.ne_zero))]
  intro h
  rcases hpPrimeInt.dvd_mul.mp h with h | h
  · exact hc h
  · exact hA' (hpPrimeInt.dvd_of_dvd_pow h)

private theorem exists_truncated_divisibility_order (q X : ℤ) {lo c : ℕ} (hlo : lo ≤ c) (h : q ^ lo ∣ X) :
    ∃ a, lo ≤ a ∧ a ≤ c ∧ ∀ i ≤ c, (q ^ i ∣ X ↔ i ≤ a) :=
  ⟨Nat.findGreatest (fun i => q ^ i ∣ X) c, Nat.le_findGreatest hlo h, Nat.findGreatest_le c,
    fun _ hi => ⟨fun hi' => Nat.le_findGreatest hi hi',
      fun hia => (pow_dvd_pow q hia).trans (Nat.findGreatest_spec (P := fun i => q ^ i ∣ X) hlo h)⟩⟩

private theorem local_correction_zero_of_nine_le {p k : ℕ} {A B : ℤ} (hk : 9 ≤ k) :
    exceptionalExcessWeight p A B k = 0 := by
  obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le' hk
  rfl

private theorem local_sieve_coeff_eq_indicator {p e : ℕ} {A B : ℤ} (he : 2 ≤ e) :
    (localSignedWeight p e A B : ℝ) = realIndicator (discriminantForm A B ≠ 0 ∧ IsLocalCorrectionPrime p A B ∧
      IsLocallyFourthSixthPrimitive p A B ∧ excessDiscriminantExponent p A B + 2 = e) := by
  simp only [localSignedWeight, realIndicator, show e ≠ 0 by omega, show e ≠ 1 by omega, ite_false]
  split_ifs <;> simp

open Classical in
private theorem indicator_eq_int_cast (P : Prop) :
    realIndicator P = ((if P then 1 else 0 : ℤ) : ℝ) := by
  rw [realIndicator]
  split_ifs <;> simp

private theorem indicator_split_low_orders {p : ℕ} {A B : ℤ} {a b : ℕ}
    (hA1 : (p : ℤ) ∣ A ↔ 1 ≤ a) (hA2 : (p : ℤ) ^ 2 ∣ A ↔ 2 ≤ a) (hAuxBound3 : (p : ℤ) ^ 3 ∣ A ↔ 3 ≤ a)
    (hAFour : (p : ℤ) ^ 4 ∣ A ↔ 4 ≤ a) (hTwoLe : (p : ℤ) ^ 2 ∣ B ↔ 2 ≤ b)
    (hProbBound : (p : ℤ) ^ 3 ∣ B ↔ 3 ≤ b) (hBSq : (p : ℤ) ^ 4 ∣ B ↔ 4 ≤ b)
    (hBBound7 : (p : ℤ) ^ 5 ∣ B ↔ 5 ≤ b) (hSixthIterBound : (p : ℤ) ^ 6 ∣ B ↔ 6 ≤ b)
    (hD : ∀ m, (p : ℤ) ^ m ∣ discriminantForm A B ↔ discriminantForm A B = 0 ∨ m ≤ discriminantFactorValuation p A B)
    (hLow4 : discriminantForm A B = 0 ∨ min (3 * a) (2 * b) ≤ discriminantFactorValuation p A B)
    (hCaseA : a < 4 → 3 * a < 2 * b → discriminantForm A B ≠ 0 ∧ discriminantFactorValuation p A B ≤ 3 * a)
    (hCaseB : b < 6 → 2 * b < 3 * a → discriminantForm A B ≠ 0 ∧ discriminantFactorValuation p A B ≤ 2 * b)
    (ha4 : a ≤ 4) (hLeMul : b ≤ 6) {k : ℕ} (hk : 1 ≤ k) (hPowEight : k ≤ 8) :
    realIndicator (discriminantForm A B ≠ 0 ∧ ¬ (4 ≤ a ∧ 6 ≤ b) ∧
      ((a = 0 ∧ 2 ≤ discriminantFactorValuation p A B ∧ discriminantFactorValuation p A B + 1 = k + 2) ∨
        (1 ≤ a ∧ 2 ≤ b ∧ discriminantFactorValuation p A B = k + 2))) =
      realIndicator (HasUnitAAndDiscriminantDivisibility p (k + 1) A B) - realIndicator
          (HasUnitAAndDiscriminantDivisibility p (k + 2) A B) +
      (if 5 ≤ k then
        realIndicator (HasScaledDiscriminantDivisibility p (k - 4) A B) - realIndicator (HasScaledDiscriminantDivisibility p (k - 3) A B)
      else 0) + exceptionalExcessWeight p A B k := by
  interval_cases k <;> interval_cases a <;> interval_cases b <;>
    simp only [exceptionalExcessWeight, HasUnitAAndDiscriminantDivisibility, HasScaledDiscriminantDivisibility,
        HasCoefficientDivisibility, indicator_eq_int_cast,
      pow_one, hA1, hA2, hAuxBound3, hAFour, hTwoLe, hProbBound, hBSq, hBBound7, hSixthIterBound, hD, Nat.reduceLeDiff, Nat.reduceAdd,
      Nat.reduceSub, Nat.reduceEqDiff, ite_true, ite_false, true_and, and_true, false_and,
      and_false, not_true_eq_false, not_false_eq_true, false_or, or_false, add_zero, sub_zero,
      ← Int.cast_sub, ← Int.cast_add, Int.cast_inj] <;>
    clear hA1 hA2 hAuxBound3 hAFour hTwoLe hProbBound hBSq hBBound7 hSixthIterBound hD <;>
    generalize discriminantFactorValuation p A B = v at * <;>
    generalize discriminantForm A B = D at * <;>
    (try split_ifs) <;> omega

private theorem indicator_split_of_nine_le {p : ℕ} {A B : ℤ} {a b : ℕ}
    (hA1 : (p : ℤ) ∣ A ↔ 1 ≤ a) (hA2 : (p : ℤ) ^ 2 ∣ A ↔ 2 ≤ a) (hAuxBound3 : (p : ℤ) ^ 3 ∣ A ↔ 3 ≤ a)
    (hProbBound : (p : ℤ) ^ 3 ∣ B ↔ 3 ≤ b)
    (hD : ∀ m, (p : ℤ) ^ m ∣ discriminantForm A B ↔ discriminantForm A B = 0 ∨ m ≤ discriminantFactorValuation p A B)
    (hCaseA : a < 4 → 3 * a < 2 * b → discriminantForm A B ≠ 0 ∧ discriminantFactorValuation p A B ≤ 3 * a)
    (hCaseB : b < 6 → 2 * b < 3 * a → discriminantForm A B ≠ 0 ∧ discriminantFactorValuation p A B ≤ 2 * b)
    {k : ℕ} (hPowerBound3 : 9 ≤ k) :
    realIndicator (discriminantForm A B ≠ 0 ∧ ¬ (4 ≤ a ∧ 6 ≤ b) ∧
      ((a = 0 ∧ 2 ≤ discriminantFactorValuation p A B ∧ discriminantFactorValuation p A B + 1 = k + 2) ∨
        (1 ≤ a ∧ 2 ≤ b ∧ discriminantFactorValuation p A B = k + 2))) =
      realIndicator (HasUnitAAndDiscriminantDivisibility p (k + 1) A B) - realIndicator
          (HasUnitAAndDiscriminantDivisibility p (k + 2) A B) +
      (if 5 ≤ k then
        realIndicator (HasScaledDiscriminantDivisibility p (k - 4) A B) - realIndicator (HasScaledDiscriminantDivisibility p (k - 3) A B)
      else 0) + exceptionalExcessWeight p A B k := by
  simp only [local_correction_zero_of_nine_le hPowerBound3, show 5 ≤ k by omega, ite_true, HasUnitAAndDiscriminantDivisibility,
    HasScaledDiscriminantDivisibility, indicator_eq_int_cast, hA1, hA2, hAuxBound3, hProbBound, hD]
  simp only [add_zero, ← Int.cast_sub, ← Int.cast_add, Int.cast_inj]
  generalize discriminantFactorValuation p A B = v at *
  generalize discriminantForm A B = D at *
  split_ifs <;> omega

theorem large_prime_sieve_indicator_split : LargePrimeLocalWeightExpansion := by
  intro p hp hFifth A B
  have := Fact.mk hp
  obtain ⟨a, -, ha4, hA⟩ := exists_truncated_divisibility_order (p : ℤ) A (lo := 0) (c := 4) (by norm_num)
    (by simp)
  obtain ⟨b, -, hLeMul, hB⟩ := exists_truncated_divisibility_order (p : ℤ) B (lo := 0) (c := 6) (by norm_num)
    (by simp)
  have hA1 : (p : ℤ) ∣ A ↔ 1 ≤ a := by simpa using hA 1 (by norm_num)
  have hD : ∀ m, (p : ℤ) ^ m ∣ discriminantForm A B ↔ discriminantForm A B = 0 ∨ m ≤ discriminantFactorValuation p A B :=
    fun m => padicValInt_dvd_iff m _
  have hD1 : (p : ℤ) ∣ discriminantForm A B ↔ discriminantForm A B = 0 ∨ 1 ≤ discriminantFactorValuation p A B := by
    simpa using hD 1
  have hIneq2 : (p : ℤ) ^ (3 * a) ∣ 4 * A ^ 3 :=
    dvd_mul_of_dvd_right (by rw [pow_mul']; exact pow_dvd_pow_of_dvd ((hA a ha4).mpr le_rfl) 3) 4
  have hDvdSq : (p : ℤ) ^ (2 * b) ∣ 27 * B ^ 2 :=
    dvd_mul_of_dvd_right (by rw [pow_mul']; exact pow_dvd_pow_of_dvd ((hB b hLeMul).mpr le_rfl) 2) 27
  have hLow4 : discriminantForm A B = 0 ∨ min (3 * a) (2 * b) ≤ discriminantFactorValuation p A B :=
    (hD _).mp (dvd_add ((pow_dvd_pow _ (min_le_left _ _)).trans hIneq2)
      ((pow_dvd_pow _ (min_le_right _ _)).trans hDvdSq))
  have hCaseA : a < 4 → 3 * a < 2 * b → discriminantForm A B ≠ 0 ∧ discriminantFactorValuation p A B ≤ 3 * a := by
    intro ha hab
    have h := not_dvd_succ_pow_mul_exact_order (e := 3) hp (not_dvd_four_of_five_le hFifth) ((hA a ha4).mpr le_rfl)
      (by rw [hA (a + 1) (by omega)]; omega)
    rw [← dvd_add_left ((pow_dvd_pow _ (by omega : 3 * a + 1 ≤ 2 * b)).trans hDvdSq)] at h
    change ¬ _ ∣ discriminantForm A B at h
    rw [hD] at h
    push Not at h
    exact ⟨h.1, by omega⟩
  have hCaseB : b < 6 → 2 * b < 3 * a → discriminantForm A B ≠ 0 ∧ discriminantFactorValuation p A B ≤ 2 * b := by
    intro hb hab
    have h := not_dvd_succ_pow_mul_exact_order (e := 2) hp (large_prime_not_dvd_twenty_seven hp hFifth)
      ((hB b hLeMul).mpr le_rfl) (by rw [hB (b + 1) (by omega)]; omega)
    rw [← dvd_add_right ((pow_dvd_pow _ (by omega : 2 * b + 1 ≤ 3 * a)).trans hIneq2)] at h
    change ¬ _ ∣ discriminantForm A B at h
    rw [hD] at h
    push Not at h
    exact ⟨h.1, by omega⟩
  have hFiveLeP3 : ¬ p < 5 := by omega
  have hA2 := hA 2 (by norm_num)
  have hAuxBound3 := hA 3 (by norm_num)
  have hAFour := hA 4 le_rfl
  have hTwoLe := hB 2 (by norm_num)
  have hProbBound := hB 3 (by norm_num)
  have hBSq := hB 4 (by norm_num)
  have hBBound7 := hB 5 (by norm_num)
  have hSixthIterBound := hB 6 le_rfl
  have hIffCond : IsLocalCorrectionPrime p A B ↔
      (discriminantForm A B = 0 ∨ 2 ≤ discriminantFactorValuation p A B) ∧ (1 ≤ a → 2 ≤ b) := by
    simp only [IsLocalCorrectionPrime, hFiveLeP3, false_or, hA1, hTwoLe, hD]
  have hReductionBound : IsLocallyFourthSixthPrimitive p A B ↔ ¬ (4 ≤ a ∧ 6 ≤ b) := by
    simp only [IsLocallyFourthSixthPrimitive, hAFour, hSixthIterBound]
  have hModelBound : largePrimeConductorExponent p A B =
      if discriminantForm A B = 0 ∨ 1 ≤ discriminantFactorValuation p A B then if 1 ≤ a then 2 else 1 else 0 := by
    simp only [largePrimeConductorExponent, hFiveLeP3, hD1, hA1, ite_false]
  have hCompare : ∀ e, (discriminantForm A B ≠ 0 ∧ IsLocalCorrectionPrime p A B ∧ IsLocallyFourthSixthPrimitive p A B ∧
      excessDiscriminantExponent p A B + 2 = e) ↔ discriminantForm A B ≠ 0 ∧ ¬ (4 ≤ a ∧ 6 ≤ b) ∧
      ((a = 0 ∧ 2 ≤ discriminantFactorValuation p A B ∧ discriminantFactorValuation p A B + 1 = e) ∨
        (1 ≤ a ∧ 2 ≤ b ∧ discriminantFactorValuation p A B = e)) := by
    intro e
    rw [hIffCond, hReductionBound, excessDiscriminantExponent, hModelBound]
    generalize discriminantFactorValuation p A B = v at *
    generalize discriminantForm A B = D at *
    split_ifs <;> omega
  refine ⟨?_, ?_, fun k hk => ?_⟩
  · simp only [indicator_eq_int_cast, ← Int.cast_add, ← Int.cast_neg, Int.cast_inj]
    simp only [localSignedWeight, IsLocalCorrectionPrime, HasUnitAAndDiscriminantDivisibility, HasCoefficientDivisibility,
        hFiveLeP3, false_or, one_ne_zero, ite_false,
      ite_true, pow_one, hA1, hTwoLe, hD]
    generalize discriminantFactorValuation p A B = v at *
    generalize discriminantForm A B = D at *
    split_ifs <;> omega
  · apply Int.cast_injective (α := ℝ)
    rw [local_sieve_coeff_eq_indicator le_rfl, hCompare, realIndicator, Int.cast_zero]
    split_ifs with hc
    · revert hc hLow4
      generalize discriminantFactorValuation p A B = v
      omega
    · rfl
  · rw [local_sieve_coeff_eq_indicator (by omega), hCompare]
    rcases (show k ≤ 8 ∨ 9 ≤ k by omega) with hPowEight | hPowerBound3
    · exact indicator_split_low_orders hA1 hA2 hAuxBound3 hAFour hTwoLe hProbBound hBSq hBBound7 hSixthIterBound hD hLow4 hCaseA hCaseB
        ha4 hLeMul hk hPowEight
    · exact indicator_split_of_nine_le hA1 hA2 hAuxBound3 hProbBound hD hCaseA hCaseB hPowerBound3

end ArithmeticResults.ConductorCount2
