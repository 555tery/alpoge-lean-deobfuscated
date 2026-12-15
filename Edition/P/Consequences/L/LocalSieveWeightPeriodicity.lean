/- Reading edition
Shows that congruence modulo p^(6e) preserves the local sieve coefficient and, on its
nonzero support, the scale weight under the small prime stability hypothesis.
-/

module
public import P.Consequences.C.ConductorSieveAndTruncationStatements

@[expose] public section

namespace ArithmeticResults.ConductorCount2

open ArithmeticResults.DiscriminantCounting

private lemma pow_dvd_iff_of_modEq_pow {p m n : ℕ} {a b : ℤ} (h : a ≡ b [ZMOD (p : ℤ) ^ m])
    (hn : n ≤ m) : (p : ℤ) ^ n ∣ a ↔ (p : ℤ) ^ n ∣ b := by
  have hd : (p : ℤ) ^ n ∣ b - a := (pow_dvd_pow _ hn).trans h.dvd
  exact ⟨fun ha => by simpa using dvd_add ha hd, fun hb => by simpa using dvd_sub hb hd⟩

private lemma dvd_iff_of_modEq_pow {p m : ℕ} {a b : ℤ} (h : a ≡ b [ZMOD (p : ℤ) ^ m]) (hm : 1 ≤ m) :
    (p : ℤ) ∣ a ↔ (p : ℤ) ∣ b := by
  simpa using pow_dvd_iff_of_modEq_pow h hm

private lemma discriminant_mod_eq {m A B A' B' : ℤ} (hA : A ≡ A' [ZMOD m]) (hB : B ≡ B' [ZMOD m]) :
    discriminantForm A B ≡ discriminantForm A' B' [ZMOD m] := by
  unfold discriminantForm
  exact ((hA.pow 3).mul_left 4).add ((hB.pow 2).mul_left 27)

private lemma ne_zero_and_padic_val_eq_of_mod_eq {p m : ℕ} [Fact p.Prime] {D D' : ℤ}
    (h : D ≡ D' [ZMOD (p : ℤ) ^ m]) (hD : D ≠ 0) (hm : padicValInt p D < m) :
    D' ≠ 0 ∧ padicValInt p D' = padicValInt p D := by
  have hk := (pow_dvd_iff_of_modEq_pow h hm.le).1 ((padicValInt_dvd_iff _ _).2 (Or.inr le_rfl))
  have hkBound5 : ¬ (p : ℤ) ^ (padicValInt p D + 1) ∣ D' := by
    rw [← pow_dvd_iff_of_modEq_pow h hm, padicValInt_dvd_iff]
    omega
  have hD' : D' ≠ 0 := by
    rintro rfl
    exact hkBound5 (dvd_zero _)
  rw [padicValInt_dvd_iff] at hk hkBound5
  exact ⟨hD', le_antisymm (by omega) (hk.resolve_left hD')⟩

variable {p m : ℕ} {A B A' B' : ℤ}

private lemma sieve_condition_iff_of_modEq (hm : 2 ≤ m) (hA : A ≡ A' [ZMOD (p : ℤ) ^ m])
    (hB : B ≡ B' [ZMOD (p : ℤ) ^ m]) : IsLocalCorrectionPrime p A B ↔ IsLocalCorrectionPrime p A' B' := by
  unfold IsLocalCorrectionPrime
  rw [pow_dvd_iff_of_modEq_pow (discriminant_mod_eq hA hB) hm, dvd_iff_of_modEq_pow hA (by omega),
    pow_dvd_iff_of_modEq_pow hB hm]

private lemma local_primitivity_iff_of_modEq (hm : 6 ≤ m) (hA : A ≡ A' [ZMOD (p : ℤ) ^ m])
    (hB : B ≡ B' [ZMOD (p : ℤ) ^ m]) : IsLocallyFourthSixthPrimitive p A B ↔ IsLocallyFourthSixthPrimitive p A' B' := by
  unfold IsLocallyFourthSixthPrimitive
  rw [pow_dvd_iff_of_modEq_pow hA (by omega), pow_dvd_iff_of_modEq_pow hB hm]

private lemma large_prime_exponent_eq_of_modEq (hm : 1 ≤ m) (hA : A ≡ A' [ZMOD (p : ℤ) ^ m])
    (hB : B ≡ B' [ZMOD (p : ℤ) ^ m]) : largePrimeConductorExponent p A B = largePrimeConductorExponent p A' B' := by
  unfold largePrimeConductorExponent
  simp only [dvd_iff_of_modEq_pow (discriminant_mod_eq hA hB) hm, dvd_iff_of_modEq_pow hA hm]

private lemma large_prime_exponent_le_two : largePrimeConductorExponent p A B ≤ 2 := by
  unfold largePrimeConductorExponent
  split_ifs <;> omega

private lemma local_support_conditions_of_modEq {e : ℕ} [Fact p.Prime] (he : 2 ≤ e)
    (hA : A ≡ A' [ZMOD (p : ℤ) ^ (6 * e)]) (hB : B ≡ B' [ZMOD (p : ℤ) ^ (6 * e)])
    (h : discriminantForm A B ≠ 0 ∧ IsLocalCorrectionPrime p A B ∧ IsLocallyFourthSixthPrimitive p A B ∧
        excessDiscriminantExponent p A B + 2 = e) :
    discriminantForm A' B' ≠ 0 ∧ IsLocalCorrectionPrime p A' B' ∧ IsLocallyFourthSixthPrimitive p A' B' ∧
      excessDiscriminantExponent p A' B' + 2 = e := by
  obtain ⟨hD, hs, hr, hi⟩ := h
  have hT := large_prime_exponent_eq_of_modEq (by omega) hA hB
  have hle : largePrimeConductorExponent p A B ≤ 2 := large_prime_exponent_le_two
  unfold excessDiscriminantExponent at hi ⊢
  have hWitness : discriminantFactorValuation p A B < 6 * e := by omega
  obtain ⟨hD', hv'⟩ := ne_zero_and_padic_val_eq_of_mod_eq (discriminant_mod_eq hA hB) hD hWitness
  have hv'' : discriminantFactorValuation p A' B' = discriminantFactorValuation p A B := hv'
  refine ⟨hD', (sieve_condition_iff_of_modEq (by omega) hA hB).1 hs,
    (local_primitivity_iff_of_modEq (by omega) hA hB).1 hr, ?_⟩
  rw [hv'', ← hT]
  exact hi

theorem local_sieve_periodicity : LocalSievePeriodicity := by
  intro f hf p hp e A B A' B' hA hB
  have := Fact.mk hp
  obtain he | he := Nat.lt_or_ge e 2
  · refine ⟨?_, fun _ => by simp [localDiscriminantScale, he]⟩
    interval_cases e
    · simp [localSignedWeight]
    · have hs := sieve_condition_iff_of_modEq (by norm_num) hA hB
      by_cases h : IsLocalCorrectionPrime p A B
      · simp [localSignedWeight, h, hs.1 h]
      · simp [localSignedWeight, h, mt hs.2 h]
  have h0 : e ≠ 0 := by omega
  have h1 : e ≠ 1 := by omega
  have hiff : (discriminantForm A B ≠ 0 ∧ IsLocalCorrectionPrime p A B ∧ IsLocallyFourthSixthPrimitive p A B ∧
      excessDiscriminantExponent p A B + 2 = e) ↔ (discriminantForm A' B' ≠ 0 ∧ IsLocalCorrectionPrime p A' B' ∧
      IsLocallyFourthSixthPrimitive p A' B' ∧ excessDiscriminantExponent p A' B' + 2 = e) :=
    ⟨local_support_conditions_of_modEq he hA hB, local_support_conditions_of_modEq he hA.symm hB.symm⟩
  have hSign : localSignedWeight p e A B = localSignedWeight p e A' B' := by
    simp only [localSignedWeight, h0, h1, ↓reduceIte]
    split_ifs with h₁ h₂ h₂
    · rfl
    · exact absurd (hiff.1 h₁) h₂
    · exact absurd (hiff.2 h₂) h₁
    · rfl
  refine ⟨hSign, fun hNonzero => ?_⟩
  have hc : discriminantForm A B ≠ 0 ∧ IsLocalCorrectionPrime p A B ∧ IsLocallyFourthSixthPrimitive p A B ∧
      excessDiscriminantExponent p A B + 2 = e := by
    by_contra hc
    exact hNonzero (by simp only [localSignedWeight, h0, h1, ↓reduceIte, hc])
  by_cases hFifth : p < 5
  · have hPair23 : p = 2 ∨ p = 3 := by
      interval_cases p <;> simp_all (config := {decide := true})
    have hT : largePrimeConductorExponent p A B = 0 := by simp [largePrimeConductorExponent, hFifth]
    have hCongr3 : 6 * (discriminantFactorValuation p A B + 2) = 6 * e := by
      have := hc.2.2.2
      unfold excessDiscriminantExponent at this
      omega
    have hfeq := hf p hPair23 A B A' B' hc.1 (hCongr3 ▸ hA) (hCongr3 ▸ hB)
    simp only [localDiscriminantScale, hfeq]
  · simp [localDiscriminantScale, hFifth]

end ArithmeticResults.ConductorCount2
