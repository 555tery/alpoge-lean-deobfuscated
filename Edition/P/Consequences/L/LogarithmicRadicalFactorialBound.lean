/- Reading edition
Combines prime valuation bounds involving d and d! to bound log N by d log rad(N) + d² log
d for nonzero N.
-/

module
public import P.AdditionalResults.A.AbcAndEffectiveNumberFieldVariants

@[expose] public section

namespace ArithmeticResults.DegreeTheory

open StatementData Real

theorem log_le_radical_of_valuation_bounds {N d : ℕ} (hN : N ≠ 0)
    (h : ∀ l : ℕ, l.Prime → padicValNat l N ≤ d * (1 + padicValNat l d.factorial)) :
    log N ≤ d * log (abcRadical N) + (d : ℝ) ^ 2 * log d := by
  have hMemRadical : abcRadical N ≠ 0 := by
    unfold abcRadical
    exact Finset.prod_ne_zero_iff.mpr fun p hp => (Nat.prime_of_mem_primeFactors hp).ne_zero
  have hfac : d.factorial ≠ 0 := d.factorial_ne_zero
  have hM : abcRadical N ^ d * d.factorial ^ d ≠ 0 := mul_ne_zero (pow_ne_zero _ hMemRadical) (pow_ne_zero _ hfac)
  have hdvd : N ∣ abcRadical N ^ d * d.factorial ^ d := by
    rw [← Nat.factorization_prime_le_iff_dvd hN hM]
    intro l hl
    by_cases hLevelParam : l ∣ N
    · have hlDvdRad : l ∣ abcRadical N :=
        Finset.dvd_prod_of_mem _ (Nat.mem_primeFactors.mpr ⟨hl, hLevelParam, hN⟩)
      have h1 : 1 ≤ (abcRadical N).factorization l :=
        (hl.dvd_iff_one_le_factorization hMemRadical).mp hlDvdRad
      rw [Nat.factorization_mul (pow_ne_zero _ hMemRadical) (pow_ne_zero _ hfac), Nat.factorization_pow,
        Nat.factorization_pow, Finsupp.add_apply, Finsupp.smul_apply, Finsupp.smul_apply,
        smul_eq_mul, smul_eq_mul, Nat.factorization_def N hl, Nat.factorization_def d.factorial hl]
      calc padicValNat l N ≤ d * (1 + padicValNat l d.factorial) := h l hl
        _ ≤ d * (abcRadical N).factorization l + d * padicValNat l d.factorial := by nlinarith
    · rw [Nat.factorization_eq_zero_of_not_dvd hLevelParam]
      exact Nat.zero_le _
  have hle : N ≤ abcRadical N ^ d * d.factorial ^ d := Nat.le_of_dvd (Nat.pos_of_ne_zero hM) hdvd
  have hNCastPos : (0 : ℝ) < N := by exact_mod_cast Nat.pos_of_ne_zero hN
  have hRadPos2 : (0 : ℝ) < abcRadical N := by exact_mod_cast Nat.pos_of_ne_zero hMemRadical
  have hStrictPos2 : (0 : ℝ) < d.factorial := by exact_mod_cast Nat.factorial_pos d
  have hLogAux16 : log (d.factorial : ℝ) ≤ d * log d := by
    rw [← Real.log_pow]
    apply Real.log_le_log hStrictPos2
    exact_mod_cast Nat.factorial_le_pow d
  calc log N ≤ log ((abcRadical N : ℝ) ^ d * (d.factorial : ℝ) ^ d) := by
        apply Real.log_le_log hNCastPos
        exact_mod_cast hle
    _ = d * log (abcRadical N) + d * log d.factorial := by
        rw [Real.log_mul (by positivity) (by positivity), Real.log_pow, Real.log_pow]
    _ ≤ d * log (abcRadical N) + d * (d * log d) := by gcongr
    _ = d * log (abcRadical N) + (d : ℝ) ^ 2 * log d := by ring

end ArithmeticResults.DegreeTheory
