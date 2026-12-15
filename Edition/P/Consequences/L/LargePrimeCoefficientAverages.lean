/- Reading edition
Combines the local indicator decomposition with residue densities to evaluate correction
terms and weighted prime power coefficients at primes at least five.
-/

module
public import P.Consequences.S.SieveEulerProductSpecifications

public section

namespace ArithmeticResults.ConductorCount2

private lemma residue_average_add (m : ℕ) (φ ψ : ℤ → ℤ → ℝ) :
    residuePairAverage m (fun A B => φ A B + ψ A B) = residuePairAverage m φ + residuePairAverage m ψ := by
  simp only [residuePairAverage, Finset.sum_add_distrib, add_div]

private lemma residue_average_sub (m : ℕ) (φ ψ : ℤ → ℤ → ℝ) :
    residuePairAverage m (fun A B => φ A B - ψ A B) = residuePairAverage m φ - residuePairAverage m ψ := by
  simp only [residuePairAverage, Finset.sum_sub_distrib, sub_div]

private lemma residue_average_neg (m : ℕ) (φ : ℤ → ℤ → ℝ) :
    residuePairAverage m (fun A B => -φ A B) = -residuePairAverage m φ := by
  simp only [residuePairAverage, Finset.sum_neg_distrib, neg_div]

private lemma residue_average_mul_const (m : ℕ) (φ : ℤ → ℤ → ℝ) (c : ℝ) :
    residuePairAverage m (fun A B => φ A B * c) = residuePairAverage m φ * c := by
  simp only [residuePairAverage, ← Finset.sum_mul, div_mul_eq_mul_div]

private lemma residue_average_zero (m : ℕ) : residuePairAverage m (fun _ _ => 0) = 0 := by
  simp [residuePairAverage]

private lemma sieve_coeff_prime_pow {p : ℕ} (hp : p.Prime) (e : ℕ) (A B : ℤ) :
    signedWeight (p ^ e) A B = localSignedWeight p e A B := by
  rw [signedWeight, hp.factorization_pow, Finsupp.prod_single_index (by simp [localSignedWeight])]

private lemma global_weight_prime_pow (f : ℕ → ℤ → ℤ → ℕ) {p : ℕ} (hp : p.Prime) (e : ℕ)
    (A B : ℤ) : discriminantScale2 f (p ^ e) A B = localDiscriminantScale f p e A B := by
  rw [discriminantScale2, hp.factorization_pow, Finsupp.prod_single_index (by simp [localDiscriminantScale])]

private lemma large_prime_local_weight (f : ℕ → ℤ → ℤ → ℕ) {p : ℕ} (hFifth : 5 ≤ p) (k : ℕ) (A B : ℤ) :
    localDiscriminantScale f p (k + 2) A B = (p : ℝ) ^ k := by
  simp [localDiscriminantScale, show ¬ p < 5 by omega]

private lemma local_correction_average (hProduct3 : CoefficientDivisibilityDensity) (hStarEq : ScaledUnitADiscriminantDensity) {p : ℕ}
    (hp : p.Prime) (hFifth : 5 ≤ p) (k : ℕ) :
    residuePairAverage (p ^ ((k + 2) * 6)) (fun A B => exceptionalExcessWeight p A B k) =
      if k = 1 ∨ k = 2 then (1 - 1 / (p : ℝ)) / (p : ℝ) ^ (k + 2)
      else if k = 4 ∨ k = 6 ∨ k = 7 ∨ k = 8 then (1 - 1 / (p : ℝ)) / (p : ℝ) ^ (k + 1)
      else 0 := by
  have hp0 : (p : ℝ) ≠ 0 := by exact_mod_cast hp.ne_zero
  rcases (show k ≤ 8 ∨ 9 ≤ k by omega) with hk | hk
  · interval_cases k <;>
      simp (disch := omega) [exceptionalExcessWeight, residue_average_sub, residue_average_zero,
        hProduct3 p hp.one_lt.le, hStarEq p hp hFifth]
    all_goals field_simp
    all_goals ring
  · obtain ⟨j, rfl⟩ : ∃ j, k = j + 9 := ⟨k - 9, by omega⟩
    split_ifs with h₁ h₂
    · omega
    · omega
    · exact residue_average_zero _

private lemma large_prime_sieve_coeff_average (hsplit : LargePrimeLocalWeightExpansion) (hNodal2 : UnitADiscriminantDensity)
    (hProduct3 : CoefficientDivisibilityDensity) (hStarEq : ScaledUnitADiscriminantDensity) {p : ℕ} (hp :
        p.Prime) (hFifth : 5 ≤ p) (k : ℕ) :
    residuePairAverage (p ^ ((k + 2) * 6)) (fun A B => (localSignedWeight p (k + 2) A B : ℝ)) =
      positiveExcessDensity p k := by
  have hp0 : (p : ℝ) ≠ 0 := by exact_mod_cast hp.ne_zero
  rcases Nat.eq_zero_or_pos k with rfl | hk
  · simp [(hsplit p hp hFifth _ _).2.1, residuePairAverage, positiveExcessDensity]
  have hSign : (fun A B => (localSignedWeight p (k + 2) A B : ℝ)) = fun A B =>
      realIndicator (HasUnitAAndDiscriminantDivisibility p (k + 1) A B) - realIndicator
          (HasUnitAAndDiscriminantDivisibility p (k + 2) A B) +
      ((if 5 ≤ k then
        realIndicator (HasScaledDiscriminantDivisibility p (k - 4) A B) - realIndicator (HasScaledDiscriminantDivisibility p (k - 3) A B)
      else 0) + exceptionalExcessWeight p A B k) := by
    funext A B
    rw [(hsplit p hp hFifth A B).2.2 k hk, add_assoc]
  rw [hSign, residue_average_add, residue_average_sub, residue_average_add,
    local_correction_average hProduct3 hStarEq hp hFifth,
    hNodal2 p hp hFifth _ _ (by omega) (by omega), hNodal2 p hp hFifth _ _ (by omega) (by omega)]
  rcases lt_or_ge k 5 with h5 | h5
  · simp only [not_le.mpr h5, hk.ne', ↓reduceIte, residue_average_zero, positiveExcessDensity]
    field_simp
    ring
  · obtain ⟨j, rfl⟩ : ∃ j, k = j + 5 := ⟨k - 5, by omega⟩
    rw [show j + 5 - 4 = j + 1 by omega, show j + 5 - 3 = j + 2 by omega]
    simp only [h5, hk.ne', ↓reduceIte, residue_average_sub, positiveExcessDensity,
      hStarEq p hp hFifth (j + 1) ((j + 5 + 2) * 6) (by omega) (by omega),
      hStarEq p hp hFifth (j + 2) ((j + 5 + 2) * 6) (by omega) (by omega)]
    field_simp
    ring

theorem large_prime_coefficients_of_densities : LargePrimeFormulaFromDensities := by
  intro hsplit hNodal2 hProduct3 hStarEq f p hp hFifth
  have hp0 : (p : ℝ) ≠ 0 := by exact_mod_cast hp.ne_zero
  refine ⟨?_, fun k => ?_⟩
  · have hcoeff : weightedResidueAverage f p = weightedResidueAverage f (p ^ 1) := by rw [pow_one]
    have hSign : (fun A B => (localSignedWeight p 1 A B : ℝ)) = fun A B =>
        -(realIndicator (HasUnitAAndDiscriminantDivisibility p 2 A B) + realIndicator (HasCoefficientDivisibility   p 1 2 A B)) :=
      funext₂ fun A B => (hsplit p hp hFifth A B).1
    rw [hcoeff, weightedResidueAverage]
    simp only [sieve_coeff_prime_pow hp, global_weight_prime_pow f hp]
    simp only [localDiscriminantScale, Nat.one_lt_two, ↓reduceIte, Real.one_rpow, mul_one, ← pow_mul, hSign,
      residue_average_neg, residue_average_add, hNodal2 p hp hFifth 2 (1 *      6) (by omega) (by omega),
      hProduct3 p hp.one_lt.le 1 2 (1 * 6) (by omega) (by omega)]
    field_simp
    ring
  · simp only [weightedResidueAverage, sieve_coeff_prime_pow hp, global_weight_prime_pow f hp,
      large_prime_local_weight f hFifth, residue_average_mul_const, ← pow_mul,
      large_prime_sieve_coeff_average hsplit hNodal2 hProduct3 hStarEq hp hFifth]

end ArithmeticResults.ConductorCount2
