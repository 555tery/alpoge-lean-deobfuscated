/- Reading edition
Identifies rational integer ideals with ideals of ℤ, proves that absolute norms
distinguish height one primes and characterizes nonunit valuation by divisibility.
-/

import Mathlib
import P.Arithmetic.R.RationalHeightAndRadicalStatements

namespace ArithmeticCore.E.AdmissibleBounds
open NumberField IsDedekindDomain

noncomputable def ratIntegersEquivInt : 𝓞 ℚ ≃+* ℤ := Rat.ringOfIntegersEquiv

theorem equiv_mem_map_iff (I : Ideal (𝓞 ℚ)) (x : 𝓞 ℚ) : ratIntegersEquivInt x ∈ I.map ratIntegersEquivInt ↔ x ∈ I := by
  constructor
  · intro h
    obtain ⟨y, hy, hyx⟩ := (Ideal.mem_map_iff_of_surjective ratIntegersEquivInt ratIntegersEquivInt.surjective).1 h
    exact ratIntegersEquivInt.injective hyx ▸ hy
  · exact Ideal.mem_map_of_mem ratIntegersEquivInt

theorem absNorm_eq_absNorm_map (I : Ideal (𝓞 ℚ)) :
    Ideal.absNorm I = Ideal.absNorm (I.map ratIntegersEquivInt) := by
  rw [Ideal.absNorm_apply, Ideal.absNorm_apply, Submodule.cardQuot_apply, Submodule.cardQuot_apply]
  exact Nat.card_congr (Ideal.quotientEquiv I (I.map ratIntegersEquivInt) ratIntegersEquivInt rfl).toEquiv

theorem span_absNorm_eq_map (I : Ideal (𝓞 ℚ)) :
    Ideal.span {((Ideal.absNorm I : ℕ) : ℤ)} = I.map ratIntegersEquivInt := by
  rw [absNorm_eq_absNorm_map]
  exact Int.ideal_span_absNorm_eq_self _

theorem intCast_mem_iff_absNorm_dvd (I : Ideal (𝓞 ℚ)) (n : ℤ) :
    (n : 𝓞 ℚ) ∈ I ↔ ((Ideal.absNorm I : ℕ) : ℤ) ∣ n := by
  rw [← Ideal.mem_span_singleton, span_absNorm_eq_map, ← equiv_mem_map_iff, map_intCast, Int.cast_id]

theorem prime_absNorm_heightOne (v : HeightOneSpectrum (𝓞 ℚ)) : (Ideal.absNorm v.asIdeal).Prime := by
  haveI := v.isPrime
  have hMapPrime : (v.asIdeal.map ratIntegersEquivInt).IsPrime := Ideal.map_isPrime_of_equiv ratIntegersEquivInt
  rw [← span_absNorm_eq_map] at hMapPrime
  have h0 : ((Ideal.absNorm v.asIdeal : ℕ) : ℤ) ≠ 0 := by
    rw [Nat.cast_ne_zero, Ne, Ideal.absNorm_eq_zero_iff]
    exact v.ne_bot
  exact Nat.prime_iff_prime_int.2 ((Ideal.span_singleton_prime h0).1 hMapPrime)

theorem prime_norm_and_valuation_ne_one_iff : PrimeNormValuationCriterion := by
  intro v
  refine ⟨prime_absNorm_heightOne v, fun n _ => ?_⟩
  have h2 : v.valuation ℚ (n : ℚ) = v.intValuation (n : 𝓞 ℚ) := by
    have := HeightOneSpectrum.valuation_of_algebraMap (K := ℚ) v (n : 𝓞 ℚ)
    simpa using this
  rw [h2, ← intCast_mem_iff_absNorm_dvd, ← HeightOneSpectrum.intValuation_lt_one_iff_mem]
  exact ⟨fun h => lt_of_le_of_ne (HeightOneSpectrum.intValuation_le_one v _) h, ne_of_lt⟩

theorem heightOne_absNorm_injective : PrimeNormInjective := by
  intro v w h
  have h1 : Ideal.absNorm v.asIdeal = Ideal.absNorm w.asIdeal := h
  have h' : v.asIdeal.map ratIntegersEquivInt = w.asIdeal.map ratIntegersEquivInt := by
    rw [← span_absNorm_eq_map, ← span_absNorm_eq_map, h1]
  apply HeightOneSpectrum.ext
  ext x
  rw [← equiv_mem_map_iff, h', equiv_mem_map_iff]

end ArithmeticCore.E.AdmissibleBounds
