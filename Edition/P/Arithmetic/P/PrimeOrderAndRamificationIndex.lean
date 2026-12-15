/- Reading edition
Shows that a prime ideal whose valuation sends a rational prime below one lies over that
prime and identifies its vanishing order with the ramification index.
-/

module
public import P.Arithmetic.Q.QuarticRootCollisionsAndRamification

@[expose] public section

noncomputable section

namespace ArithmeticCore.IntegralPointXBound.ArithmeticHeightEstimates

open IsDedekindDomain NumberField

namespace PrimeOrderRamificationIndex

variable {F : Type} [Field F] [NumberField F]

theorem valuationOrder_eq_count_factors (v : HeightOneSpectrum (𝓞 F)) {r : 𝓞 F} (hr : r ≠ 0) :
    ArithmeticResults.projectiveVanishingOrder v (algebraMap (𝓞 F) F r) =
      (Associates.mk v.asIdeal).count (Associates.mk (Ideal.span {r})).factors := by
  unfold ArithmeticResults.projectiveVanishingOrder
  rw [HeightOneSpectrum.valuation_of_algebraMap, HeightOneSpectrum.intValuation_if_neg v hr,
    WithZero.log_exp, neg_neg]

theorem lies_over_of_prime_valuation_lt_one (v : HeightOneSpectrum (𝓞 F)) {p : ℕ} (hp : p.Prime)
    (hWitness : v.valuation F (p : F) < 1) : v.asIdeal.LiesOver (Ideal.span {(p : ℤ)}) := by
  have hmem : ((p : ℤ) : 𝓞 F) ∈ v.asIdeal := by
    have h := (HeightOneSpectrum.valuation_lt_one_iff_mem (K := F) v (p : 𝓞 F)).1
      (by simpa using hWitness)
    simpa using h
  exact (Ideal.liesOver_span_iff v.isPrime.ne_top (Nat.prime_iff_prime_int.mp hp)).mpr hmem

end PrimeOrderRamificationIndex

open PrimeOrderRamificationIndex in
theorem prime_order_eq_ramification_index : PrimeOrderRamificationIndex := by
  intro F _ _ v p hp hWitness
  have hLiesOver6 := lies_over_of_prime_valuation_lt_one v hp hWitness
  have hp0 : (p : 𝓞 F) ≠ 0 := by exact_mod_cast hp.ne_zero
  have hSpan : Ideal.span {(p : ℤ)} ≠ ⊥ := by
    simpa [Ideal.span_singleton_eq_bot] using hp.ne_zero
  have hMapEq12 : (Ideal.span {(p : ℤ)}).map (algebraMap ℤ (𝓞 F)) = Ideal.span {(p : 𝓞 F)} := by
    rw [Ideal.map_span, Set.image_singleton]
    simp
  have hpAux5 : (p : F) = algebraMap (𝓞 F) F (p : 𝓞 F) := by simp
  rw [hpAux5, valuationOrder_eq_count_factors v hp0, ← Ideal.ramificationIdx'_eq_ramificationIdx _ _ hSpan,
    Ideal.IsDedekindDomain.ramificationIdx'_eq_normalizedFactors_count (by rw [hMapEq12]; simpa
        [Ideal.span_singleton_eq_bot] using hp0) v.isPrime v.ne_bot,
    hMapEq12, Ideal.count_associates_factors_eq ?_ v.isPrime v.ne_bot]
  · simpa [Ideal.zero_eq_bot, Ideal.span_singleton_eq_bot] using hp0

end ArithmeticCore.IntegralPointXBound.ArithmeticHeightEstimates
