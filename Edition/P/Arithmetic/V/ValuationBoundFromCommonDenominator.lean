/- Reading edition
Bounds the absolute normalized valuation of a number field element when a common nonzero
integer makes both the element and its inverse integral.
-/

module
public import P.Arithmetic.V.ValuationModelReductionStatements

@[expose] public section

namespace ArithmeticCore.UniformSelection.Approximation3

open NumberField IsDedekindDomain ArithmeticCore.UniformSelection.Core

variable {L : Type} [Field L] [NumberField L]

theorem int_cast_not_mem_as_ideal_of_not_dvd {w : pairConsistencyIndicator L} {q : ℕ} (hw : Over w q) {u : ℤ}
    (hu : ¬ (q : ℤ) ∣ u) : (u : 𝓞 L) ∉ w.asIdeal := by
  intro hmem
  obtain ⟨a, b, hab⟩ := (Nat.prime_iff_prime_int.mp hw.1).coprime_iff_not_dvd.2 hu
  have h : ((a * q + b * u : ℤ) : 𝓞 L) ∈ w.asIdeal := by
    push_cast
    exact add_mem (Ideal.mul_mem_left _ _ hw.2) (Ideal.mul_mem_left _ _ hmem)
  rw [hab, Int.cast_one] at h
  exact w.isPrime.ne_top ((Ideal.eq_top_iff_one _).2 h)

theorem valuation_int_cast_eq_one_of_not_dvd2 {w : pairConsistencyIndicator L} {q : ℕ} (hw : Over w q) {u : ℤ}
    (hu : ¬ (q : ℤ) ∣ u) : w.valuation L (u : L) = 1 := by
  rw [show (u : L) = algebraMap (𝓞 L) L (u : 𝓞 L) from (map_intCast _ _).symm,
    HeightOneSpectrum.valuation_eq_one_iff_notMem]
  exact int_cast_not_mem_as_ideal_of_not_dvd hw hu

theorem valuation_prime_lt_one_of_over {w : pairConsistencyIndicator L} {q : ℕ} (hw : Over w q) : w.valuation L (q : L) < 1 := by
  rw [show (q : L) = algebraMap (𝓞 L) L (q : 𝓞 L) from (map_natCast _ _).symm,
    HeightOneSpectrum.valuation_lt_one_iff_mem]
  exact hw.2

theorem valuation_le_one_of_is_integral14 (w : pairConsistencyIndicator L) {x : L} (hx : IsIntegral ℤ x) :
    w.valuation L x ≤ 1 := by
  rw [show x = algebraMap (𝓞 L) L ⟨x, hx⟩ from rfl]
  exact w.valuation_le_one _

theorem order_bound_of_integral_inverse_pair {w : pairConsistencyIndicator L} {q : ℕ} {v : ℤ} {y y' : L} (hw :
    Over w q) (hWitness : v ≠ 0)
    (hyy' : y * y' = 1) (hy : IsIntegral ℤ ((v : L) * y)) (hy' : IsIntegral ℤ ((v : L) * y')) :
    0 < ord2 w (q : L) ∧ |ord2 w y| ≤ (padicValInt q v : ℤ) * ord2 w (q : L) := by
  haveI : Fact q.Prime := ⟨hw.1⟩
  obtain ⟨u, hu⟩ := padicValInt_dvd (p := q) v
  have hQLower2 : ¬ (q : ℤ) ∣ u := by
    rintro ⟨c, rfl⟩
    have hdvd : (q : ℤ) ^ (padicValInt q v + 1) ∣ v := ⟨c, hu.trans (by ring)⟩
    rcases (padicValInt_dvd_iff (padicValInt q v + 1) v).1 hdvd with h | h
    · exact hWitness h
    · omega
  have hFactorEq13 : (v : L) = (q : L) ^ padicValInt q v * (u : L) := by
    have h := congrArg (fun t : ℤ => (t : L)) hu
    push_cast at h
    exact h
  have hqPos2 : w.valuation L (q : L) ≠ 0 :=
    (Valuation.ne_zero_iff _).2 (Nat.cast_ne_zero.2 hw.1.ne_zero)
  have hy0 : w.valuation L y ≠ 0 := (Valuation.ne_zero_iff _).2 (left_ne_zero_of_mul_eq_one hyy')
  have hPrimePos : w.valuation L y' ≠ 0 := (Valuation.ne_zero_iff _).2 (right_ne_zero_of_mul_eq_one hyy')
  have hPowNeZero2 : w.valuation L (q : L) ^ padicValInt q v ≠ 0 := pow_ne_zero _ hqPos2
  have hValuation9 : w.valuation L (v : L) = w.valuation L (q : L) ^ padicValInt q v := by
    rw [hFactorEq13, map_mul, map_pow, valuation_int_cast_eq_one_of_not_dvd2 hw hQLower2, mul_one]
  have hb : WithZero.log (w.valuation L (q : L)) < 0 := by
    rw [← WithZero.log_one, WithZero.log_lt_log hqPos2 one_ne_zero]
    exact valuation_prime_lt_one_of_over hw
  have key : ∀ z : L, w.valuation L z ≠ 0 → IsIntegral ℤ ((v : L) * z) →
      (padicValInt q v : ℤ) * WithZero.log (w.valuation L (q : L)) + WithZero.log (w.valuation L z) ≤ 0 := by
    intro z hz hint
    have h1 := valuation_le_one_of_is_integral14 w hint
    rw [map_mul, hValuation9] at h1
    rw [← WithZero.log_le_log (mul_ne_zero hPowNeZero2 hz) one_ne_zero, WithZero.log_one,
      WithZero.log_mul hPowNeZero2 hz, WithZero.log_pow, nsmul_eq_mul] at h1
    exact h1
  have h1 := key y hy0 hy
  have h2 := key y' hPrimePos hy'
  have h3 : WithZero.log (w.valuation L y) + WithZero.log (w.valuation L y') = 0 := by
    rw [← WithZero.log_mul hy0 hPrimePos, ← map_mul, hyy', map_one, WithZero.log_one]
  unfold ord2
  refine ⟨by linarith, abs_le.2 ⟨by linarith, by linarith⟩⟩

theorem normalized_order_denominator_bound : NormalizedOrderDenominatorBound := by
  intro L _ _ w q v y y' hw hWitness hyy' hy hy'
  obtain ⟨hq, hle⟩ := order_bound_of_integral_inverse_pair hw hWitness hyy' hy hy'
  have hQPos3 : (0 : ℝ) < (ord2 w (q : L) : ℝ) := by exact_mod_cast hq
  unfold normalizedValue2
  rw [abs_div, abs_of_pos hQPos3, div_le_iff₀ hQPos3]
  exact_mod_cast hle

end ArithmeticCore.UniformSelection.Approximation3
