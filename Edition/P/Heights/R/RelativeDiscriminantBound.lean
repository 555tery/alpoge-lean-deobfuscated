/- Reading edition
Bounds the growth of root discriminants in a number field extension unramified away from
primes dividing N, by 2·[L:ℚ]²·log N, assuming each prime exponent in the discriminant is
at most degree squared.
-/

import Mathlib
set_option autoImplicit false

namespace CanonicalHeights2.P.RelativeDiscriminantBound
open NumberField Module IsDedekindDomain
attribute [local instance] FractionRing.liftAlgebra

theorem reduction_main (K L : Type) [Field K] [NumberField K] [Field L] [NumberField L] [Algebra K L] {N : ℕ} (hNPos31 : 0 < N)
    (hDiscrFactor : ∀ p : ℕ, p.Prime → (discr L).natAbs.factorization p ≤ finrank ℚ L ^ 2)
    (h : ∀ v : HeightOneSpectrum (𝓞 L), (N : 𝓞 L) ∉ v.asIdeal → v.asIdeal.ramificationIdx (𝓞 K) = 1) :
    finrank ℚ L * (Real.log |(discr L : ℝ)| / finrank ℚ L - Real.log |(discr K : ℝ)| / finrank ℚ K) ≤ 2 * finrank ℚ L ^ 2 * Real.log N := by
  have e := natAbs_discr_eq_absNorm_differentIdeal_mul_natAbs_discr_pow K (𝓞 K) L (𝓞 L)
  have hNonneg2 : (discr L).natAbs ≠ 0 := Int.natAbs_ne_zero.2 (discr_ne_zero L)
  have K0 : (discr K).natAbs ≠ 0 := Int.natAbs_ne_zero.2 (discr_ne_zero K)
  have pr : ∀ p : ℕ, p.Prime → p ∣ Ideal.absNorm (differentIdeal (𝓞 K) (𝓞 L)) → p ∣ N := fun p hp d => by
    obtain ⟨P, m, u, coordWeight⟩ := Ideal.exists_isMaximal_dvd_of_dvd_absNorm' hp _ d
    have P0 : P ≠ ⊥ := Ring.ne_bot_of_isMaximal_of_not_isField m (RingOfIntegers.not_isField L)
    have k : (N : 𝓞 L) ∈ P := by_contra fun c =>
      not_dvd_differentIdeal_iff.2 (Ideal.ramificationIdx_eq_one_iff.1 (h ⟨P, m.isPrime, P0⟩ c)) coordWeight
    have : (N : ℤ) ∈ P.under ℤ := by simpa [Ideal.mem_comap] using k
    rwa [u, Ideal.mem_span_singleton, Int.natCast_dvd_natCast] at this
  generalize Ideal.absNorm (differentIdeal (𝓞 K) (𝓞 L)) = n at e pr
  have n0 : n ≠ 0 := left_ne_zero_of_mul (e ▸ hNonneg2)
  have d : n ∣ N ^ finrank ℚ L ^ 2 := (Nat.factorization_prime_le_iff_dvd n0 (pow_ne_zero _ hNPos31.ne')).1 fun p hp => by
    by_cases c : p ∣ n
    · rw [Nat.factorization_pow, Finsupp.smul_apply, smul_eq_mul]
      exact (((Nat.factorization_le_iff_dvd n0 hNonneg2).2 ⟨_, e⟩ p).trans (hDiscrFactor p hp)).trans (Nat.le_mul_of_pos_right _ (hp.factorization_pos_of_dvd hNPos31.ne' (pr p hp c)))
    · rw [Nat.factorization_eq_zero_of_not_dvd c]
      exact Nat.zero_le _
  have l : Real.log n ≤ (finrank ℚ L : ℝ) ^ 2 * Real.log N := by
    have : (n : ℝ) ≤ N ^ finrank ℚ L ^ 2 := by exact_mod_cast Nat.le_of_dvd (pow_pos hNPos31 _) d
    have := Real.log_le_log (by positivity) this
    rwa [Real.log_pow, Nat.cast_pow] at this
  have a : Real.log |(discr L : ℝ)| = Real.log n + finrank K L * Real.log |(discr K : ℝ)| := by
    rw [← Int.cast_abs, ← Nat.cast_natAbs, ← Int.cast_abs, ← Nat.cast_natAbs, e, Nat.cast_mul, Nat.cast_pow, Real.log_mul (by positivity) (by positivity), Real.log_pow]
  have t : (finrank ℚ L : ℝ) = finrank ℚ K * finrank K L := by exact_mod_cast (finrank_mul_finrank ℚ K L).symm
  have hK6 : (0 : ℝ) < finrank ℚ K := by exact_mod_cast finrank_pos
  have relativeMass : (0 : ℝ) < finrank ℚ L := by exact_mod_cast finrank_pos
  have q : finrank ℚ L * (Real.log |(discr L : ℝ)| / finrank ℚ L - Real.log |(discr K : ℝ)| / finrank ℚ K) = Real.log n := by
    rw [mul_sub, mul_div_cancel₀ _ relativeMass.ne', a, t]
    field_simp
    ring
  have := mul_nonneg (sq_nonneg (finrank ℚ L : ℝ)) (Real.log_natCast_nonneg N)
  rw [q]
  linarith
end CanonicalHeights2.P.RelativeDiscriminantBound
