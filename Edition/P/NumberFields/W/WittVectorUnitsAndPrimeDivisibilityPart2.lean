/- Reading edition
Characterizes units and membership in the prime ideal by the zeroth Witt coefficient and
proves that divisibility by every prime power forces vanishing.
-/

import P.NumberFields.A.ArithmeticModelsByRestrictionOfScalarsPart2

noncomputable section
namespace ArithmeticCore.NumberFields
open AuxiliaryTheory NumberField Module Polynomial

private lemma ResidueClosureWittVectors.coeff_zero_ne_zero_of_isUnit (P : Nat.Primes) {x : ResidueClosureWittVectors P} (hx : IsUnit x) :
    x.coeff 0 ≠ 0 := by
  have h := (WittVector.constantCoeff : ResidueClosureWittVectors P →+* _).isUnit_map hx
  rw [WittVector.constantCoeff_apply] at h
  exact h.ne_zero

theorem ResidueClosureWittVectors.mem_span_prime_iff_coeff_zero_eq_zero (P : Nat.Primes) (x : ResidueClosureWittVectors P) :
    x ∈ Ideal.span {((P : ℕ) : ResidueClosureWittVectors P)} ↔ x.coeff 0 = 0 := by
  rw [Ideal.mem_span_singleton]
  constructor
  · rintro ⟨y, rfl⟩
    rw [← WittVector.constantCoeff_apply, map_mul, WittVector.constantCoeff_apply,
      WittVector.coeff_p_zero, zero_mul]
  · intro hx
    by_cases h0 : x = 0
    · rw [h0]
      exact dvd_zero _
    obtain ⟨m, b, rfl⟩ := WittVector.exists_eq_pow_p_mul' x h0
    rcases m with - | m
    · rw [pow_zero, one_mul] at hx
      exact absurd hx (ResidueClosureWittVectors.coeff_zero_ne_zero_of_isUnit P b.isUnit)
    · rw [pow_succ, mul_comm _ ((P : ℕ) : ResidueClosureWittVectors P), mul_assoc]
      exact dvd_mul_right _ _

theorem ResidueClosureWittVectors.isUnit_iff_coeff_zero_ne_zero (P : Nat.Primes) (x : ResidueClosureWittVectors P) :
    IsUnit x ↔ x.coeff 0 ≠ 0 :=
  ⟨ResidueClosureWittVectors.coeff_zero_ne_zero_of_isUnit P, WittVector.isUnit_of_coeff_zero_ne_zero x⟩

theorem ResidueClosureWittVectors.eq_zero_of_all_prime_powers_dvd (P : Nat.Primes) (x : ResidueClosureWittVectors P)
    (h : ∀ k : ℕ, ((P : ℕ) : ResidueClosureWittVectors P) ^ k ∣ x) :
    x = 0 := by
  by_contra h0
  obtain ⟨m, b, hb⟩ := WittVector.exists_eq_pow_p_mul' x h0
  have hp0 : ((P : ℕ) : ResidueClosureWittVectors P) ≠ 0 := WittVector.p_nonzero _ _
  have hdvd : ((P : ℕ) : ResidueClosureWittVectors P) ∣ (b : ResidueClosureWittVectors P) := by
    have := h (m + 1)
    rw [hb, pow_succ] at this
    exact (mul_dvd_mul_iff_left (pow_ne_zero m hp0)).mp this
  exact (WittVector.irreducible (P : ℕ)).not_isUnit (isUnit_of_dvd_unit hdvd b.isUnit)

end ArithmeticCore.NumberFields
