/- Reading edition
Proves that the rational prime lies outside the square of the reduction kernel of any
homomorphism from number field integers to Witt vectors.
-/

import P.NumberFields.W.WittVectorUnitsAndPrimeDivisibilityPart2

noncomputable section
namespace ArithmeticCore.NumberFields
open AuxiliaryTheory NumberField Module Polynomial

variable {𝔽 : Type} [Field 𝔽] [NumberField 𝔽]

omit [NumberField 𝔽] in
theorem prime_not_mem_reduction_ker_sq (P : Nat.Primes) (τ : 𝓞 𝔽 →+* ResidueClosureWittVectors P) :
    ((P : ℕ) : 𝓞 𝔽) ∉ RingHom.ker (Pair.upper_companion ⟨P, τ⟩) ^ 2 := by
  intro hP
  have hKerMapLeSpan : (RingHom.ker (Pair.upper_companion ⟨P, τ⟩)).map τ ≤ Ideal.span {((P : ℕ) : ResidueClosureWittVectors P)} := by
    rw [Ideal.map_le_iff_le_comap]
    intro x hx
    rw [Ideal.mem_comap, ResidueClosureWittVectors.mem_span_prime_iff_coeff_zero_eq_zero]
    exact RingHom.mem_ker.mp hx
  have hsq : τ ((P : ℕ) : 𝓞 𝔽) ∈ Ideal.span {((P : ℕ) : ResidueClosureWittVectors P)} ^ 2 := by
    have h := Ideal.mem_map_of_mem τ hP
    rw [Ideal.map_pow] at h
    exact Ideal.pow_right_mono hKerMapLeSpan 2 h
  rw [map_natCast, Ideal.span_singleton_pow, Ideal.mem_span_singleton] at hsq
  obtain ⟨w, hw⟩ := hsq
  have hz : ((P : ℕ) : ResidueClosureWittVectors P).coeff 0 = 0 :=
    (ResidueClosureWittVectors.mem_span_prime_iff_coeff_zero_eq_zero P _).mp (Ideal.mem_span_singleton_self _)
  have hCastPNeZero : ((P : ℕ) : ResidueClosureWittVectors P) ≠ 0 :=
    WittVector.p_nonzero (P : ℕ) _
  have hPMulWEqOne : ((P : ℕ) : ResidueClosureWittVectors P) * w = 1 := by
    refine (mul_left_cancel₀ hCastPNeZero ?_).symm
    rw [mul_one, ← mul_assoc, ← sq]
    exact hw
  exact (ResidueClosureWittVectors.isUnit_iff_coeff_zero_ne_zero P _).mp (IsUnit.of_mul_eq_one _ hPMulWEqOne) hz

end ArithmeticCore.NumberFields
