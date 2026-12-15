/- Reading edition
Combines vanishing for divisors of coprime integers and scaling under powers with the
logarithmic norm characterization to derive the generated scalar defect formula.
-/

import P.NumberFields.P.PrimeSupportedAlgebraicIntegerSplittingPart2
import P.NumberFields.I.IntegralScalarDefectsAndLogNormPart2

namespace ArithmeticCore.NumberFields
open AuxiliaryTheory NumberField Module HeightElimination

section
variable {A : ArithmeticModel} {𝔽 : Type} [Field 𝔽] [NumberField 𝔽] {ω : Basis (Fin (finrank ℚ 𝔽)) ℤ (𝓞 𝔽)}
  (E : EquivariantScalarExtension A.toEquivariantModel 𝔽 ω) {ι : Type} [Fintype ι] [DecidableEq ι] (S : E.B.M.Sub ι)

private theorem local_term_zero_of_dvd_coprime (p : Nat.Primes) {x : 𝓞 𝔽} {m : ℤ} (hx : x ≠ 0) (hm : m ≠ 0)
    (hNotDvd15 : ¬ ((p : ℕ) : ℤ) ∣ m) (hxm : x ∣ (m : 𝓞 𝔽)) : A.localMapDefect p (integralScalarMatrix ω ι x) (E.st.e ι S) = 0 := by
  obtain ⟨y, hy⟩ := hxm
  have hy0 : y ≠ 0 := by
    rintro rfl
    rw [mul_zero, Int.cast_eq_zero] at hy
    exact hm hy
  have h := local_defect_integral_scalar_mul E S p hx hy0
  rw [← hy, local_defect_scalar_int_cast E S p hm, padicValInt.eq_zero_of_not_dvd hNotDvd15] at h
  simp only [Nat.cast_zero, zero_mul, ENNReal.ofReal_zero] at h
  exact (add_eq_zero.1 h.symm).1

private theorem local_term_pow (p : Nat.Primes) {x : 𝓞 𝔽} (hx : x ≠ 0) (k : ℕ) :
    A.localMapDefect p (integralScalarMatrix ω ι (x ^ k)) (E.st.e ι S) = k * A.localMapDefect p (integralScalarMatrix ω ι x) (E.st.e ι S) := by
  induction k with
  | zero =>
    have h := local_defect_scalar_int_cast E S p (q := 1) one_ne_zero
    simpa using h
  | succ k ih =>
    rw [pow_succ, local_defect_integral_scalar_mul E S p (pow_ne_zero k hx) hx, ih]
    push_cast
    ring
end

theorem local_multiplication_formula : GeneratedScalarDefectFromLogNorm := by
  intro char hChar A 𝔽 _ _ ω E ℓ ι _ _ S a hS ha
  show A.localMapDefect ℓ (integralScalarMatrix ω ι a) (E.st.e ι S) = _
  have hw : A.Generated (E.st.e ι S) := (hChar A 𝔽 ω E).1 ι S hS
  have hℓ : (ℓ : ℕ).Prime := ℓ.2
  have : Fact (ℓ : ℕ).Prime := ⟨hℓ⟩
  have hFinrankPos : (0 : ℝ) < finrank ℚ 𝔽 := by exact_mod_cast Module.finrank_pos
  have hLogEllPos : 0 < Real.log (ℓ : ℕ) := Real.log_pos (by exact_mod_cast hℓ.one_lt)
  obtain ⟨h, M, α, β, m, hh, hab, hα, hm, hFactorSpec, hβ⟩ := exists_pow_factorization_at_prime (ℓ : ℕ) hℓ ha
  have hα0 : α ≠ 0 := by
    rintro rfl
    exact pow_ne_zero h ha (by rw [hab, zero_mul])
  have hBetaNeZero : β ≠ 0 := by
    rintro rfl
    exact pow_ne_zero h ha (by rw [hab, mul_zero])
  have tβ := local_term_zero_of_dvd_coprime E S ℓ hBetaNeZero hm hFactorSpec hβ
  have hEllPowNeZero : ((ℓ : ℕ) : ℤ) ^ M ≠ 0 := pow_ne_zero _ (by exact_mod_cast hℓ.ne_zero)
  have hAlphaDvdEllPow : α ∣ ((((ℓ : ℕ) : ℤ) ^ M : ℤ) : 𝓞 𝔽) := by
    push_cast
    exact hα
  have tα : ∀ p : Nat.Primes, p ≠ ℓ → A.localMapDefect p (integralScalarMatrix ω ι α) (E.st.e ι S) = 0 := by
    intro p hp
    refine local_term_zero_of_dvd_coprime E S p hα0 hEllPowNeZero ?_ hAlphaDvdEllPow
    intro hdvd
    have h' : (p : ℕ) ∣ (ℓ : ℕ) ^ M := by exact_mod_cast hdvd
    exact hp (Subtype.ext ((Nat.prime_dvd_prime_iff_eq p.2 hℓ).1 (p.2.dvd_of_dvd_pow h')))
  have hNormAlphaDvdEllPow : Algebra.norm ℤ α ∣ ((ℓ : ℕ) : ℤ) ^ (M * finrank ℚ 𝔽) := by
    obtain ⟨γ, hγ⟩ := hAlphaDvdEllPow
    refine ⟨Algebra.norm ℤ γ, ?_⟩
    rw [← map_mul, ← hγ, ← eq_intCast (algebraMap ℤ (𝓞 𝔽)), Algebra.norm_algebraMap, RingOfIntegers.rank,
      pow_mul]
  have hAbsNormAlphaDvdEllPow : (Algebra.norm ℤ α).natAbs ∣ (ℓ : ℕ) ^ (M * finrank ℚ 𝔽) := by
    have := Int.natAbs_dvd_natAbs.2 hNormAlphaDvdEllPow
    rwa [Int.natAbs_pow, Int.natAbs_natCast] at this
  obtain ⟨j, -, hj⟩ := (Nat.dvd_prime_pow hℓ).1 hAbsNormAlphaDvdEllPow
  have hNormAlphaValEq : padicValInt (ℓ : ℕ) (Algebra.norm ℤ α) = j := by
    rw [padicValInt, hj, padicValNat.prime_pow]
  have hAbsNormAlphaEqPow : |((Algebra.norm ℤ α : ℤ) : ℝ)| = ((ℓ : ℕ) : ℝ) ^ j := by
    rw [← Int.cast_abs, ← Int.natCast_natAbs, hj]
    push_cast
    rfl
  have hAlphaLogEq : logNorm2 α = j * Real.log (ℓ : ℕ) / finrank ℚ 𝔽 := by
    rw [logNorm2, integerLogHeight, hAbsNormAlphaEqPow, max_eq_right (one_le_pow₀ (by exact_mod_cast hℓ.one_lt.le)), Real.log_pow]
  have hτ := tau_integral_scalar_eq_log_norm_mul E S char hw hα0
  rw [ArithmeticModel.tau2, tsum_eq_single ℓ (fun p hp => by rw [ArithmeticModel.localDefect_eq_toReal, tα p hp, ENNReal.toReal_zero, mul_zero]),
    ArithmeticModel.localDefect_eq_toReal, hAlphaLogEq] at hτ
  have hα' : (A.localMapDefect ℓ (integralScalarMatrix ω ι α) (E.st.e ι S)).toReal = j * FiniteRankModel.size2 S := by
    field_simp at hτ
    nlinarith [hτ]
  have hFactorEq := local_term_pow E S ℓ ha h
  rw [hab, local_defect_integral_scalar_mul E S ℓ hα0 hBetaNeZero, tβ, add_zero] at hFactorEq
  have hScaledRealEq : (h : ℝ) * (A.localMapDefect ℓ (integralScalarMatrix ω ι a) (E.st.e ι S)).toReal = j * FiniteRankModel.size2 S := by
    rw [← hα', hFactorEq, ENNReal.toReal_mul, ENNReal.toReal_natCast]
  have hEllNotDvdNormBeta : ¬ ((ℓ : ℕ) : ℤ) ∣ Algebra.norm ℤ β := by
    intro hdvd
    obtain ⟨γ, hγ⟩ := hβ
    have h1 : Algebra.norm ℤ β ∣ m ^ finrank ℚ 𝔽 := by
      refine ⟨Algebra.norm ℤ γ, ?_⟩
      rw [← map_mul, ← hγ, ← eq_intCast (algebraMap ℤ (𝓞 𝔽)), Algebra.norm_algebraMap, RingOfIntegers.rank]
    exact hFactorSpec ((Nat.prime_iff_prime_int.mp hℓ).dvd_of_dvd_pow (hdvd.trans h1))
  have hNormANeZero : Algebra.norm ℤ a ≠ 0 := Algebra.norm_ne_zero_iff.2 ha
  have hMulNormValEq : h * padicValInt (ℓ : ℕ) (Algebra.norm ℤ a) = j := by
    have e := congrArg (fun z => padicValInt (ℓ : ℕ) (Algebra.norm ℤ z)) hab
    simp only [map_mul, map_pow] at e
    rw [padicValInt.mul (Algebra.norm_ne_zero_iff.2 hα0) (Algebra.norm_ne_zero_iff.2 hBetaNeZero), hNormAlphaValEq,
      padicValInt.eq_zero_of_not_dvd hEllNotDvdNormBeta, add_zero, padicValInt, Int.natAbs_pow,
      padicValNat.pow] at e
    rw [← e]
    rfl
  have hh' : (0 : ℝ) < h := by exact_mod_cast hh
  have key : (A.localMapDefect ℓ (integralScalarMatrix ω ι a) (E.st.e ι S)).toReal =
      padicValInt (ℓ : ℕ) (Algebra.norm ℤ a) * FiniteRankModel.size2 S := by
    have hv' : (h : ℝ) * padicValInt (ℓ : ℕ) (Algebra.norm ℤ a) = j := by exact_mod_cast hMulNormValEq
    apply mul_left_cancel₀ hh'.ne'
    rw [hScaledRealEq, ← hv']
    ring
  rw [← key, ENNReal.ofReal_toReal (local_defect_integral_scalar_ne_top E S hw ℓ a)]

end ArithmeticCore.NumberFields
