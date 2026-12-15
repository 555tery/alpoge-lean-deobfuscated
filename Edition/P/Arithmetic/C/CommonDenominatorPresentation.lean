/- Reading edition
Shows that every element and every finite family in the function field can be written as
integer polynomial values divided by a common nonvanishing polynomial denominator.
-/

module
public import P.AdditionalResults.G.GeneralizedAbcAndLogarithmicPairBounds

@[expose] public section

namespace ArithmeticCore.EffectiveHeights.HeightBoundSpecialization

open StatementData MvPolynomial

private theorem exists_int_mul_eq_map {σ : Type*} (r : MvPolynomial σ ℚ) :
    ∃ (c : ℤ) (r' : MvPolynomial σ ℤ), c ≠ 0 ∧ map (algebraMap ℤ ℚ) r' = C (c : ℚ) * r := by
  induction r using MvPolynomial.induction_on with
  | C a =>
    refine ⟨a.den, C a.num, by exact_mod_cast a.den_nz, ?_⟩
    rw [map_C, ← C_mul]
    congr 1
    simp only [algebraMap_int_eq, eq_intCast, Int.cast_natCast]
    rw [mul_comm, Rat.mul_den_eq_num]
  | add p q hp hq =>
    obtain ⟨c₁, r₁, h₁, e₁⟩ := hp
    obtain ⟨c₂, r₂, h₂, e₂⟩ := hq
    refine ⟨c₁ * c₂, C c₂ * r₁ + C c₁ * r₂, mul_ne_zero h₁ h₂, ?_⟩
    rw [map_add, map_mul, map_mul, e₁, e₂, map_C, map_C, eq_intCast, eq_intCast, Int.cast_mul,
      C_mul]
    ring
  | mul_X p n hp =>
    obtain ⟨c, r', h, e⟩ := hp
    exact ⟨c, r' * X n, h, by rw [map_mul, map_X, e, mul_assoc]⟩

private theorem aeval_cleared_polynomial (P : Pair) {c : ℤ} {t : MvPolynomial (Fin (P.M + 1)) ℚ}
    {t' : MvPolynomial (Fin (P.M + 1)) ℤ} (e : map (algebraMap ℤ ℚ) t' = C (c : ℚ) * t) :
    aeval P.x t' = (c : P.K) * aeval P.x t := by
  rw [← aeval_map_algebraMap (A := ℚ), e, map_mul, aeval_C, eq_ratCast, Rat.cast_intCast]

theorem exists_integral_numerator_denominator2 (P : Pair) (a : P.K) :
    ∃ p q : MvPolynomial (Fin (P.M + 1)) ℤ, aeval P.x q ≠ 0 ∧ aeval P.x q * a = aeval P.x p := by
  have ha : a ∈ IntermediateField.adjoin ℚ (Set.range P.x) := by
    rw [P.adjoin_eq_top]
    exact IntermediateField.mem_top
  obtain ⟨r, hr, s, hs, rfl⟩ := IntermediateField.mem_adjoin_iff_div.1 ha
  rw [Algebra.adjoin_range_eq_range_aeval] at hr hs
  obtain ⟨r, rfl⟩ := hr
  obtain ⟨s, rfl⟩ := hs
  by_cases h₀ : aeval P.x s = (0 : P.K)
  · exact ⟨0, 1, by simp, by simp [h₀]⟩
  obtain ⟨cr, r', hUpper2, invLogPow⟩ := exists_int_mul_eq_map r
  obtain ⟨cs, s', hcs, hNegS⟩ := exists_int_mul_eq_map s
  have hCrNe : (cr : P.K) ≠ 0 := Int.cast_ne_zero.2 hUpper2
  have hcs' : (cs : P.K) ≠ 0 := Int.cast_ne_zero.2 hcs
  refine ⟨C cs * r', C cr * s', ?_, ?_⟩
  · rw [map_mul, aeval_cleared_polynomial P hNegS, aeval_C, eq_intCast]
    exact mul_ne_zero hCrNe (mul_ne_zero hcs' h₀)
  · simp only [AlgHom.toRingHom_eq_coe, RingHom.coe_coe]
    rw [map_mul, map_mul, aeval_cleared_polynomial P hNegS, aeval_cleared_polynomial P invLogPow, aeval_C, aeval_C, eq_intCast,
      eq_intCast]
    field_simp

theorem exists_common_denominator10 (P : Pair) {N : ℕ} (f : Fin N → P.K) :
    ∃ (q : MvPolynomial (Fin (P.M + 1)) ℤ) (p : Fin N → MvPolynomial (Fin (P.M + 1)) ℤ),
      aeval P.x q ≠ 0 ∧ ∀ i, aeval P.x q * f i = aeval P.x (p i) := by
  choose p q hq hpq using fun i => exists_integral_numerator_denominator2 P (f i)
  refine ⟨∏ i, q i, fun i => p i * ∏ j ∈ Finset.univ.erase i, q j, ?_, fun i => ?_⟩
  · rw [map_prod]
    exact Finset.prod_ne_zero_iff.2 fun i _ => hq i
  · rw [← Finset.mul_prod_erase Finset.univ q (Finset.mem_univ i), map_mul, map_mul, ← hpq i]
    ring

end ArithmeticCore.EffectiveHeights.HeightBoundSpecialization
