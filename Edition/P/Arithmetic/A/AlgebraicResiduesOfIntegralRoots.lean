/- Reading edition
Shows that an integral coordinate satisfying a polynomial relation with nonzero
specialization at zero is congruent to an algebraic element modulo the maximal ideal.
-/

module
public import Mathlib

@[expose] public section

noncomputable section

namespace ArithmeticCore.Deduction2.RationalValues2

open Polynomial IntermediateField

namespace AlgebraicResidueAtInfinity

namespace IntegralCoordinatesClose

variable {K Ω : Type*} [Field K] [Field Ω] [Algebra K Ω] (O : ValuationSubring Ω)

theorem aeval_mem_valuation_subring11 (hK : ∀ c : K, algebraMap K Ω c ∈ O) {t : Ω} (ht : t ∈ O) (p : K[X]) :
    aeval t p ∈ O := by
  rw [aeval_eq_sum_range]
  refine O.sum_mem fun i _ => ?_
  rw [Algebra.smul_def]
  exact mul_mem (hK _) (pow_mem ht _)

theorem aeval_aeval_eq_sum_support (t w : Ω) (R : K[X][X]) :
    aevalAeval t w R = ∑ i ∈ R.support, aeval t (R.coeff i) * w ^ i := by
  conv_lhs => rw [R.as_sum_support_C_mul_X_pow]
  simp [map_sum]

theorem aeval_map_zero_eq_sum_support (w : Ω) (R : K[X][X]) :
    aeval w (R.map (evalRingHom 0)) =
      ∑ i ∈ R.support, algebraMap K Ω ((R.coeff i).eval 0) * w ^ i := by
  conv_lhs => rw [R.as_sum_support_C_mul_X_pow]
  simp [Polynomial.map_sum, map_sum]

theorem map_zero_ne_zero_of_not_dvd_C_X {R : K[X][X]} (hR : ¬ C X ∣ R) : R.map (evalRingHom 0) ≠ 0 := by
  intro h
  apply hR
  rw [C_dvd_iff_dvd_coeff]
  intro i
  rw [X_dvd_iff, coeff_zero_eq_eval_zero]
  have := congrArg (fun p => p.coeff i) h
  simpa using this

theorem valuation_sub_specialization_lt_one (hK : ∀ c : K, algebraMap K Ω c ∈ O) {t w : Ω}
    (ht : O.valuation t < 1) (hw : w ∈ O) (R : K[X][X]) :
    O.valuation (aevalAeval t w R - aeval w (R.map (evalRingHom 0))) < 1 := by
  have htMemO : t ∈ O := (O.valuation_le_one_iff t).mp ht.le
  rw [aeval_aeval_eq_sum_support, aeval_map_zero_eq_sum_support, ← Finset.sum_sub_distrib]
  refine Valuation.map_sum_lt _ one_ne_zero fun i _ => ?_
  obtain ⟨r, hr⟩ := X_dvd_sub_C (p := R.coeff i)
  have key : aeval t (R.coeff i) - algebraMap K Ω ((R.coeff i).eval 0) = t * aeval t r := by
    rw [← coeff_zero_eq_eval_zero, ← aeval_C, ← map_sub, hr, map_mul, aeval_X]
  rw [← sub_mul, key, mul_assoc, map_mul]
  have hy : aeval t r * w ^ i ∈ O := mul_mem (aeval_mem_valuation_subring11 O hK htMemO r) (pow_mem hw i)
  exact (mul_le_of_le_one_right' ((O.valuation_le_one_iff _).mpr hy)).trans_lt ht

end IntegralCoordinatesClose

theorem exists_algebraic_residue_of_root {K Ω : Type*} [Field K] [Field Ω] [IsAlgClosed Ω] [Algebra K Ω]
    (O : ValuationSubring Ω) (hK : ∀ c : K, algebraMap K Ω c ∈ O) (t w : Ω) (ht : O.valuation t < 1)
    (hw : w ∈ O) (R : K[X][X]) (hR : ¬ C X ∣ R) (h : aevalAeval t w R = 0) :
    ∃ γ : Ω, IsAlgebraic K γ ∧ O.valuation (w - γ) < 1 := by
  set P := R.map (evalRingHom 0)
  have hP : P ≠ 0 := IntegralCoordinatesClose.map_zero_ne_zero_of_not_dvd_C_X hR
  have hVal2 : O.valuation (aeval w P) < 1 := by
    have := IntegralCoordinatesClose.valuation_sub_specialization_lt_one O hK ht hw R
    rwa [h, zero_sub, Valuation.map_neg] at this
  set Q := P.map (algebraMap K Ω) with hQDef
  have hQ : Q ≠ 0 := Polynomial.map_ne_zero hP
  have hsplit : C Q.leadingCoeff * (Q.roots.map fun γ => X - C γ).prod = Q :=
    C_leadingCoeff_mul_prod_multiset_X_sub_C IsAlgClosed.card_roots_eq_natDegree
  have hlc : Q.leadingCoeff = algebraMap K Ω P.leadingCoeff := leadingCoeff_map _
  have hCoeffAux2 : P.leadingCoeff ≠ 0 := leadingCoeff_ne_zero.mpr hP
  have heval : aeval w P = algebraMap K Ω P.leadingCoeff * (Q.roots.map fun γ => w - γ).prod := by
    rw [← eval_map_algebraMap, ← hQDef, ← hlc]
    conv_lhs => rw [← hsplit]
    simp [eval_multiset_prod]
  have hProdBound : O.valuation (Q.roots.map fun γ => w - γ).prod < 1 := by
    have hinv : algebraMap K Ω P.leadingCoeff⁻¹ ∈ O := hK _
    have e : (Q.roots.map fun γ => w - γ).prod =
        algebraMap K Ω P.leadingCoeff⁻¹ * aeval w P := by
      rw [heval, ← mul_assoc, ← map_mul, inv_mul_cancel₀ hCoeffAux2, map_one, one_mul]
    rw [e, map_mul]
    exact (mul_le_of_le_one_left' ((O.valuation_le_one_iff _).mpr hinv)).trans_lt hVal2
  by_contra hcon
  push Not at hcon
  refine hProdBound.not_ge ?_
  rw [map_multiset_prod, Multiset.map_map]
  refine Multiset.one_le_prod_of_one_le fun x hx => ?_
  obtain ⟨γ, hγ, rfl⟩ := Multiset.mem_map.mp hx
  refine hcon γ ?_
  refine ⟨P, hP, ?_⟩
  have := (mem_roots hQ).mp hγ
  rwa [IsRoot, hQDef, eval_map_algebraMap] at this

end AlgebraicResidueAtInfinity

end ArithmeticCore.Deduction2.RationalValues2
