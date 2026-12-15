/- Reading edition
Shows powers of Verschiebung are iterated Verschiebungs and computes low coefficients of a
power of Witt variables times another as a Frobenius power of the first coordinate.
-/

module
public import P.Roth.F.FactorAuxiliaryAndCountingReductions
public import Q.AdditionalResults.T.TeichmullerScalingAndFilteredWitt

@[expose] public section

noncomputable section
namespace ArithmeticCore.Roth2
open AuxiliaryTheory AuxiliaryTheory.CoordinateModels.WittPolynomials MvPolynomial

theorem verschiebung_pow_eq_iterate2 {p : ℕ} [Fact p.Prime] {R : Type} [CommRing R] [CharP R p]
    (w : WittVector p R) (c : ℕ) :
    ∃ z : WittVector p R, (WittVector.verschiebung w) ^ c = (⇑WittVector.verschiebung)^[c] z := by
  induction c with
  | zero => exact ⟨1, by simp⟩
  | succ c ih =>
    obtain ⟨z, hz⟩ := ih
    refine ⟨(⇑WittVector.frobenius)^[1] z * (⇑WittVector.frobenius)^[c] w, ?_⟩
    rw [pow_succ, hz]
    have h1 : WittVector.verschiebung w = (⇑WittVector.verschiebung)^[1] w := rfl
    rw [h1, WittVector.iterate_verschiebung_mul]

theorem witt_variables_pow_mul_coeff : wittProductCoeffDivisibility := by
  intro p _ ι _ _ dep i i' e j hj hjProp
  set x₀ : CoordPolynomial (PrimeCoordinates.PrimeFieldClosure p) dep := X (⟨(i, 0), lt_of_le_of_lt (Nat.zero_le j) hj⟩ :
      CoordIndex dep) with hx₀
  set U := wittVariables p dep (PrimeCoordinates.PrimeFieldClosure p) i with hU
  set U' := wittVariables p dep (PrimeCoordinates.PrimeFieldClosure p) i' with hU'
  set a := WittVector.teichmuller p x₀ with ha
  set b := U - a with hb
  have hU3 : U.coeff 0 = x₀ := by
    simp [hU, wittVariables, WittVector.coeff_mk, lt_of_le_of_lt (Nat.zero_le j) hj, hx₀]
  have hNonneg6 : ∀ k < 1, b.coeff k = 0 := by
    intro k hk
    obtain rfl : k = 0 := by omega
    have h := WittVector.add_coeff_zero b a
    rw [hb, sub_add_cancel, hU3, ha, WittVector.teichmuller_coeff_zero] at h
    rw [hb]
    linear_combination -h
  have hMemV : b = WittVector.verschiebung (b.shift 1) := WittVector.eq_iterate_verschiebung hNonneg6
  obtain ⟨z, hz⟩ := verschiebung_pow_eq_iterate2 (b.shift 1) (j + 1)
  have hBoundAux4 : WittVector.truncate (j + 1) b ^ (j + 1) = 0 := by
    rw [← map_pow, hMemV, hz]
    exact (WittVector.mem_ker_truncate (j + 1) _).2 fun k hk =>
      WittVector.iterate_verschiebung_coeff_eq_zero _ hk
  have hmem : WittVector.truncate (j + 1) U ^ e ∈
      Ideal.span {WittVector.truncate (j + 1) a ^ (e - j)} := by
    have hsplit : WittVector.truncate (j + 1) U =
        WittVector.truncate (j + 1) a + WittVector.truncate (j + 1) b := by
      rw [← map_add, hb, add_sub_cancel]
    have hk : e - j + (j + 1) ≤ e + 1 := by omega
    have hb' : WittVector.truncate (j + 1) b ^ (j + 1) ∈
        Ideal.span {WittVector.truncate (j + 1) a ^ (e - j)} := by
      rw [hBoundAux4]; exact Ideal.zero_mem _
    rw [hsplit]
    exact Ideal.add_pow_mem_of_pow_mem_of_le _ (Ideal.subset_span rfl) hb' hk
  obtain ⟨Y, hY⟩ := Ideal.mem_span_singleton'.1 hmem
  obtain ⟨Z, hDataZ⟩ := WittVector.truncate_surjective (p := p) (n := j + 1) (R :=
      CoordPolynomial (PrimeCoordinates.PrimeFieldClosure p) dep) (Y * WittVector.truncate (j + 1) U')
  have key : WittVector.truncate (j + 1) (U ^ e * U') = WittVector.truncate (j + 1) (a ^ (e - j) * Z) := by
    rw [map_mul, map_mul, map_pow, map_pow, ← hY, hDataZ]; ring
  have hc : (U ^ e * U').coeff j = (a ^ (e - j) * Z).coeff j := by
    have h := congrArg (TruncatedWittVector.coeff (⟨j, Nat.lt_succ_self j⟩ : Fin (j + 1))) key
    simpa only [WittVector.coeff_truncate] using h
  rw [hc, ha, ← map_pow, WittAuxiliary.teichmuller_mul_coeff2]
  refine Ideal.mul_mem_right _ _ (Ideal.mem_span_singleton.2 ⟨1, ?_⟩)
  rw [mul_one, ← pow_mul]

end ArithmeticCore.Roth2
