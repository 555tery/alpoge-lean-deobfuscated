/- Reading edition
Handles the zero-variable base case of the multivariate square-divisibility count. A
nonzero constant polynomial with coefficients bounded by H cannot be divisible by p² when
p exceeds H.
-/

module
public import P.Consequences.E.EffectivePolynomialSieveStatements

@[expose] public section

namespace ArithmeticResults.PolynomialSieveBounds

private lemma not_sq_dvd_eval_const_of_lt (F : MvPolynomial (Fin 0) ℤ) (hF : F ≠ 0) (H : ℕ)
    (hH : ∀ s, |F.coeff s| ≤ (H : ℤ)) (x : Fin 0 → ℤ) (p : ℕ) (hp : p.Prime) (hSeriesAux : H < p) :
    ¬ (p : ℤ) ^ 2 ∣ MvPolynomial.eval x F := by
  intro hdvd
  have hFAuxiliary : F = MvPolynomial.C (F.coeff 0) := MvPolynomial.eq_C_of_isEmpty F
  have hc : F.coeff 0 ≠ 0 := by
    intro h0
    exact hF (by rw [hFAuxiliary, h0, map_zero])
  rw [hFAuxiliary, MvPolynomial.eval_C] at hdvd
  have hle : ((p : ℤ) ^ 2).natAbs ≤ (F.coeff 0).natAbs := Int.natAbs_le_of_dvd_ne_zero hdvd hc
  have hcHAux : (F.coeff 0).natAbs ≤ H := by
    have := hH 0
    rw [Int.abs_eq_natAbs] at this
    omega
  have hp1 : 1 ≤ p := hp.one_lt.le
  have hpp : p ≤ p ^ 2 := by nlinarith
  rw [Int.natAbs_pow, Int.natAbs_natCast] at hle
  omega

theorem zero_variable_base_case : LargeSquareTailBase := by
  classical
  intro C F hF e H hsize a b X _ lo hi _
  have hF0 : F ≠ 0 := by
    rintro rfl
    simp at hF
  have hCount : largePrimeSquareBoxCount F (largeSquarePrimeCutoff 0 e H a b) lo hi = 0 := by
    unfold largePrimeSquareBoxCount
    rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
    rintro x - ⟨p, hp, hpz, hdvd⟩
    exact not_sq_dvd_eval_const_of_lt F hF0 H hsize.2 x p hp (by simpa [largeSquarePrimeCutoff] using hpz) hdvd
  rw [hCount, Nat.cast_zero]
  positivity

end ArithmeticResults.PolynomialSieveBounds

end
