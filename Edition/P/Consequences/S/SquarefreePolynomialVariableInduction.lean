/- Reading edition
Reduces the assertion for squarefree multivariate polynomials to an induction step by
treating polynomials in zero variables as constants.
-/

module
public import P.Consequences.S.SieveAndSquarefreeStatementChain

@[expose] public section

namespace ArithmeticResults

open Finset

private theorem squarefree_case_zero_variables : SquarefreeValueStatement 0 := by
  intro F hF η _ δ hδ
  have hFc : F = MvPolynomial.C (F.coeff 0) := MvPolynomial.eq_C_of_isEmpty F
  have hc0 : F.coeff 0 ≠ 0 := by
    intro h
    rw [hFc, h, map_zero, map_zero] at hF
    exact not_squarefree_zero hF
  refine ⟨(F.coeff 0).natAbs, 0, fun X _ a b _ => ?_⟩
  have hCount : largePrimeSquareCount F (F.coeff 0).natAbs a b = 0 := by
    classical
    unfold largePrimeSquareCount
    rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
    rintro x - ⟨p, -, hFAux6, hdvd⟩
    rw [hFc, MvPolynomial.eval_C] at hdvd
    have h1 : (p : ℤ) ∣ F.coeff 0 := (dvd_pow_self _ two_ne_zero).trans hdvd
    have h2 := Int.natAbs_le_of_dvd_ne_zero h1 hc0
    rw [Int.natAbs_natCast] at h2
    omega
  rw [hCount, Nat.cast_zero]
  exact mul_nonneg hδ.le (Nat.cast_nonneg _)

theorem squarefree_cases_of_variable_step : SquarefreeStepImpliesAll := by
  intro hStep17 n
  induction n with
  | zero => exact squarefree_case_zero_variables
  | succ n ih => exact hStep17 n ih

end ArithmeticResults
