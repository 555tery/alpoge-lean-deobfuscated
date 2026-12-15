/- Reading edition
Combines the polynomial counting bound and sieve error estimate under a squarefree form
height hypothesis to obtain a power-free counting error with half the window exponent.
-/

module
public import P.Arithmetic.C.ConditionalPowerFreeErrorDefinitions
public import P.Arithmetic.P.PolynomialValueHeightAndSieveCorollaries

@[expose] public section

namespace ArithmeticCore.PolynomialValues2.ExplicitInequalities2

namespace PowerFreeErrorFromCountAndSieve

theorem one_sub_inv_eq_one_sub_windowExponent_half (r A : ℕ) :
    (1 : ℝ) - 1 / ((2 * (8 * r * (A + 1)) : ℕ) : ℝ) = 1 - windowExponent r A / 2 := by
  unfold windowExponent
  rw [abs_of_nonneg (Nat.cast_nonneg A)]
  push_cast
  rw [div_div, mul_comm (2 : ℝ)]

end PowerFreeErrorFromCountAndSieve

open PowerFreeErrorFromCountAndSieve in
theorem power_free_error_of_count_and_sieve : PowerFreeErrorFromCountAndSieve := by
  intro Cb S hB hS f H k A hsep hr hH hk hF X
  have hL : LogRadicalHeightBound2 (3 * f.natDegree) (1 / 4) A :=
      ArithmeticCore.PolynomialValues2.log_radical_bound_of_form_bound (by omega) hF
  have hAuxBound : 8 ≤ 8 * f.natDegree * (A + 1) := by
    have := Nat.mul_le_mul hr (Nat.succ_le_succ (Nat.zero_le A))
    nlinarith
  have hMainBound := hS f H k (8 * f.natDegree * (A + 1)) (Cb f.natDegree H A) hsep hr hH hk hAuxBound
    (hB f H A hsep hr hH hL) X
  rw [one_sub_inv_eq_one_sub_windowExponent_half] at hMainBound
  exact hMainBound

end ArithmeticCore.PolynomialValues2.ExplicitInequalities2
