/- Reading edition
Uses the second Witt multiplication coefficient in characteristic p to derive logarithmic
derivative rules and an identity for related factorizations of Witt vectors.
-/

module

public import P.Arithmetic.F.FilteredChartTreeStatements

public section

namespace ArithmeticCore.FrobeniusProjectiveFiltration.Difference

variable {p : ℕ} [Fact p.Prime] {k : Type} [Field k]

private lemma pow_coeff_zero (x : WittVector p k) (m : ℕ) : (x ^ m).coeff 0 = x.coeff 0 ^ m := by
  simpa using map_pow WittVector.constantCoeff x m

variable [CharP k p]

private lemma second_coeff_mul_char_p (hW : wittSecondCoeffFormulas) (x y : WittVector p k) :
    (x * y).coeff 1 = x.coeff 0 ^ p * y.coeff 1 + y.coeff 0 ^ p * x.coeff 1 := by
  rw [(hW p k x y).2, CharP.cast_eq_zero, zero_mul, zero_mul, add_zero]

private lemma log_deriv_at_zero_mul (hW : wittSecondCoeffFormulas) {x y : WittVector p k} (hx : x.coeff 0 ≠ 0)
    (hy : y.coeff 0 ≠ 0) : normalizedSecondCoeff p (x * y) = normalizedSecondCoeff p x + normalizedSecondCoeff p y := by
  simp only [normalizedSecondCoeff, second_coeff_mul_char_p hW, WittVector.mul_coeff_zero]
  field_simp
  ring

private lemma log_deriv_at_zero_pow (hW : wittSecondCoeffFormulas) {x : WittVector p k} (hx : x.coeff 0 ≠ 0) (m : ℕ) :
    normalizedSecondCoeff p (x ^ m) = m * normalizedSecondCoeff p x := by
  induction m with
  | zero => simp [normalizedSecondCoeff]
  | succ m ih =>
    rw [pow_succ, log_deriv_at_zero_mul hW (by rw [pow_coeff_zero]; exact pow_ne_zero _ hx) hx, ih]
    push_cast
    ring

theorem log_deriv_identity_of_coeff_formulas : coeffFormulasImplyLogDerivIdentity := by
  intro hW p _ k _ _ u y y' ρ m n hu hρ hy
  have hy₀ : y.coeff 0 * y'.coeff 0 = u.coeff 0 := by rw [← WittVector.mul_coeff_zero, hy]
  have hy0 : y.coeff 0 ≠ 0 := left_ne_zero_of_mul (hy₀ ▸ hu)
  have hPrimePos : y'.coeff 0 ≠ 0 := right_ne_zero_of_mul (hy₀ ▸ hu)
  have hBoundAux : ρ.coeff 0 * u.coeff 0 ^ m = u.coeff 0 ^ n * y.coeff 0 := by
    rw [← pow_coeff_zero, ← pow_coeff_zero, ← WittVector.mul_coeff_zero,
      ← WittVector.mul_coeff_zero, hρ]
  have hRhoPos : ρ.coeff 0 ≠ 0 := by
    rintro h
    rw [h, zero_mul] at hBoundAux
    exact mul_ne_zero (pow_ne_zero _ hu) hy0 hBoundAux.symm
  have hL := congrArg (normalizedSecondCoeff p) hρ
  rw [log_deriv_at_zero_mul hW hRhoPos (by rw [pow_coeff_zero]; exact pow_ne_zero _ hu),
    log_deriv_at_zero_mul hW (by rw [pow_coeff_zero]; exact pow_ne_zero _ hu) hy0,
    log_deriv_at_zero_pow hW hu, log_deriv_at_zero_pow hW hu] at hL
  have hKeyTerm : normalizedSecondCoeff p ρ = (n - m) * normalizedSecondCoeff p u + normalizedSecondCoeff p y := by linear_combination hL
  rw [hKeyTerm]
  simp only [normalizedSecondCoeff]
  rw [← hy₀]
  field_simp
  ring

end ArithmeticCore.FrobeniusProjectiveFiltration.Difference
