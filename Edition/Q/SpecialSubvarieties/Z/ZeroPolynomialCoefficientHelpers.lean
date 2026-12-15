/- Reading edition
Records two basic coefficient facts for multivariate polynomials, namely that the zero
polynomial has zero coefficients and that equal polynomials have equal coefficients at
every exponent.
-/

module
public import Mathlib

@[expose] public section

namespace WittAuxiliary
variable {σ R : Type*} [CommSemiring R]

theorem coeff_zero_poly (m : σ →₀ ℕ) : (0 : MvPolynomial σ R).coeff m = 0 := rfl
theorem coeff_congr (a : σ →₀ ℕ) {P Q : MvPolynomial σ R} (h : P = Q) :
    P.coeff a = Q.coeff a :=
  h ▸ rfl
end WittAuxiliary
