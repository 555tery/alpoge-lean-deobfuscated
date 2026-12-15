/- Reading edition
Records monotonicity, zero, product, partial derivative and renaming closure properties
for bounded integer polynomials, each extracted from a bundled list of bound properties.
-/

module
public import P.Vojta.B.BoundedIntegerPolynomialClosure

@[expose] public section

namespace ArithmeticCore.Specialization12.CoefficientMatrix
open MvPolynomial ArithmeticCore.V.Vojta

variable {σ τ : Type}

theorem bounded_mono179 {g g' : ℕ} {P : MvPolynomial σ ℤ} (hg : g ≤ g') (hP : Bounded2 g P) :
    Bounded2 g' P :=
  (polynomial_bound_properties2 σ σ g g' P P).1 hg hP

theorem bounded_zero (g : ℕ) : Bounded2 g (0 : MvPolynomial σ ℤ) :=
  (polynomial_bound_properties2 σ σ g g 0 0).2.1

theorem bounded_mul47 {g g' : ℕ} {P Q : MvPolynomial σ ℤ} (hP : Bounded2 g P) (hQ : Bounded2 g' Q) :
    Bounded2 (g + g') (P * Q) :=
  (polynomial_bound_properties2 σ σ g g' P Q).2.2.2.2.2.2.1 hP hQ

theorem bounded_pderiv {g : ℕ} {P : MvPolynomial σ ℤ} (hP : Bounded2 g P) (i : σ) :
    Bounded2 (2 * g) (pderiv i P) :=
  (polynomial_bound_properties2 σ σ g g P P).2.2.2.2.2.2.2.2.1 hP i

theorem bounded_rename41 {g : ℕ} {P : MvPolynomial σ ℤ} (f : σ → τ) (hP : Bounded2 g P) :
    Bounded2 g (rename f P) :=
  (polynomial_bound_properties2 σ τ g g P P).2.2.2.2.2.2.2.2.2.1 hP f

end ArithmeticCore.Specialization12.CoefficientMatrix
