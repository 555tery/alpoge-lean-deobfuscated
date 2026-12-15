/- Reading edition
Defines universal monic polynomials, their derivative resultants, the ideal of
simultaneous curve equations, specialization maps and a relative height inequality over
number fields.
-/

module
public import P.Arithmetic.L.LargeHeightSuperellipticPointReduction

@[expose] public section

noncomputable section
namespace ArithmeticCore.ReciprocalDifferenceHeights.Frame.RelativeHeightBounds
open Polynomial NumberField Height Module

abbrev CoefficientRing2 (M : ℕ) := MvPolynomial (Fin M) ℚ

abbrev ParameterPolynomialRing (M n : ℕ) := MvPolynomial (Fin n) (CoefficientRing2 M)

abbrev OuterPolynomialRing (M n : ℕ) := MvPolynomial (Fin n) (ParameterPolynomialRing M n)

def genericMonicPolynomial2 (M : ℕ) : (CoefficientRing2 M)[X] := X ^ M + ∑ i : Fin M, C (MvPolynomial.X i) * X ^ (i : ℕ)

def monicPolynomial2 {F : Type} [Field F] {M : ℕ} (b : Fin M → F) : F[X] := X ^ M + ∑ i : Fin M, C (b i) * X ^ (i : ℕ)

def universalResultant (M : ℕ) : CoefficientRing2 M := resultant (genericMonicPolynomial2 M) (derivative (genericMonicPolynomial2 M))

def basePointVariable {M n : ℕ} (i : Fin n) : OuterPolynomialRing M n := MvPolynomial.C (MvPolynomial.X i)

def outerVariable {M n : ℕ} (i : Fin n) : OuterPolynomialRing M n := MvPolynomial.X i

def curveEquationIdeal (M n N : ℕ) : Ideal (OuterPolynomialRing M n) :=
  Ideal.span (Set.range fun i : Fin n =>
    outerVariable i ^ N - ((genericMonicPolynomial2 M).map (algebraMap (CoefficientRing2 M)
        (OuterPolynomialRing M n))).eval (basePointVariable i))

section Eval
variable {F : Type} [Field F] [CharZero F] {M n : ℕ}

def coefficientSpecialization (b : Fin M → F) : CoefficientRing2 M →+* F := MvPolynomial.eval₂Hom (algebraMap ℚ F) b

def parameterSpecialization (b : Fin M → F) (t : Fin n → F) : ParameterPolynomialRing M n →+* F :=
    MvPolynomial.eval₂Hom (coefficientSpecialization b) t

def pointSpecialization (b : Fin M → F) (t y : Fin n → F) : OuterPolynomialRing M n →+* F :=
    MvPolynomial.eval₂Hom (parameterSpecialization b t) y

end Eval

def relativeHeightInequality {F : Type} [Field F] [NumberField F] {M n : ℕ} (N : ℕ) (C₁ ε C : ℝ) (b : Fin M → F)
    (t y : Fin n → F) : Prop :=
  normalizedFactor2 N M * ∑ i, mordell_two_step_corollary (monicPolynomial2 b) (t i) ≤
    C₁ * (∑ j, logHeight₁ (b j) + n * finrank ℚ F) +
      ε * (∑ j, logHeight₁ (b j) + ∑ i, logHeight₁ (t i) + ∑ i, logHeight₁ (y i)) +
        C * (1 + Real.log |(discr F : ℝ)|)

end ArithmeticCore.ReciprocalDifferenceHeights.Frame.RelativeHeightBounds
