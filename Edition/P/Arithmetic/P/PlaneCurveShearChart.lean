/- Reading edition
Defines the linear substitution of a ternary polynomial into a two-variable coefficient
polynomial in X, its normalized version scaled by an inverse leading value, evaluation at
points, and base change.
-/

import P.Arithmetic.P.PlaneCurveHeightBoundPipeline

noncomputable section
namespace ArithmeticCore.ControlledApproximation.heights
open D Polynomial

variable {F : Type} [Field F]

def chart2 (u v : F) : MvPolynomial (Fin 3) F →ₐ[F] (BinaryPolynomial F)[X] :=
  MvPolynomial.aeval ![Polynomial.C (MvPolynomial.X 0) + Polynomial.C (MvPolynomial.C u) * Polynomial.X,
    Polynomial.X, Polynomial.C (MvPolynomial.X 1) + Polynomial.C (MvPolynomial.C v) * Polynomial.X]

def normalizedSpecialization (G : MvPolynomial (Fin 3) F) (u v : F) : (BinaryPolynomial F)[X] :=
  Polynomial.C (MvPolynomial.C (MvPolynomial.eval ![u, 1, v] G)⁻¹) * chart2 u v G

def value2 {L : Type} [Field L] (H : (BinaryPolynomial L)[X]) (x y z : L) : L := H.eval₂ (MvPolynomial.eval ![x, z]) y

def lift (L : Type) [Field L] [Algebra F L] (H : (BinaryPolynomial F)[X]) : (BinaryPolynomial L)[X] :=
  H.map (MvPolynomial.map (algebraMap F L))

end ArithmeticCore.ControlledApproximation.heights
