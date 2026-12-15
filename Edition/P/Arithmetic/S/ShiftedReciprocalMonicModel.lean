/- Reading edition
Defines conversion of a bivariate polynomial to an iterated polynomial ring, a shifted
reciprocal transformation, and a monic equation built from the transformed coefficients.
-/

import P.Arithmetic.P.PlaneModelHeightReductionFramework

noncomputable section
namespace ArithmeticCore.PlaneModel2
open NumberField Polynomial IntermediateField Module D

variable {R : Type*} [CommRing R]

def toBivariate4 (G : MvPolynomial (Fin 2) R) : R[X][X] :=
  MvPolynomial.eval₂ ((C : R[X] →+* R[X][X]).comp (C : R →+* R[X])) ![C X, X] G

def shiftedReciprocal (δ : ℕ) (e : R) (p : R[X]) : R[X] :=
  ∑ k ∈ Finset.range (δ + 1), C (p.coeff k) * (C e * X + 1) ^ k * X ^ (δ - k)

def scaledMonicPolynomial (δ : ℕ) (e : R) (G : MvPolynomial (Fin 2) R) : R[X][X] :=
  X ^ (toBivariate4 G).natDegree + ∑ j ∈ Finset.range (toBivariate4 G).natDegree,
    C (shiftedReciprocal δ e ((toBivariate4 G).coeff j) * shiftedReciprocal δ e (toBivariate4 G).leadingCoeff ^
        ((toBivariate4 G).natDegree - 1 - j)) *
      X ^ j

end ArithmeticCore.PlaneModel2
