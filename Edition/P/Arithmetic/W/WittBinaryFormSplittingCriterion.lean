/- Reading edition
Defines dehomogenization at the first coordinate and states a criterion for splitting a
binary form into linear factors with pairwise distinct residual roots.
-/

import P.Arithmetic.S.SquarefreeFormWittConstraintDefinitions

section

open scoped BigOperators
noncomputable section
namespace ArithmeticCore.SquarefreeHomogeneousForm
open AuxiliaryTheory AuxiliaryTheory.CoordinateModels.WittPolynomials MvPolynomial NumberField ArithmeticCore.HeightElimination

def dehomogenizeAtFirstOne {R : Type} [CommRing R] (G : MvPolynomial (Fin 2) R) : Polynomial R :=
  aeval ![1, Polynomial.X] G

def WittFormSplitting : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (q : ℕ) (G : MvPolynomial (Fin 2)
      (WittVector p (PrimeCoordinates.PrimeFieldClosure p))), 1 ≤ q →
    G.IsHomogeneous q → IsUnit (evalBinaryForm G 0 1) →
    ∀ (Target2 : WittVector p (PrimeCoordinates.PrimeFieldClosure p)) (u w : Polynomial (WittVector p
        (PrimeCoordinates.PrimeFieldClosure p))),
        IsUnit Target2 →
      u * dehomogenizeAtFirstOne G + w * Polynomial.derivative (dehomogenizeAtFirstOne G) = Polynomial.C Target2 →
      ∃ θ : Fin q → WittVector p (PrimeCoordinates.PrimeFieldClosure p), Function.Injective (fun v => (θ v).coeff 0) ∧
        G = C (evalBinaryForm G 0 1) * ∏ v, (X 1 - C (θ v) * X 0)

end ArithmeticCore.SquarefreeHomogeneousForm
