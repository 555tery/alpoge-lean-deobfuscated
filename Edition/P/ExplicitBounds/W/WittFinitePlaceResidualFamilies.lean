/- Reading edition
Defines Witt families for rescaled linear combinations, inverse matrix substitutions and
residual terms obtained by evaluating the finite place relations.
-/

import P.ExplicitBounds.W.WittAuxiliaryReductionStatements

noncomputable section
namespace ArithBounds.SubspaceTheorem2.AuxiliaryPolynomial
open ArithmeticCore ArithmeticCore.Roth2 ArithmeticCore.Roth2.Subspace2
open AuxiliaryTheory AuxiliaryTheory.CoordinateModels.WittPolynomials MvPolynomial ArithmeticCore

section
variable (p : ℕ) [Fact p.Prime] (N q d t : ℕ) {R : Type} [CommRing R]

def finitePlaceRelationIndex (g : Fin q) (k : Fin N) (b : Fin (N - 1)) : PresentationEquation N q d :=
  .inr (.inr (.inr (.inl (g, k, b))))

def inverseIntegerPower (M : ℤ) : WittVector p (PrimeCoordinates.PrimeFieldClosure p) :=
  Ring.inverse ((M : WittVector p (PrimeCoordinates.PrimeFieldClosure p)) ^ substitutionPower N q t)

def rescaledWittLinearCombination (M : ℤ) (i : Fin d) (g : Fin q) (a : Fin (N - 1) →
    WittVector p (PrimeCoordinates.PrimeFieldClosure p)) :
    CoordinateFamily p (Fin N) (CoordPolynomial (PrimeCoordinates.PrimeFieldClosure p) fun _ :
        PresentationVariable N q d × Fin d => wittOrder N q t + 1) := fun k =>
    ∑ b, WittVector.map (C : PrimeCoordinates.PrimeFieldClosure p →+* CoordPolynomial
        (PrimeCoordinates.PrimeFieldClosure p) fun _ : PresentationVariable N q d × Fin d =>
        wittOrder N q t + 1)
      (inverseIntegerPower p N q t M * a b) * wittVariables p _ (PrimeCoordinates.PrimeFieldClosure p) (PresentationVariable.y' g k b, i)

def inverseMatrixScaledFamily (σ : Fin d → (R →+* WittVector p (PrimeCoordinates.PrimeFieldClosure p)))
    (B : Fin q → Matrix (Fin N) (Fin N) R) (M : ℤ)
    (i : Fin d) (g : Fin q) (a : Fin (N - 1) → WittVector p (PrimeCoordinates.PrimeFieldClosure p)) :
    CoordinateFamily p (Fin N) (CoordPolynomial (PrimeCoordinates.PrimeFieldClosure p) fun _ :
        PresentationVariable N q d × Fin d => wittOrder N q t + 1) :=
  CoordinateFamily.map (ev (PrimeCoordinates.PrimeFieldClosure p) (fun _ : Fin N => wittOrder N q t + 1) fun k =>
      wittVariables p (fun _ : PresentationVariable N q d × Fin d => wittOrder N q t + 1)
          (PrimeCoordinates.PrimeFieldClosure p) (PresentationVariable.u g k, i) ^ substitutionPower N q t *
        rescaledWittLinearCombination p N q d t M i g a k).toRingHom
    (matrixActionFamily p (PrimeCoordinates.PrimeFieldClosure p) (wittOrder N q t) N (inverseWittMatrix p N q d σ B i g))

def formalFinitePlaceResidualFamily (σ : Fin d → (R →+* WittVector p (PrimeCoordinates.PrimeFieldClosure p)))
    (B : Fin q → Matrix (Fin N) (Fin N) R) (M : ℤ)
    (i : Fin d) (g : Fin q) (a : Fin (N - 1) → WittVector p (PrimeCoordinates.PrimeFieldClosure p)) :
    CoordinateFamily p (Fin N) (CoordPolynomial (PrimeCoordinates.PrimeFieldClosure p) fun _ :
        PresentationEquation N q d × Fin d => wittOrder N q t + 1) :=
  fun j => ∑ k, WittVector.map (C : PrimeCoordinates.PrimeFieldClosure p →+* CoordPolynomial
      (PrimeCoordinates.PrimeFieldClosure p) fun _ :
      PresentationEquation N q d × Fin d => wittOrder N q t + 1)
      (inverseWittMatrix p N q d σ B i g j k * inverseIntegerPower p N q t M) *
    ∑ b, WittVector.map (C : PrimeCoordinates.PrimeFieldClosure p →+* CoordPolynomial
        (PrimeCoordinates.PrimeFieldClosure p) fun _ : PresentationEquation N q d × Fin d =>
        wittOrder N q t + 1)
      (a b) * wittVariables p _ (PrimeCoordinates.PrimeFieldClosure p) (finitePlaceRelationIndex N q d g k b, i)

def finitePlaceResidualFamily (σ : Fin d → (R →+* WittVector p (PrimeCoordinates.PrimeFieldClosure p)))
    (B : Fin q → Matrix (Fin N) (Fin N) R)
    (matrixIndex : Fin d → Fin q) (M M₀ : ℤ) (shiftCoeff2 : ℕ) (j₁ j₂ : Fin N) (i : Fin d) (g : Fin q)
    (a : Fin (N - 1) → WittVector p (PrimeCoordinates.PrimeFieldClosure p)) :
    CoordinateFamily p (Fin N) (CoordPolynomial (PrimeCoordinates.PrimeFieldClosure p) fun _ :
        PresentationVariable N q d × Fin d => wittOrder N q t + 1) :=
  CoordinateFamily.map (ev (PrimeCoordinates.PrimeFieldClosure p) (fun _ : PresentationEquation N q d × Fin d => wittOrder N q t + 1)
      (wittRelationFamily2 p N q d t σ B matrixIndex M M₀ shiftCoeff2 j₁ j₂ (wittOrder N q t + 1))).toRingHom
    (formalFinitePlaceResidualFamily p N q d t σ B M i g a)
end

end ArithBounds.SubspaceTheorem2.AuxiliaryPolynomial
