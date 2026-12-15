/- Reading edition
Defines Witt polynomial families using inverse integer powers, auxiliary variables, and
inverse matrices, together with their images under successive polynomial substitutions.
-/

import P.ExplicitBounds.W.WittRelationCertificateFramework
section

noncomputable section
namespace ArithBounds.SubspaceTheorem2
open AuxiliaryTheory AuxiliaryTheory.CoordinateModels.WittPolynomials MvPolynomial

section
variable (p : ℕ) [Fact p.Prime] (N q d t : ℕ) {R : Type} [CommRing R]

def auxiliaryMatrixVarIndex (g : MatrixMultiIndex N q (importedKappa5 N t)) (k : Fin N) (b : Fin (N - 1)) :
    MultiIndexRelationIndex N q d (importedKappa5 N t) :=
  .inr (.inr (.inr (.inl (g, k, b))))

def inverseKappaPower (M : ℤ) : WittVector p (PrimeCoordinates.PrimeFieldClosure p) := Ring.inverse ((M : WittVector p
    (PrimeCoordinates.PrimeFieldClosure p)) ^ importedKappa5 N t)

def scaledWittInputFamily (M : ℤ) (i : Fin d) (g : MatrixMultiIndex N q (importedKappa5 N t)) (a : Fin (N - 1) → WittVector p
    (PrimeCoordinates.PrimeFieldClosure p)) :
    CoordinateFamily p (Fin (N + 1)) (CoordPolynomial (PrimeCoordinates.PrimeFieldClosure p) fun _ :
        MultiIndexPresentationVariable N q d (importedKappa5 N t) × Fin d => importedKappa10 N q t +
        1) :=
  Fin.cases (motive := fun _ => WittVector p (CoordPolynomial (PrimeCoordinates.PrimeFieldClosure p) fun _ :
      MultiIndexPresentationVariable N q d (importedKappa5 N t) ×
      Fin d => importedKappa10 N q t + 1))
    (wittVariables p _ (PrimeCoordinates.PrimeFieldClosure p) (MultiIndexPresentationVariable.u g, i)) fun k =>
    ∑ b, WittVector.map (C : PrimeCoordinates.PrimeFieldClosure p →+* CoordPolynomial
        (PrimeCoordinates.PrimeFieldClosure p) fun _ : MultiIndexPresentationVariable N q d (importedKappa5 N t) ×
        Fin d => importedKappa10 N q t + 1)
      (inverseKappaPower p N t M * a b) * wittVariables p _ (PrimeCoordinates.PrimeFieldClosure p)
          (MultiIndexPresentationVariable.y' g k b, i)

def composedWittMatrixFamily (σ : Fin d → (R →+* WittVector p (PrimeCoordinates.PrimeFieldClosure p))) (B : Fin q → Matrix (Fin N) (Fin
    N) R) (M : ℤ)
    (i : Fin d) (g : MatrixMultiIndex N q (importedKappa5 N t)) (a : Fin (N - 1) → WittVector p (PrimeCoordinates.PrimeFieldClosure p)) :
    CoordinateFamily p (Fin N) (CoordPolynomial (PrimeCoordinates.PrimeFieldClosure p) fun _ :
        MultiIndexPresentationVariable N q d (importedKappa5 N t) × Fin d => importedKappa10 N q t + 1) :=
  CoordinateFamily.map (ev (PrimeCoordinates.PrimeFieldClosure p) (fun _ : Fin (N + 1) =>
      importedKappa10 N q t + 1) (scaledWittInputFamily p N q d t M i g
      a)).toRingHom
    (CoordinateFamily.map (ev (PrimeCoordinates.PrimeFieldClosure p) (fun _ : Fin N => importedKappa10 N q t + 1)
        (twistFamily p (PrimeCoordinates.PrimeFieldClosure p) (importedKappa10 N q t) N fun k => (g.2 k : ℕ))).toRingHom
      (matrixActionFamily p (PrimeCoordinates.PrimeFieldClosure p) (importedKappa10 N q t) N (inverseMappedMatrix p N q d σ B i g.1)))

def scaledInverseMatrixFamily (σ : Fin d → (R →+* WittVector p (PrimeCoordinates.PrimeFieldClosure p))) (B : Fin q → Matrix (Fin N) (Fin
    N) R) (M : ℤ)
    (i : Fin d) (g : MatrixMultiIndex N q (importedKappa5 N t)) (a : Fin (N - 1) → WittVector p (PrimeCoordinates.PrimeFieldClosure p)) :
    CoordinateFamily p (Fin N) (CoordPolynomial (PrimeCoordinates.PrimeFieldClosure p) fun _ :
        MultiIndexRelationIndex N q d (importedKappa5 N t) × Fin d => importedKappa10 N q t + 1) :=
  fun j => ∑ k, WittVector.map (C : PrimeCoordinates.PrimeFieldClosure p →+* CoordPolynomial
      (PrimeCoordinates.PrimeFieldClosure p) fun _ : MultiIndexRelationIndex N q d
      (importedKappa5 N t) × Fin d => importedKappa10 N q t + 1)
      (inverseMappedMatrix p N q d σ B i g.1 j k * inverseKappaPower p N t M) *
    ∑ b, WittVector.map (C : PrimeCoordinates.PrimeFieldClosure p →+* CoordPolynomial
        (PrimeCoordinates.PrimeFieldClosure p) fun _ : MultiIndexRelationIndex N q d (importedKappa5 N t)
        × Fin d => importedKappa10 N q t + 1)
      (a b) * wittVariables p _ (PrimeCoordinates.PrimeFieldClosure p) (auxiliaryMatrixVarIndex N q d t g k b, i)

def substitutedInverseMatrixFamily (σ : Fin d → (R →+* WittVector p (PrimeCoordinates.PrimeFieldClosure p))) (B : Fin q →
    Matrix (Fin N) (Fin
    N) R)
    (matrixIndex : Fin d → Fin q) (M M₀ : ℤ) (shiftCoeff2 : ℕ) (j₁ j₂ : Fin N) (i : Fin d) (g : MatrixMultiIndex N q (importedKappa5 N t))
    (a : Fin (N - 1) → WittVector p (PrimeCoordinates.PrimeFieldClosure p)) :
    CoordinateFamily p (Fin N) (CoordPolynomial (PrimeCoordinates.PrimeFieldClosure p) fun _ :
        MultiIndexPresentationVariable N q d (importedKappa5 N t) × Fin d => importedKappa10 N q t + 1) :=
  CoordinateFamily.map (ev (PrimeCoordinates.PrimeFieldClosure p) (fun _ : MultiIndexRelationIndex N q d
      (importedKappa5 N t) × Fin d => importedKappa10 N q t + 1)
      (wittRelationFamily p N q d t σ B matrixIndex M M₀ shiftCoeff2 j₁ j₂ (importedKappa10 N q t + 1))).toRingHom
    (scaledInverseMatrixFamily p N q d t σ B M i g a)
end

end ArithBounds.SubspaceTheorem2
