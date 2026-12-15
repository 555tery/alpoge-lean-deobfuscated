/- Reading edition
Defines scaled Witt vector inputs, composes twisted inverse matrix actions with them, and
substitutes polynomial relations into an auxiliary inverse matrix family.
-/

module
public import P.Roth.W.WittRelationIdealDefinitions

@[expose] public section

noncomputable section
namespace ArithmeticCore.Roth2.Subspace2
open AuxiliaryTheory AuxiliaryTheory.CoordinateModels.WittPolynomials MvPolynomial ArithmeticCore

section
variable (p : ℕ) [Fact p.Prime] (N q d t : ℕ) {R : Type} [CommRing R]

def multiIndexLinearRelationIdx (g : ControlIndex N q (rankBound2 N t)) (k : Fin N) (b : Fin (N - 1)) :
    RelationIndex2 N q d (rankBound2 N t) :=
  .inr (.inr (.inr (.inl (g, k, b))))

def inverseIntegerPower2 (M : ℤ) : WittVector p (PrimeCoordinates.PrimeFieldClosure p) := Ring.inverse ((M :
    WittVector p (PrimeCoordinates.PrimeFieldClosure p)) ^ rankBound2 N t)

def scaledMultiIndexFamily (M : ℤ) (i : Fin d) (g : ControlIndex N q (rankBound2 N t)) (a : Fin (N - 1) →
    WittVector p (PrimeCoordinates.PrimeFieldClosure p)) :
    CoordinateFamily p (Fin (N + 1)) (CoordPolynomial (PrimeCoordinates.PrimeFieldClosure p) fun _ :
        VariableIndex2 N q d (rankBound2 N t) × Fin d => wittLength N q t + 1) :=
  Fin.cases (motive := fun _ => WittVector p (CoordPolynomial (PrimeCoordinates.PrimeFieldClosure p) fun _ :
      VariableIndex2 N q d (rankBound2 N t) × Fin d => wittLength N q t + 1))
    (wittVariables p _ (PrimeCoordinates.PrimeFieldClosure p) (VariableIndex2.u g, i)) fun k =>
    ∑ b, WittVector.map (C : PrimeCoordinates.PrimeFieldClosure p →+* CoordPolynomial
        (PrimeCoordinates.PrimeFieldClosure p) fun _ : VariableIndex2 N q d (rankBound2 N t) × Fin d =>
        wittLength N q t + 1)
      (inverseIntegerPower2 p N t M * a b) * wittVariables p _ (PrimeCoordinates.PrimeFieldClosure p) (VariableIndex2.y' g k b, i)

def multiIndexInverseTwistFamily (σ : Fin d → (R →+* WittVector p (PrimeCoordinates.PrimeFieldClosure p))) (B : Fin q →
    Matrix (Fin N) (Fin N) R) (M : ℤ)
    (i : Fin d) (g : ControlIndex N q (rankBound2 N t)) (a : Fin (N - 1) → WittVector p (PrimeCoordinates.PrimeFieldClosure p)) :
    CoordinateFamily p (Fin N) (CoordPolynomial (PrimeCoordinates.PrimeFieldClosure p) fun _ :
        VariableIndex2 N q d (rankBound2 N t) × Fin d => wittLength N q t + 1) :=
  CoordinateFamily.map (ev (PrimeCoordinates.PrimeFieldClosure p) (fun _ : Fin (N + 1) =>
      wittLength N q t + 1) (scaledMultiIndexFamily p N q d t M i g a)).toRingHom
    (CoordinateFamily.map (ev (PrimeCoordinates.PrimeFieldClosure p) (fun _ : Fin N => wittLength N q t + 1)
        (weightedHomogenizedWittFamily p (PrimeCoordinates.PrimeFieldClosure p) (wittLength N q t) N fun k => (g.2 k : ℕ))).toRingHom
      (matrixWittFamily p (PrimeCoordinates.PrimeFieldClosure p) (wittLength N q t) N (inverseMappedMatrix p N q d σ B i g.1)))

def multiIndexRelationCombination (σ : Fin d → (R →+* WittVector p (PrimeCoordinates.PrimeFieldClosure p))) (B : Fin q →
    Matrix (Fin N) (Fin N) R) (M : ℤ)
    (i : Fin d) (g : ControlIndex N q (rankBound2 N t)) (a : Fin (N - 1) → WittVector p (PrimeCoordinates.PrimeFieldClosure p)) :
    CoordinateFamily p (Fin N) (CoordPolynomial (PrimeCoordinates.PrimeFieldClosure p) fun _ :
        RelationIndex2 N q d (rankBound2 N t) × Fin d => wittLength N q t + 1) :=
  fun j => ∑ k, WittVector.map (C : PrimeCoordinates.PrimeFieldClosure p →+* CoordPolynomial
      (PrimeCoordinates.PrimeFieldClosure p) fun _ : RelationIndex2 N q d (rankBound2 N t) × Fin d =>
      wittLength N q t + 1)
      (inverseMappedMatrix p N q d σ B i g.1 j k * inverseIntegerPower2 p N t M) *
    ∑ b, WittVector.map (C : PrimeCoordinates.PrimeFieldClosure p →+* CoordPolynomial
        (PrimeCoordinates.PrimeFieldClosure p) fun _ : RelationIndex2 N q d (rankBound2 N t) × Fin d =>
        wittLength N q t + 1)
      (a b) * wittVariables p _ (PrimeCoordinates.PrimeFieldClosure p) (multiIndexLinearRelationIdx N q d t g k b, i)

def evaluatedMultiIndexCorrection (σ : Fin d → (R →+* WittVector p (PrimeCoordinates.PrimeFieldClosure p))) (B : Fin q →
    Matrix (Fin N) (Fin N) R)
    (matrixIndex : Fin d → Fin q) (M M₀ : ℤ) (shiftCoeff2 : ℕ) (j₁ j₂ : Fin N) (i : Fin d) (g : ControlIndex N q (rankBound2 N t))
    (a : Fin (N - 1) → WittVector p (PrimeCoordinates.PrimeFieldClosure p)) :
    CoordinateFamily p (Fin N) (CoordPolynomial (PrimeCoordinates.PrimeFieldClosure p) fun _ :
        VariableIndex2 N q d (rankBound2 N t) × Fin d => wittLength N q t + 1) :=
  CoordinateFamily.map (ev (PrimeCoordinates.PrimeFieldClosure p) (fun _ : RelationIndex2 N q d (rankBound2 N t) × Fin d =>
      wittLength N q t + 1)
      (specializedWittRelations p N q d t σ B matrixIndex M M₀ shiftCoeff2 j₁ j₂ (wittLength N q t + 1))).toRingHom
    (multiIndexRelationCombination p N q d t σ B M i g a)
end

end ArithmeticCore.Roth2.Subspace2
