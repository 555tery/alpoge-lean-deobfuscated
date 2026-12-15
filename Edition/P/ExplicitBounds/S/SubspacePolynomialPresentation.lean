/- Reading edition
Defines variable and equation indices, signed maximal minors, and products omitting a
selected block for an explicit polynomial system associated with a family of matrices.
-/

import P.Roth.O.OrthogonalVectorHeightSpecifications
import P.Arithmetic.A.ArithmeticConstraintAndVanishingData
section

noncomputable section
namespace ArithBounds.SubspaceTheorem2
open MvPolynomial

abbrev PresentationVariable (N q d : ℕ) : Type :=
  (Fin (N - 1) × Fin N) ⊕ Fin d ⊕ (Fin d × Fin N × Fin (N - 1)) ⊕ Fin d ⊕ (Fin q × Fin N) ⊕
    (Fin q × Fin N × Fin (N - 1)) ⊕ Fin q ⊕ Fin 8

namespace PresentationVariable
variable {N q d : ℕ}
abbrev y (b : Fin (N - 1)) (i : Fin N) : PresentationVariable N q d := .inl (b, i)
abbrev f670928 (ρ : Fin d) : PresentationVariable N q d := .inr (.inl ρ)
abbrev n (ρ : Fin d) (i : Fin N) (b : Fin (N - 1)) : PresentationVariable N q d := .inr (.inr (.inl (ρ, i, b)))
abbrev n' (ρ : Fin d) : PresentationVariable N q d := .inr (.inr (.inr (.inl ρ)))
abbrev u (f : Fin q) (i : Fin N) : PresentationVariable N q d := .inr (.inr (.inr (.inr (.inl (f, i)))))
abbrev y' (f : Fin q) (i : Fin N) (b : Fin (N - 1)) : PresentationVariable N q d := .inr (.inr (.inr (.inr (.inr
    (.inl (f, i, b))))))
abbrev A (f : Fin q) : PresentationVariable N q d := .inr (.inr (.inr (.inr (.inr (.inr (.inl f))))))
abbrev one2 (k : Fin 8) : PresentationVariable N q d := .inr (.inr (.inr (.inr (.inr (.inr (.inr k))))))
abbrev firstSingleton : PresentationVariable N q d := one2 0
abbrev energy : PresentationVariable N q d := one2 1
abbrev squareInterp : PresentationVariable N q d := one2 2
abbrev a : PresentationVariable N q d := one2 3
abbrev fifthSingleton : PresentationVariable N q d := one2 4
abbrev g : PresentationVariable N q d := one2 5
abbrev seventhSingleton : PresentationVariable N q d := one2 6
abbrev eighthSingleton : PresentationVariable N q d := one2 7
end PresentationVariable

abbrev PresentationEquation (N q d : ℕ) : Type :=
  (Fin d × Fin N × Fin (N - 1)) ⊕ Fin d ⊕ Fin 2 ⊕ (Fin q × Fin N × Fin (N - 1)) ⊕ Fin 4

def skipColumn {N : ℕ} (j : Fin N) (i : Fin (N - 1)) : Fin N :=
  ⟨if i.1 < j.1 then i.1 else i.1 + 1, by have := i.2; have := j.2; split_ifs <;> omega⟩

section
variable (R : Type) [CommRing R] {N q d : ℕ}

def matrixRowLinearForm (B : Fin q → Matrix (Fin N) (Fin N) R) (f : Fin q) (i : Fin N) (b : Fin (N - 1)) :
    MvPolynomial (PresentationVariable N q d) R :=
  ∑ j : Fin N, C (B f i j) * X (PresentationVariable.y b j)

def signedMaximalMinor2 (j : Fin N) : MvPolynomial (PresentationVariable N q d) R :=
  (-1) ^ (j : ℕ) * Matrix.det (Matrix.of fun b i : Fin (N - 1) => (X (PresentationVariable.y b (skipColumn j i)) :
      MvPolynomial (PresentationVariable N q d) R))

def baseWeight (f : Fin q) : MvPolynomial (PresentationVariable N q d) R :=
  ∏ f' ∈ Finset.univ.erase f, ∏ i : Fin N, X (PresentationVariable.u f' i)

def presentationPolynomial (B : Fin q → Matrix (Fin N) (Fin N) R) (matrixIndex : Fin d → Fin q) (M M₀ : ℤ) (shiftCoeff2 : ℕ) (j₁ j₂ :
    Fin N)
    (e G r : ℕ) : PresentationEquation N q d → MvPolynomial (PresentationVariable N q d) R
  | .inl (ρ, i, b) => X (PresentationVariable.n ρ i b) - X (PresentationVariable.f670928 ρ) * matrixRowLinearForm R B (matrixIndex ρ) i b
  | .inr (.inl ρ) => X (PresentationVariable.n' ρ) - X (PresentationVariable.f670928 ρ) * X PresentationVariable.firstSingleton
  | .inr (.inr (.inl k)) =>
    ![X PresentationVariable.energy - (∑ ρ : Fin d, X (PresentationVariable.f670928 ρ)) ^ e * X PresentationVariable.firstSingleton,
      X PresentationVariable.squareInterp - X PresentationVariable.energy * ∏ f : Fin q, ∏ i : Fin N,
          X (PresentationVariable.u f i) ^ G] k
  | .inr (.inr (.inr (.inl (f, i, b)))) => C (M : R) ^ r * matrixRowLinearForm R B f i b - X (PresentationVariable.u f
      i) ^ r * X (PresentationVariable.y' f i b)
  | .inr (.inr (.inr (.inr k))) =>
    ![(∑ f : Fin q, X (PresentationVariable.A f) * baseWeight R f) - C (M : R),
      C (M₀ : R) * signedMaximalMinor2 R j₁ - X PresentationVariable.g * X PresentationVariable.a,
      C (M₀ : R) * (signedMaximalMinor2 R j₂ + C (shiftCoeff2 : R) * signedMaximalMinor2 R j₁) -
          X PresentationVariable.g * X PresentationVariable.fifthSingleton,
      X PresentationVariable.seventhSingleton * X PresentationVariable.a + X PresentationVariable.eighthSingleton *
          X PresentationVariable.fifthSingleton - C (M₀ : R)] k
end

def distinguishedVariable {N q d : ℕ} : ℕ → PresentationVariable N q d
  | 0 => PresentationVariable.squareInterp
  | _ + 1 => PresentationVariable.fifthSingleton

end ArithBounds.SubspaceTheorem2
