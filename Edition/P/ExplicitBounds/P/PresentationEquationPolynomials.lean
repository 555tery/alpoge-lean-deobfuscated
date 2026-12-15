/- Reading edition
Defines products of powered coordinate variables with and without a selected index and
constructs the polynomial relations indexed by the presentation equations.
-/

import P.ExplicitBounds.S.SubspacePolynomialPresentation

noncomputable section
namespace ArithBounds.SubspaceTheorem2.AuxiliaryPolynomial
open ArithmeticCore ArithmeticCore.Roth2 ArithmeticCore.Roth2.Subspace2
open MvPolynomial

variable (R : Type) [CommRing R] {N q d : ℕ}

def poweredRowProduct (G : ℕ) (f : Fin q) : MvPolynomial (PresentationVariable N q d) R := ∏ i : Fin N, X (PresentationVariable.u f i) ^ G

def poweredProductExcept (G : ℕ) (f : Fin q) : MvPolynomial (PresentationVariable N q d) R :=
    ∏ f' ∈ Finset.univ.erase f, poweredRowProduct R G f'

def presentationEquationPolynomial (B : Fin q → Matrix (Fin N) (Fin N) R) (matrixIndex : Fin d → Fin q) (M M₀ : ℤ) (shiftCoeff2 : ℕ)
    (j₁ j₂ : Fin N)
    (e G shift11 r : ℕ) : PresentationEquation N q d → MvPolynomial (PresentationVariable N q d) R
  | .inl (ρ, i, b) => X (PresentationVariable.n ρ i b) - X (PresentationVariable.f670928 ρ) * matrixRowLinearForm R B (matrixIndex ρ) i b
  | .inr (.inl ρ) => X (PresentationVariable.n' ρ) - X (PresentationVariable.f670928 ρ) * X PresentationVariable.firstSingleton
  | .inr (.inr (.inl k)) =>
    ![X PresentationVariable.energy - (∑ ρ : Fin d, X (PresentationVariable.f670928 ρ)) ^ e * X PresentationVariable.firstSingleton,
      X PresentationVariable.squareInterp - X PresentationVariable.energy * ∏ f : Fin q, poweredRowProduct R G f] k
  | .inr (.inr (.inr (.inl (f, i, b)))) => C (M : R) ^ r * matrixRowLinearForm R B f i b - X (PresentationVariable.u f i) ^ r * X
      (PresentationVariable.y' f i b)
  | .inr (.inr (.inr (.inr k))) =>
    ![(∑ f : Fin q, X (PresentationVariable.A f) * poweredProductExcept R G f) - C (M : R) ^ shift11,
      C (M₀ : R) * signedMaximalMinor2 R j₁ - X PresentationVariable.g * X PresentationVariable.a,
      C (M₀ : R) * (signedMaximalMinor2 R j₂ + C (shiftCoeff2 : R) * signedMaximalMinor2 R j₁) -
          X PresentationVariable.g * X PresentationVariable.fifthSingleton,
      X PresentationVariable.seventhSingleton * X PresentationVariable.a + X PresentationVariable.eighthSingleton *
          X PresentationVariable.fifthSingleton - C (M₀ : R)] k

end ArithBounds.SubspaceTheorem2.AuxiliaryPolynomial
