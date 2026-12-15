/- Reading edition
Defines the matrix of dual frame coordinates, the pullback of a polynomial matrix through
those coordinates and the transformation of frame coefficients.
-/

import P.Hyperbolicity.P.ProofStepInterfaceProps
import P.Hyperbolicity.P.PolynomialFrameWeightRestriction

noncomputable section

namespace ArithmeticCore.Hyperbolic2.Log2.RestrictedFrameMatrices

open ArithmeticCore.Hyperbolic2.FrameWeightRestriction

variable {N n R P : ℕ}

def evalPairingMatrix (value : Fin R → Fin P → MvPolynomial (Fin N) ℂ) (L : ℂ → Fin (n + 1) → ComplexVec P) (X : ℂ → ComplexVec N)
    (z : ℂ) : Matrix (Fin R) (Fin n) ℂ :=
  Matrix.of fun i a => L z a.succ ⬝ᵥ fun l => MvPolynomial.eval (X z) (value i l)

def restrictedWeightMatrix (value : Fin R → Fin P → MvPolynomial (Fin N) ℂ)
    (h : Fin R → Fin R → MvPolynomial (Fin N × Fin N) ℂ) (L : ℂ → Fin (n + 1) → ComplexVec P) (X : ℂ → ComplexVec N)
    (z : ℂ) : Fin n → Fin n → ℂ :=
  fun a b => ((evalPairingMatrix value L X z).conjTranspose * normalizedWeightMatrix h (X z) * evalPairingMatrix value L X z) a b

def subspaceBasisVec (U : ℂ → Fin n → Fin n → ℂ) (c : ℂ → Fin n → ComplexVec R) (z : ℂ) (j : Fin n) : ComplexVec R :=
  ∑ a, U z j a • c z a

end ArithmeticCore.Hyperbolic2.Log2.RestrictedFrameMatrices
