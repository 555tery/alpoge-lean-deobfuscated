/- Reading edition
Defines normalized polynomial weight matrices, their restriction through polynomial frame
coordinates, and the transformation of a vector family by a matrix of coefficients.
-/

import P.Hyperbolicity.A.AnalyticImplicationsForPeriodWeights

noncomputable section

open MeasureTheory Metric Set Filter Topology Complex
open scoped ContDiff

namespace ArithmeticCore.Hyperbolic2.FrameWeightRestriction

variable {N n R : ℕ}

def evalPairingMatrix (σ : Fin R → Fin N → MvPolynomial (Fin N) ℂ) (L : ℂ → Fin (n + 1) → ComplexVec N) (X : ℂ → ComplexVec N)
    (z : ℂ) : Matrix (Fin R) (Fin n) ℂ :=
  Matrix.of fun i a => L z a.succ ⬝ᵥ fun l => MvPolynomial.eval (X z) (σ i l)

def normalizedWeightMatrix (c : Fin R → Fin R → MvPolynomial (Fin N × Fin N) ℂ) (y : ComplexVec N) : Matrix (Fin R) (Fin R) ℂ :=
  Matrix.of fun i j => MvPolynomial.eval (fun p => y p.1 * star (y p.2) / (normSq2 y : ℂ)) (c i j)

def restrictedWeightMatrix (σ : Fin R → Fin N → MvPolynomial (Fin N) ℂ) (c : Fin R → Fin R → MvPolynomial (Fin N × Fin N) ℂ)
    (L : ℂ → Fin (n + 1) → ComplexVec N) (X : ℂ → ComplexVec N) (z : ℂ) : Fin n → Fin n → ℂ :=
  fun a b => ((evalPairingMatrix σ L X z).conjTranspose * normalizedWeightMatrix c (X z) * evalPairingMatrix σ L X z) a b

def transformedFrame (U : ℂ → Fin n → Fin n → ℂ) (B : ℂ → Fin n → ComplexVec N) (z : ℂ) (j : Fin n) : ComplexVec N :=
  ∑ a, U z j a • B z a

end ArithmeticCore.Hyperbolic2.FrameWeightRestriction
