/- Reading edition
Defines the projection onto the orthogonal complement of a nonzero vector and a loss
weight summing Hermitian quadratic forms of projected polynomial data, normalized by the
squared norm.
-/

import P.Hyperbolicity.A.AnalyticImplicationsForPeriodWeights
import P.Hyperbolicity.P.PolynomialFrameWeightRestriction

noncomputable section

namespace ArithmeticCore.Hyperbolic2.LossWeightDefinitions

open FrameWeightRestriction

variable {N R : ℕ}

def tangentProjection (y : ComplexVec N) (l : Fin N) : ComplexVec N :=
  fun k => (if l = k then 1 else 0) - y l * star (y k) / (normSq2 y : ℂ)

def curvatureDensity (σ : Fin R → Fin N → MvPolynomial (Fin N) ℂ) (c : Fin R → Fin R → MvPolynomial (Fin N × Fin N) ℂ)
    (y : ComplexVec N) : ℝ :=
  (∑ l, realQuadraticForm (normalizedWeightMatrix c y) fun i => tangentProjection y l ⬝ᵥ fun k => MvPolynomial.eval y (σ i k)) / normSq2 y

end ArithmeticCore.Hyperbolic2.LossWeightDefinitions
