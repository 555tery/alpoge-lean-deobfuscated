/- Reading edition
Defines a local logarithmic expression corrected by the resultant and a coefficient
supremum of a reversed Taylor polynomial, together with good place conditions.
-/

module
public import P.Arithmetic.S.SuperellipticFrameCoordinates

@[expose] public section

noncomputable section
namespace ArithmeticCore.ReciprocalDifferenceHeights.Frame.Local2
open Polynomial ArithmeticCore.ReciprocalDifferenceHeights.Frame

variable {F : Type} [Field F]

def reversedTaylorResultant (f : F[X]) (t : F) : F := resultant (normalizedReverseTranslate f t) (derivative
    (normalizedReverseTranslate f t))

def coefficientValueSup (w : AbsoluteValue F ℝ) (g : F[X]) : ℝ := ⨆ i, w (weightedCenteredCoefficients g i)

def resultantWeight (N M : ℕ) : ℝ := 1 / ((N : ℝ) * ((M : ℝ) - 1) * ((M : ℝ) - 2))

def correctedLocalFrameLog (N : ℕ) (w : AbsoluteValue F ℝ) (f : F[X]) (t y : F) (i : ℕ) : ℝ :=
  Real.log (w (frameLogDerivative N f t y i)) - resultantWeight N f.natDegree * Real.log (w (reversedTaylorResultant f t)) -
    normalizedFactor2 N f.natDegree / (f.natDegree.factorial : ℝ) * Real.log (coefficientValueSup w (normalizedReverseTranslate f t))

def IsGoodAbsoluteValue (N : ℕ) (w : AbsoluteValue F ℝ) (f : F[X]) : Prop :=
  (∀ i, w (f.coeff i) ≤ 1) ∧ w (resultant f (derivative f)) = 1 ∧ w ((N * f.natDegree.factorial : ℕ) : F) = 1

end ArithmeticCore.ReciprocalDifferenceHeights.Frame.Local2
