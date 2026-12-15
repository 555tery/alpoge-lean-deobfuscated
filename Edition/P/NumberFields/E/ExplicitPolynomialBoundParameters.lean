/- Reading edition
Defines polynomial bounds in a and N and combines them with a root height constant and a
supplied function to form the explicit main bound.
-/

import P.NumberFields.C.CurveHeightAndGoodReductionStatements
import P.Arithmetic.B.BivariateHouseNormEstimates

namespace ArithmeticCore.NumberFields
open ArithmeticCore.D

def combinedBound2 (a N : ℕ) : ℕ := (quadBound a N 0 + 1) * (64 * (a + N + 2) ^ 8)
def eliminationHeightConstant (a N : ℕ) : ℕ := 64 * (a + N + 2) ^ 8
def degreeTwentyFourSummand (a N : ℕ) : ℕ := (a + N + 2) ^ 24
def equalDegreeTwentyFourSummand (a N : ℕ) : ℕ := (a + N + 2) ^ 24
def combinedHeightConstant (a N : ℕ) : ℕ := degreeTwentyFourSummand a N + equalDegreeTwentyFourSummand a N
def degreeSixteenBound (a N : ℕ) : ℕ := (a + N + 2) ^ 16
def explicitMainBound (B : ℕ → ℕ) (a N : ℕ) : ℕ := auxiliary_arithmetic_input combinedBound2 eliminationHeightConstant
    combinedHeightConstant degreeSixteenBound B a N

end ArithmeticCore.NumberFields
