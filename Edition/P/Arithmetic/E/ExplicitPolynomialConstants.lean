/- Reading edition
Defines explicit natural-number constants polynomial and factorial in the degree data,
then combines them into a main bound and its derived constant for the effective height
argument.
-/

import P.NumberFields.C.CurveHeightAndGoodReductionStatements

namespace ArithmeticCore.ExtendedVars.Construction15

def factorialScalingBound (a N : ℕ) : ℕ :=
  N.factorial * ((N + 1) * (N + 2) * (a * N + 1) ^ 2) ^ (N * (N + 1)) + N * (N + 1)

def squaredDegreeConst (a N : ℕ) : ℕ := 16 * (N + 1) ^ 2 * (a * N + 1) ^ 2

def integralScalingConst (a N : ℕ) : ℕ := 16 * (factorialScalingBound a N + 1) * (a * N + N + 2) ^ 4

def torsionBasisConst (a N : ℕ) : ℕ := 1000 * (a * N + 2) ^ 4

def secondaryScalingBound (a N : ℕ) : ℕ := 2 * squaredDegreeConst a N * (64 * (N + 1) ^ 6 * (a * N + 1) ^ 4 + squaredDegreeConst a N + 3)

def totalScalingBound (a N : ℕ) : ℕ :=
  2 * (4 * a * N ^ 2 + 2) * (factorialScalingBound a N * (a * N + N + a + 6) + 4 * a * N ^ 2 + 3)

def scalingDegreeBound (a N : ℕ) : ℕ := 4 * (1 + 4 * a * N ^ 2 + 2 * factorialScalingBound a N * (N + 1))

def combinedRankConst (a N : ℕ) : ℕ := secondaryScalingBound a N + totalScalingBound a N

def explicitMainBound (B : ℕ → ℕ) (a N : ℕ) : ℕ :=
  NumberFields.auxiliary_arithmetic_input integralScalingConst torsionBasisConst combinedRankConst scalingDegreeBound B a N

def auxiliaryBound5 (B : ℕ → ℕ) (a N : ℕ) : ℕ := 9 * explicitMainBound B a N * (explicitMainBound B a N).factorial

def derivedMainBound (B : ℕ → ℕ) (δ : ℕ) : ℕ := NumberFields.planeHeightParameter (explicitMainBound B) δ

end ArithmeticCore.ExtendedVars.Construction15
