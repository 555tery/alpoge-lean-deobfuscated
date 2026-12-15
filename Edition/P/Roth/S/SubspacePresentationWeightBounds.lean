/- Reading edition
Defines numerical parameters, recursive degree bounds, variable weights and height
dependent estimates for the subspace polynomial presentation with coordinate indexed
blocks.
-/

module
public import P.Roth.S.SubspacePolynomialPresentation

@[expose] public section

noncomputable section
namespace ArithmeticCore.Roth2.Subspace2

def presentationIndexScale (N t : ℕ) : ℕ := 8 * N * (t + 1) + 1
def presentationLogScale (N q : ℕ) : ℕ := 2 * (Nat.log 2 (q * N) + 4)
def presentationQuadraticDegree (N q t : ℕ) : ℕ := presentationIndexScale N t ^ 2 * presentationLogScale N q - 1
def presentationReducedDegree (N q t : ℕ) : ℕ := presentationIndexScale N t ^ 2 * presentationLogScale N q -
    presentationIndexScale N t * presentationLogScale N q - 1
def presentationDegreeIncrement (N q t : ℕ) : ℕ := 3 * presentationIndexScale N t * presentationLogScale N q + 1
def presentationWeightParameter (N q d t : ℕ) : ℕ := 2 * d * N ^ 2 * (presentationReducedDegree N q t +
    presentationDegreeIncrement N q t) + 1
def presentationDegreeWeightFactor (N q d t : ℕ) : ℕ := 4 * presentationQuadraticDegree N q t + 8 *
    presentationWeightParameter N q d t + 5
def presentationWeightDenominator (N q d t : ℕ) : ℕ := d * (N * (presentationReducedDegree N q t +
    presentationDegreeIncrement N q t) ^ 2 + 1)
def presentationScaledWeightBound (N q d t : ℕ) : ℕ := N * (presentationReducedDegree N q t +
    presentationDegreeIncrement N q t) * presentationDegreeWeightFactor N q d t
def presentationUpperDegree (N q t : ℕ) : ℕ := 16 * N * presentationQuadraticDegree N q t * (t + 1)
def presentationDegreeGapProduct (N q t : ℕ) : ℕ := (presentationUpperDegree N q t - presentationQuadraticDegree N q t) *
    presentationReducedDegree N q t
def presentationDegreeGrowthBound (N q d t : ℕ) : ℕ :=
    (2 * presentationScaledWeightBound N q d t) ^ 4 ^ presentationQuadraticDegree N q t +
    (presentationQuadraticDegree N q t + 1) * presentationScaledWeightBound N q d t
def presentationExponentOffset (N q d t u : ℕ) : ℕ :=
  d * N * (u + 1) * (2 * presentationDegreeWeightFactor N q d t * (2 * presentationWeightParameter N q d t *
      presentationWeightDenominator N q d t + 2 * presentationWeightParameter N q d t) +
      presentationDegreeWeightFactor N q d t +
    2 * presentationDegreeGrowthBound N q d t * N)
def presentationAccumulatedDegree (N q d t u : ℕ) : ℕ → ℕ
  | 0 => 0
  | 1 => d * presentationDegreeGrowthBound N q d t
  | j + 2 => presentationAccumulatedDegree N q d t u (j + 1) + presentationDegreeGrowthBound N q d t +
      (d - 1) * (4 * (presentationAccumulatedDegree N q d t u (j + 1) + presentationDegreeGrowthBound N q d t) +
          2 + presentationExponentOffset N q d t u)
def presentationNextExponent (N q d t u j : ℕ) : ℕ := 4 * (presentationAccumulatedDegree N q d t u (j - 1) +
    presentationDegreeGrowthBound N q d t) + 2 + presentationExponentOffset N q d t u
def presentationStageExponent (N q d t u : ℕ) : ℕ → ℕ
  | 0 => presentationDegreeWeightFactor N q d t
  | j + 1 => presentationNextExponent N q d t u (j + 2)
def presentationDefaultWeight (N q d t : ℕ) : ℕ :=
  4 * presentationWeightParameter N q d t * presentationWeightDenominator N q d t + presentationDegreeGapProduct N q t *
      q * N + 4 * presentationWeightParameter N q d t + 4 * N + 4
def presentationParameterBound (N q d t u : ℕ) : ℕ :=
  (N + q + d + t + u + presentationQuadraticDegree N q t + presentationUpperDegree N q t +
      presentationWeightParameter N q d t + presentationDegreeWeightFactor N q d t +
      presentationWeightDenominator N q d t + presentationDegreeGapProduct N q t + presentationScaledWeightBound N q d t +
    presentationDegreeGrowthBound N q d t + presentationExponentOffset N q d t u + presentationAccumulatedDegree N q d t u
        (d + 1) + presentationNextExponent N q d t u (d + 1) + presentationDefaultWeight N q d t + 10) ^ 8

def presentationVariableWeight (N q d t : ℕ) (c : Fin d → Fin N → ℝ) (h' : ℝ) : HomVariableIndex N q d → ℝ
  | .inl _ => 2
  | .inr (.inl _) => 2 * presentationWeightParameter N q d t + 1 / (2 * presentationWeightDenominator N q d t)
  | .inr (.inr (.inl (ρ, i, _))) => 2 * presentationWeightParameter N q d t + c ρ i + 1 / (2 * presentationWeightDenominator N q d t)
  | .inr (.inr (.inr (.inl ρ))) =>
    3 * presentationWeightParameter N q d t - (presentationReducedDegree N q t * ∑ i,
        c ρ i + N * presentationDegreeIncrement N q t) + 1 / (2 * presentationWeightDenominator N q d t)
  | .inr (.inr (.inr (.inr (.inr (.inr (.inr k)))))) =>
    (![(2 * presentationWeightParameter N q d t : ℝ), (2 * presentationWeightParameter N q d t + 1 / (2 *
        presentationWeightDenominator N q d t)) * presentationWeightDenominator N q d t + 2 *
        presentationWeightParameter N q d t, presentationDefaultWeight N q d t,
      (1 + 1 / (4 * d)) * h', (1 + 1 / (4 * d)) * h', N, presentationDefaultWeight N q d t,
          presentationDefaultWeight N q d t] : Fin 8 → ℝ) k
  | _ => presentationDefaultWeight N q d t

def presentationStageWeightBound (N q d t u : ℕ) (h' : ℝ) : ℕ → ℝ
  | 0 => d * (2 * presentationWeightParameter N q d t * presentationWeightDenominator N q d t +
      presentationWeightParameter N q d t + 1) * presentationDegreeWeightFactor N q d t
  | j + 1 => d * (presentationDegreeWeightFactor N q d t * ((2 * presentationWeightParameter N q d t + 1 /
      (2 * presentationWeightDenominator N q d t)) * presentationWeightDenominator N q d t + 2 *
      presentationWeightParameter N q d t) +
      presentationDegreeGrowthBound N q d t * N) + (1 + 1 / (4 * d)) * h' * presentationAccumulatedDegree N q d t u (j + 2)

end ArithmeticCore.Roth2.Subspace2
