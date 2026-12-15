/- Reading edition
Defines explicit parameters for the multi-index presentation, including exponent bounds,
recursive degree estimates, variable weights, and an aggregate eighth-power bound.
-/

import P.ExplicitBounds.M.MultiIndexPolynomialPresentation
import P.ExplicitBounds.W.WittInverseAndMinorReductionDefs
section

noncomputable section
namespace ArithBounds.SubspaceTheorem2
def importedKappa4 (N t : ℕ) : ℕ := 24 * N * (N + 1) * (t + 1)
def importedKappa5 (N t : ℕ) : ℕ := importedKappa4 N t ^ 2
def importedKappa6 (N q : ℕ) : ℕ := Nat.log 2 (8 * (q + 1) * N) + 1
def importedKappa7 (N q : ℕ) : ℕ := N + (importedKappa6 N q + 1) * N + importedKappa6 N q
def importedKappa8 (N q : ℕ) : ℕ := importedKappa6 N q + 2 * importedKappa7 N q + 4
def importedKappa9 (N q t : ℕ) : ℕ := 16 * N * importedKappa8 N q * (t + 1)
def importedKappa10 (N q t : ℕ) : ℕ := 4 ^ ((importedKappa9 N q t + 3 + importedKappa6 N q + 1) / 2) - 1
def importedKappa11 (N q d t : ℕ) : ℕ := 2 * d * N ^ 2 * (importedKappa9 N q t + importedKappa8 N q) + 1
def importedKappa12 (N q d t : ℕ) : ℕ := (4 * importedKappa10 N q t + 4) * (importedKappa10 N q t + 1) * (importedKappa5 N t +
    1) + 8 * importedKappa11 N q d t + 5
def importedKappa13 (N q d t : ℕ) : ℕ := d * ((importedKappa10 N q t + 1) * N * (importedKappa9 N q t + importedKappa8 N q) + 1)
def importedKappa14 (N q d t : ℕ) : ℕ := N * (importedKappa9 N q t + importedKappa8 N q) * importedKappa12 N q d t
def multiIndexProductExponent (N q t : ℕ) (g : MatrixMultiIndex N q (importedKappa5 N t)) : ℕ :=
  importedKappa9 N q t * ((∑ i, (g.2 i : ℕ)) - 1) - importedKappa8 N q
def importedKappa15 (N q t : ℕ) : ℕ := importedKappa9 N q t * N * importedKappa5 N t
def importedKappa16 (N q d t : ℕ) : ℕ := homogeneousDegreeBound (importedKappa10 N q t) (importedKappa14 N q d t)
def importedKappa17 (N q d t u : ℕ) : ℕ :=
  d * N * (u + 1) * (2 * importedKappa12 N q d t * (2 * importedKappa11 N q d t * importedKappa13 N q d t +
      2 * importedKappa11 N q d t) + importedKappa12 N q
      d t +
    2 * importedKappa16 N q d t * N)
def importedKappa18 (N q d t u : ℕ) : ℕ → ℕ
  | 0 => 0
  | 1 => d * importedKappa16 N q d t
  | j + 2 => importedKappa18 N q d t u (j + 1) + importedKappa16 N q d t +
      (d - 1) * (4 * (importedKappa18 N q d t u (j + 1) + importedKappa16 N q d t) + 2 + importedKappa17 N q d t u)
def importedKappa19 (N q d t u j : ℕ) : ℕ := 4 * (importedKappa18 N q d t u (j - 1) + importedKappa16 N q d t) +
    2 + importedKappa17 N q d t u
def multiIndexExponentSequence (N q d t u : ℕ) : ℕ → ℕ
  | 0 => importedKappa12 N q d t
  | j + 1 => importedKappa19 N q d t u (j + 2)
def importedKappa20 (N q t : ℕ) : ℕ := q * (importedKappa5 N t + 1) ^ N
def importedKappa21 (N q d t : ℕ) : ℕ :=
  4 * importedKappa11 N q d t * importedKappa13 N q d t + 4 * importedKappa11 N q d t + importedKappa15 N q t *
      importedKappa20 N q t * (8 * d * N +
      8) + 4 * N + 4
def importedKappa22 (N q d t u : ℕ) : ℕ :=
  (N + q + d + t + u + importedKappa10 N q t + importedKappa5 N t + importedKappa11 N q d t + importedKappa12 N q d t +
      importedKappa13 N q d t + importedKappa15 N q t +
    importedKappa14 N q d t + importedKappa16 N q d t + importedKappa17 N q d t u + importedKappa18 N q d t u (d +
        1) + importedKappa19 N q d t u (d +
        1) +
    importedKappa21 N q d t + importedKappa20 N q t + 10) ^ 8

def multiIndexVariableWeight (N q d t : ℕ) (c : Fin d → Fin N → ℝ) (h' : ℝ) : MultiIndexPresentationVariable N q d
    (importedKappa5 N t) → ℝ
  | .inl _ => 2
  | .inr (.inl _) => 2 * importedKappa11 N q d t + 1 / (2 * importedKappa13 N q d t)
  | .inr (.inr (.inl (ρ, i, _))) => 2 * importedKappa11 N q d t + c ρ i + 1 / (2 * importedKappa13 N q d t)
  | .inr (.inr (.inr (.inl ρ))) =>
    3 * importedKappa11 N q d t - (importedKappa9 N q t * ∑ i, c ρ i + N * importedKappa8 N q) + 1 / (2 * importedKappa13 N q d t)
  | .inr (.inr (.inr (.inr (.inr (.inr (.inr k)))))) =>
    (![(2 * importedKappa11 N q d t : ℝ), (2 * importedKappa11 N q d t + 1 / (2 * importedKappa13 N q d t)) *
        importedKappa13 N q d t + 2 * importedKappa11 N
        q d t,
      importedKappa21 N q d t, (1 + 1 / (4 * d)) * h', (1 + 1 / (4 * d)) * h', N, importedKappa21 N q d t, importedKappa21 N q d t]
          : Fin 8 → ℝ) k
  | _ => importedKappa21 N q d t

def multiIndexStageWeightBound (N q d t u : ℕ) (h' : ℝ) : ℕ → ℝ
  | 0 => d * (2 * importedKappa11 N q d t * importedKappa13 N q d t + importedKappa11 N q d t + 1) * importedKappa12 N q d t
  | j + 1 => d * (importedKappa12 N q d t * ((2 * importedKappa11 N q d t + 1 / (2 * importedKappa13 N q d t)) *
      importedKappa13 N q d t + 2 * importedKappa11
      N q d t) +
      importedKappa16 N q d t * N) + (1 + 1 / (4 * d)) * h' * importedKappa18 N q d t u (j + 2)

end ArithBounds.SubspaceTheorem2
