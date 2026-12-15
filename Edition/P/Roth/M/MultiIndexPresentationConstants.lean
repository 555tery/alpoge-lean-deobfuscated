/- Reading edition
Defines explicit numerical parameters, recursive bounds, exponent assignments and variable
weights for the subspace polynomial presentation indexed by bounded exponent vectors.
-/

module
public import P.Roth.S.SubspaceMultiIndexPresentation
public import P.Roth.W.WittCofactorsAndMinorElimination

@[expose] public section

noncomputable section
namespace ArithmeticCore.Roth2.Subspace2

def baseScale3 (N t : ℕ) : ℕ := 24 * N * (N + 1) * (t + 1)
def rankBound2 (N t : ℕ) : ℕ := baseScale3 N t ^ 2
def logSizeBound3 (N q : ℕ) : ℕ := Nat.log 2 (8 * (q + 1) * N) + 1
def auxCount3 (N q : ℕ) : ℕ := N + (logSizeBound3 N q + 1) * N + logSizeBound3 N q
def logOffset2 (N q : ℕ) : ℕ := logSizeBound3 N q + 2 * auxCount3 N q + 4
def exponentScale (N q t : ℕ) : ℕ := 16 * N * logOffset2 N q * (t + 1)
def wittLength (N q t : ℕ) : ℕ := 4 ^ ((exponentScale N q t + 3 + logSizeBound3 N q + 1) / 2) - 1
def heightParam2 (N q d t : ℕ) : ℕ := 2 * d * N ^ 2 * (exponentScale N q t + logOffset2 N q) + 1
def relationDegree (N q d t : ℕ) : ℕ := (4 * wittLength N q t + 1) * (wittLength N q t + 1) * (rankBound2 N t +
    1) + 8 * heightParam2 N q d t + 5
def approxDenominator (N q d t : ℕ) : ℕ := d * ((wittLength N q t + 1) * N * (exponentScale N q t + logOffset2 N q) + 1)
def degreeProduct (N q d t : ℕ) : ℕ := N * (exponentScale N q t + logOffset2 N q) * relationDegree N q d t
def controlExponent (N q t : ℕ) (g : ControlIndex N q (rankBound2 N t)) : ℕ :=
  exponentScale N q t * ((∑ i, (g.2 i : ℕ)) - 1) - logOffset2 N q
def maxExponent2 (N q t : ℕ) : ℕ := exponentScale N q t * N * rankBound2 N t
def importedOrder (N q d t : ℕ) : ℕ := importedKappa2 (wittLength N q t) (degreeProduct N q d t)
def degreeIncrement (N q d t u : ℕ) : ℕ :=
  d * N * (u + 1) * (2 * relationDegree N q d t * (2 * heightParam2 N q d t * approxDenominator N q d t + 2 *
      heightParam2 N q d t) + relationDegree N q d t +
    2 * importedOrder N q d t * N)
def degreeSeq (N q d t u : ℕ) : ℕ → ℕ
  | 0 => 0
  | 1 => d * importedOrder N q d t
  | j + 2 => degreeSeq N q d t u (j + 1) + importedOrder N q d t +
      (d - 1) * (4 * (degreeSeq N q d t u (j + 1) + importedOrder N q d t) + 2 + degreeIncrement N q d t u)
def slotDegreeBound (N q d t u j : ℕ) : ℕ := 4 * (degreeSeq N q d t u (j - 1) + importedOrder N q d t) + 2 + degreeIncrement N q d t u
def shiftedSlotDegree (N q d t u : ℕ) : ℕ → ℕ
  | 0 => relationDegree N q d t
  | j + 1 => slotDegreeBound N q d t u (j + 2)
def controlCount (N q t : ℕ) : ℕ := q * (rankBound2 N t + 1) ^ N
def heightCap (N q d t : ℕ) : ℕ :=
  4 * heightParam2 N q d t * approxDenominator N q d t + 4 * heightParam2 N q d t + maxExponent2 N q t *
      controlCount N q t * (8 * d * N + 8) + 4 * N + 4
def totalSize (N q d t u : ℕ) : ℕ :=
  (N + q + d + t + u + wittLength N q t + rankBound2 N t + heightParam2 N q d t + relationDegree N q d t +
      approxDenominator N q d t + maxExponent2 N q t +
    degreeProduct N q d t + importedOrder N q d t + degreeIncrement N q d t u + degreeSeq N q d t u (d + 1) +
        slotDegreeBound N q d t u (d + 1) +
    heightCap N q d t + controlCount N q t + 10) ^ 8

def variableWeightBound (N q d t : ℕ) (c : Fin d → Fin N → ℝ) (h' : ℝ) : VariableIndex2 N q d (rankBound2 N t) → ℝ
  | .inl _ => 2
  | .inr (.inl _) => 2 * heightParam2 N q d t + 1 / (2 * approxDenominator N q d t)
  | .inr (.inr (.inl (ρ, i, _))) => 2 * heightParam2 N q d t + c ρ i + 1 / (2 * approxDenominator N q d t)
  | .inr (.inr (.inr (.inl ρ))) =>
    3 * heightParam2 N q d t - (exponentScale N q t * ∑ i, c ρ i + N * logOffset2 N q) + 1 / (2 * approxDenominator N q d t)
  | .inr (.inr (.inr (.inr (.inr (.inr (.inr k)))))) =>
    (![(2 * heightParam2 N q d t : ℝ), (2 * heightParam2 N q d t + 1 / (2 * approxDenominator N q d t)) *
        approxDenominator N q d t + 2 * heightParam2 N q d t,
      heightCap N q d t, (1 + 1 / (4 * d)) * h', (1 + 1 / (4 * d)) * h', N, heightCap N q d t, heightCap N q d t] : Fin 8 → ℝ) k
  | _ => heightCap N q d t

def slotHeightSeq (N q d t u : ℕ) (h' : ℝ) : ℕ → ℝ
  | 0 => d * (2 * heightParam2 N q d t * approxDenominator N q d t + heightParam2 N q d t + 1) * relationDegree N q d t
  | j + 1 => d * (relationDegree N q d t * ((2 * heightParam2 N q d t + 1 / (2 * approxDenominator N q d t)) *
      approxDenominator N q d t + 2 * heightParam2 N q d t) +
      importedOrder N q d t * N) + (1 + 1 / (4 * d)) * h' * degreeSeq N q d t u (j + 2)

end ArithmeticCore.Roth2.Subspace2
