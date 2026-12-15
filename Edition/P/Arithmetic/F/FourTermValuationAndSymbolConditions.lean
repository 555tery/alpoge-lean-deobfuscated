/- Reading edition
Defines valuation estimates for quadratic expressions and auxiliary quantities built from
logarithmic derivatives, half-symbols and permutations of a four-term relation.
-/

import P.Arithmetic.S.SeventhPowerDifferentialInvariants

noncomputable section
namespace ArithmeticCore.DiophantineExamples
open Classical ArithmeticCore.ValuationComplexes

variable {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
  (w : Valuation F Γ) (δ q : F → F) (u : Fin 4 → F)

def IsApproximateSquareBasis (t : F) : Prop := t ≠ 0 ∧ (∀ a b, w (a ^ 2 + t * b ^ 2) = max (w a ^ 2) (w t * w b ^ 2)) ∧
  ∀ g, ∃ a b, w (g - a ^ 2 - t * b ^ 2) ≤ w 2 * w g

structure QuadraticCorrectionBounds : Prop where
  bound : ∀ g, w (q g) ≤ w g ^ 2
  add : ∀ g h, w (q (g + h) - q g - q h - g * h - ((δ (g + h) - δ g - δ h) / 2) ^ 2) ≤
    w 2 * max (w g) (w h) ^ 2
  mul : ∀ g h, w (q (g * h) - g ^ 2 * q h - h ^ 2 * q g - ((δ (g * h) - g * δ h - h * δ g) / 2) ^ 2) ≤
    w 2 * (w g * w h) ^ 2

def logDeriv2 (g : F) : F := D g / g
def halfSymbol (g h : F) : F := symbol D δ g h / 2
def quadraticSymbol (g h : F) : F :=
  halfSymbol D δ g h ^ 2 + q g / g ^ 2 * logDeriv2 D h ^ 2 + q h / h ^ 2 * logDeriv2 D g ^ 2 + logDeriv2 D g * logDeriv2 D h
def size (g h : F) : Γ := max (w (halfSymbol D δ g h)) (max (w (logDeriv2 D g)) (w (logDeriv2 D h)))
def auxiliaryExpression : F := quadraticSymbol D δ q (-u 1 / u 3) (-u 2 / u 3)
def hAConditions : F := let b := (u 0 + u 1) / u 3; let U := -u 1 / u 3
  (b ^ 2 * quadraticSymbol D δ q U b + b * logDeriv2 D U * (logDeriv2 D b - logDeriv2 D U)) / (1 + b) ^ 2
def sumLogDerivRatios : F := logDeriv2 D (u 0 / u 1) + logDeriv2 D (u 2 / u 3)

structure NondegenerateSolution : Prop where
  eq : ∑ i, u i = 0
  ne : ∀ i, u i ≠ 0
  off : ∀ i j, i ≠ j → u i + u j ≠ 0
  exists_nondegenerate_index : ∃ i j, D (u i / u j) ≠ 0

def pp (i j : Fin 4) : Γ := w (u i * u j * logDeriv2 D (u i / u j) ^ 7) / n746359 w u ^ 2
def f670928 : Γ := Finset.univ.sup fun c : Fin 4 × Fin 4 => pp D w u c.1 c.2
def o153732 : Γ := max (pp D w u 0 1) (pp D w u 2 3)
def normalizedRankWeight : Γ := w ((∏ i, u i) * halfSymbol D δ (u 1 / u 3) (u 2 / u 3) ^ 7) / n746359 w u ^ 4
def scaledPairSumHalfSymbol : F := (u 0 + u 1) * halfSymbol D δ (u 1 / u 3) ((u 0 + u 1) / u 3) / (u 1 * u 3)
def LocalConfiguration : Prop := o153732 D w u < f670928 D w u ∧ w (u 0 + u 1) < w (u 1) ∧ w (u 0 + u 1) < w (u 3)
def symbolOrMinorSize : Γ := if LocalConfiguration D w u then w ((∏ i, u i) * scaledPairSumHalfSymbol D δ u ^ 7) * n746359 w u ^ 3
  else if w (u 0) = n746359 w u then normalizedRankWeight D w δ u else normalizedRankWeight D w δ (swapPairs3 u)
def localValuationBound : Γ := max (max ((f670928 D w u * o153732 D w u) ^ 7)
    (((w (u 0 + u 1) / n746359 w u) ^ 7 * f670928 D w u ^ 2 / pairMaxRatio w u ^ 5) ^ 7))
  (max ((pairMaxRatio w u * f670928 D w u) ^ 6 * symbolOrMinorSize D w δ u ^ 8) (symbolOrMinorSize D w δ u ^ 14))
def HasSubmaximalPairing : Prop := ∃ i, o153732 D w (permutePairing i u) < f670928 D w u
def pairingGrowth : Γ := if h : HasSubmaximalPairing D w u then localValuationBound D w δ (permutePairing h.choose u)
  else max (f670928 D w u) (Finset.univ.sup fun k => normalizedRankWeight D w δ (u ∘ Equiv.swap 0 k)) ^ 14

def IsAdmissibleAuxiliaryValue (E : F) : Prop := (LocalConfiguration D w u ∧ E = hAConditions D δ q u / u 0) ∨
    ((∀ i, ¬ LocalConfiguration D w (permutePairing i u)) ∧
  ((w (u 0) = n746359 w u ∧ E = auxiliaryExpression D δ q u / u 0) ∨ (w (u 0) < n746359 w u ∧ w (u 2) = n746359 w u ∧
      w (u 3) = n746359 w u ∧
    E = u 0 * auxiliaryExpression D δ q (u ∘ Equiv.swap 0 2) / u 2 ^ 2 + logDeriv2 D (u 1 / u 3) * sumLogDerivRatios D u / u 2)))
def nu2 (E : F) : Γ := w ((∏ i, u i) ^ 2 * E ^ 7 / u 0) ^ 7
def ActiveKeysBounded : Prop := ∀ (σ : Equiv.Perm (Fin 4)) E, IsAdmissibleAuxiliaryValue D w δ q (u ∘ σ) E →
    nu2 w (u ∘ σ) E < pairingGrowth D w δ u
def AllPairSumsBelowMax : Prop := ∀ i j, w (u i + u j) < n746359 w u

def base_proof : Set F := {g | (∃ i, g = u i) ∨ ∃ i j, g = u i + u j}
def comparisonList : List F := 2 :: List.ofFn u ++
  (List.finRange 4).flatMap (fun i => List.ofFn (fun j => u i + u j) ++ List.ofFn (fun j => logDeriv2 D (u i / u j)) ++
    (List.finRange 4).flatMap fun j => List.ofFn fun k => halfSymbol D δ (u i / u k) (u j / u k)) ++
  List.ofFn fun i => scaledPairSumHalfSymbol D δ (permutePairing i u)
def pairing_radical_bound : Set F := boundedLaurentProducts 400 (comparisonList D δ u)

def to_absolute_value_apply (k : Fin 4) : Γ := if h : ∃ c : Equiv.Perm (Fin 4) × F, c.1 0 = k ∧
    IsAdmissibleAuxiliaryValue D w δ q (u ∘ c.1) c.2
  then nu2 w (u ∘ h.choose.1) h.choose.2 else 0
def auxiliaryComparisonValues : List F := [hAConditions D δ q u, auxiliaryExpression D δ q u,
  u 0 * auxiliaryExpression D δ q (u ∘ Equiv.swap 0 2) / u 2 ^ 2 + logDeriv2 D (u 1 / u 3) * sumLogDerivRatios D u / u 2,
  u 0 * logDeriv2 D (u 0 / u 3) ^ 7 - u 1 * logDeriv2 D (u 1 / u 3) ^ 7]
def extendedComparisonSet : Set F := boundedLaurentProducts 400 (comparisonList D δ u ++
  (Finset.univ : Finset (Equiv.Perm (Fin 4))).toList.flatMap fun σ => auxiliaryComparisonValues D δ q (u ∘ σ))
def normalizedCoordOrder (i : Fin 4) : ℤ := secondaryOrder (w (u i)) - secondaryOrder (n746359 w u)

end ArithmeticCore.DiophantineExamples
