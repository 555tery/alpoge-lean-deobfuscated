/- Reading edition
Defines coordinate permutations, differential expressions, admissibility conditions and
valuation bounds used to select pairings of four coordinates satisfying an eighth-power
equation.
-/

import P.Arithmetic.S.SeventhPowerDifferentialInvariants
import P.Arithmetic.D.DerivationAtlasStructures

noncomputable section
namespace ArithmeticCore.ExistsOcticWithUniqueSingularRoot
open Classical ArithmeticCore.ValuationComplexes

variable {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)

structure NondegenerateSolution (a : Fin 4 → F) : Prop where
  eq : a 0 ^ 8 + a 3 ^ 8 = a 1 ^ 8 + a 2 ^ 8
  ne : ∀ i, a i ≠ 0
  off : a 0 ^ 8 ≠ a 1 ^ 8 ∧ a 0 ^ 8 ≠ a 2 ^ 8 ∧ a 0 ^ 8 + a 3 ^ 8 ≠ 0
  exists_nondegenerate_index : ∀ i j, i ≠ j → derivativeBracket D a i j ≠ 0

def reorderCoordinates (ζ : F) (i : Fin 3) (a : Fin 4 → F) : Fin 4 → F :=
  ![a, ![a 0, a 2, a 1, a 3], ![a 0, ζ * a 3, a 2, ζ * a 1]] i
def homogeneous_vanish_of_generic (s : Bool) (a : Fin 4 → F) : Fin 4 → F := if s then swapPairs3 a else a
def kleinFourPermute (k : Fin 4) (a : Fin 4 → F) : Fin 4 → F :=
  ![a, ![a 1, a 0, a 3, a 2], swapPairs3 a, ![a 3, a 2, a 1, a 0]] k
def octicDifference (a : Fin 4 → F) : F := a 0 ^ 8 - a 1 ^ 8
def lam (a : Fin 4 → F) : F := derivativeBracket D a 3 1 / (a 1 * a 3)
def scaledLambdaSquare (a : Fin 4 → F) : F := lam D a ^ 2 * octicDifference a / (2 * a 1 ^ 4 * a 3 ^ 4)

variable (w : Valuation F Γ) (δ : F → F) (a : Fin 4 → F)
def m768693 (k : Fin 4) : F := 4 * deletedRowDerivativeMinor D a (δ ∘ a) k
def weightedSymbol : F := octicDifference a * lam D a * symbol D δ (octicDifference a / a 3 ^ 8) (a 1 / a 3) / (2 * a 1 ^ 4 * a 3 ^ 4)
def firstChartExpression : F := (m768693 D δ a 0 ^ 2 + a 1 * a 2 * derivativeBracket D a 1 3 * derivativeBracket D a 2 3) / a 0 ^ 7
def secondChartExpression : F := (a 0 ^ 7 * m768693 D δ a 2 ^ 2 +
  derivativeBracket D a 1 3 * (a 2 ^ 8 * a 3 * derivativeBracket D a 0 1 + octicDifference a * a 0 *
      derivativeBracket D a 1 3)) / a 2 ^ 14

def e721402 : Γ := max (w (a 0)) (w (a 1)) / n746359 w a
def o097893 : Γ := w (octicDifference a) / n746359 w a ^ 8
def normalizedFirstMinor : Γ := w (derivativeBracket D a 0 1) / n746359 w a ^ 2
def normalizedCubicMinor (k : Fin 4) : Γ := w (m768693 D δ a k) / n746359 w a ^ 3
def normalizedCubicMinorSup : Γ := Finset.univ.sup (normalizedCubicMinor D w δ a)
def IsAdmissibleBlock : Prop := if e721402 w a < 1 then normalizedFirstMinor D w a < e721402 w a * f670928 D w a ∧
    normalizedCubicMinor D w δ a 2 < e721402 w a * f670928 D w a
  else e721402 w (swapPairs3 a) = 1 ∧ o097893 w a < 1 ∧ o153732 D w a < f670928 D w a ∧ normalizedCubicMinorSup D w δ a < f670928 D w a
def p531163 : Γ := f670928 D w a ^ 4 * o097893 w a ^ 2 / (e721402 w a ^ 4 * max (o097893 w a) (w 4 * e721402 w a ^ 8))
def primaryBoundSquared : Γ := max (max ((o153732 D w a * f670928 D w a) ^ 2) (p531163 D w a))
  (if o097893 w a < e721402 w a ^ 8 then w (weightedSymbol D δ a) ^ 2 else 0)
def chartBound5 : Γ := n746359 w a * if w (a 0) = n746359 w a then w (firstChartExpression D δ a)
  else if w (a 2) = n746359 w a then w (secondChartExpression D δ a) else w (secondChartExpression D δ ![a 0, a 2, a 1, a 3])
def chartBoundSup : Γ := Finset.univ.sup fun k => chartBound5 D w δ (kleinFourPermute k a)
def secondaryBound : Γ := if primaryBoundSquared D w δ a ≤ (w 2 * (e721402 w a *
    f670928 D w a) ^ 2) ^ 2 then o153732 D w a * f670928 D w a
  else chartBoundSup D w δ a
def pairNormalizedMinorBound : Γ := f670928 D w a / pairMaxRatio w a
def LocalConfiguration : Prop := o097893 w a < w 4 * pairMaxRatio w a ^ 8
def AdmissiblePairBounds (X : Γ) : Prop := ∃ s, IsAdmissibleBlock D w δ (homogeneous_vanish_of_generic s a) ∧
    primaryBoundSquared D w δ (homogeneous_vanish_of_generic s a) = X ^ 2 ∧
  secondaryBound D w δ (homogeneous_vanish_of_generic s a) ≤ w 2 * X
def ValuationAdmissibility (X : Γ) : Prop := AdmissiblePairBounds D w δ a X ∧ (o097893 w a = pairMaxRatio w a ^ 8 ∨
    w (weightedSymbol D δ a) = X)

variable (ζ : F)
def selectedColumn (q : Fin 3 × Bool) : Fin 4 → F := homogeneous_vanish_of_generic q.2 (reorderCoordinates ζ q.1 a)
def selectedPrimaryBoundSquared : Γ := if h : ∃ q, IsAdmissibleBlock D w δ
    (selectedColumn a ζ q) then primaryBoundSquared D w δ (selectedColumn a ζ h.choose)
  else if h : ∃ q, e721402 w (selectedColumn a ζ q) < 1 then
    max (normalizedFirstMinor D w (selectedColumn a ζ h.choose) * f670928 D w a) (normalizedCubicMinor D w δ
        (selectedColumn a ζ h.choose) 2 ^ 2) ^ 2
  else max (f670928 D w a) (normalizedCubicMinorSup D w δ a) ^ 4
def selectedSecondaryBound : Γ := if h : ∃ q, IsAdmissibleBlock D w δ (selectedColumn a ζ q) then secondaryBound D w δ
    (selectedColumn a ζ h.choose)
  else if h : ∃ q, e721402 w (selectedColumn a ζ q) < 1 then chartBoundSup D w δ (selectedColumn a ζ h.choose) else chartBoundSup D w δ a
def IsSelectionBound (X : Γ) : Prop := (¬ ∃ q, IsAdmissibleBlock D w δ (selectedColumn a ζ q)) ∧
    selectedPrimaryBoundSquared D w δ a ζ = X ^ 2 ∧ selectedSecondaryBound D w δ a ζ ≤ w 2 * X

def base_proof : Set F := {g | ∃ i j, g = a i ∨ g = a i ^ 8 + a j ^ 8 ∨ g = a i ^ 8 - a j ^ 8 ∨ g = derivativeBracket D a i j}
def comparisonList : List F := 2 :: List.ofFn a ++ (List.finRange 4).flatMap (fun i => List.ofFn (derivativeBracket D a i)) ++
  (List.finRange 3).flatMap fun i => (List.finRange 4).flatMap fun k =>
    let b := kleinFourPermute k (reorderCoordinates ζ i a)
    [octicDifference b, weightedSymbol D δ b, firstChartExpression D δ b, secondChartExpression D δ b,
        secondChartExpression D δ ![b 0, b 2, b 1, b 3]] ++ List.ofFn (m768693 D δ b)
def pairing_radical_bound : Set F := boundedLaurentProducts 200 (comparisonList D δ a ζ)

end ArithmeticCore.ExistsOcticWithUniqueSingularRoot
