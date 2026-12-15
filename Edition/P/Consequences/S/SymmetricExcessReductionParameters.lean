/- Reading edition
Defines explicit growth parameters, fixed and moving coordinate families, and reduction
statements connecting point selection and local estimates to bounds on symmetric excess.
-/

module
public import P.Consequences.R.RationalDistanceLineOrCircleReduction
public import P.Consequences.U.UniformCurvePointCountSpecifications

@[expose] public section

noncomputable section

namespace ArithmeticResults.HyperellipticHeights

open NumberField Module Real StatementData Height
open ArithmeticResults.QuadraticModelGenusFormula ArithmeticResults.Curves2 ArithmeticResults.ConjugateSquareBounds
    ArithmeticResults.RelativeHeightBounds ArithmeticCore.V.Vojta

def enlargedSize (B : ℕ) : ℕ := B + 10200

def auxiliaryThreshold (B : ℕ) : ℕ := 136 * (2 * enlargedSize B ^ 2 + 10)

def combinedCountingBound (R C : ℕ → ℕ → ℕ) (U : ℕ → ℕ) (B : ℕ) : ℕ :=
  coverCardinalityBound (enlargedSize B ^ 2) (R (enlargedSize B ^ 2) (auxiliaryThreshold B))
      (C (enlargedSize B ^ 2) (auxiliaryThreshold B) + 10) +
    2 * (2 * enlargedSize B) *
      (B + squareProductBound (2 * enlargedSize B) (U (4 * (4 * (2 * enlargedSize B) + 1) ^ 3))) + 1

def shiftedCountingBound (R C : ℕ → ℕ → ℕ) (U : ℕ → ℕ) (B : ℕ) : ℕ :=
  B + 2 + combinedCountingBound R C U (B + 2) + 1

def excessComplexity (M t : ℕ) : ℕ := (2 * M + 2) * (t + 1) + (2 * M ^ 2 + 3 * M + 2)

def countingBoundFromGrowth (G : ℕ → ℕ) : ℕ :=
  shiftedCountingBound (fun M t => G (excessComplexity M t) + M) (fun M t => G (excessComplexity M t) + 1)
    (fun c => G (c + 2)) (G 7)

def fixedCoordinates {K : Type} [Field K] {M : ℕ} (e e' : Fin M → K) :
    (Fin M ⊕ Fin M) ⊕ (Fin M × Fin M ⊕ Fin M × Fin M) → K :=
  Sum.elim (Sum.elim e e') (Sum.elim (fun p => e p.1 - e p.2) fun p => e' p.1 - e' p.2)

def movingCoordinates {K : Type} [Field K] {M : ℕ} (e : Fin M → K) (x : K) : Unit ⊕ Fin M → K :=
  Sum.elim (fun _ => x) fun a => x - e a

def ExistsPointWithCoordinateHeightEstimate : Prop :=
  ∀ (G : ℕ → ℕ) (g M : ℕ) (K : Type) [Field K] [NumberField K] (e e' : Fin M → K) (T : Set K),
    BoundedDegreeDenseHeightBound G → 2 * M ^ 2 + 3 * M + 2 ≤ g → finrank ℚ K ≤ g → (G g + M : ℕ) < T.encard →
      ∃ x ∈ T, (∀ a, x ≠ e a) ∧ CorrectedPlaceLogSumBound (fixedCoordinates e e') (movingCoordinates e x) (fun _ _ => 1)
        (1 / ((g : ℝ) + 1) * (∑ j, logHeight₁ (fixedCoordinates e e' j) +
          ∑ l, logHeight₁ (movingCoordinates e x l)) + (log |(discr K : ℝ)| / (g + 1) + G g))

def SymmetricExcessComparison : Prop :=
  ∀ (M : ℕ) (K : Type) [Field K] [NumberField K] (e e' : Fin M → K) (x : K) (E : ℝ), 0 < M →
    DistinctNonzeroRoots e → DistinctNonzeroRoots e' → (∀ a, x ≠ e a) →
      CorrectedPlaceLogSumBound (fixedCoordinates e e') (movingCoordinates e x) (fun _ _ => 1) E →
        finrank ℚ K * heightMinusMass e e' x ≤ E

def ParameterizedExcessEstimate : Prop :=
  ∀ (G : ℕ → ℕ) (M t : ℕ), 0 < M → BoundedDegreeDenseHeightBound G →
    QuantitativeSmallExcessSelection M 2 t (G (excessComplexity M t) + M) (G (excessComplexity M t) + 1)

def ExcessEstimateFromSelection : Prop := ExistsPointWithCoordinateHeightEstimate → SymmetricExcessComparison →
    ParameterizedExcessEstimate

def BoundFromGrowthAtSeven : Prop :=
  ExistsModelOfIrreducible → HyperellipticGenusFormula → ∀ G : ℕ → ℕ, UniformAffineZeroCountBound G → SexticGenusTwoPointBound (G 7)

end ArithmeticResults.HyperellipticHeights
