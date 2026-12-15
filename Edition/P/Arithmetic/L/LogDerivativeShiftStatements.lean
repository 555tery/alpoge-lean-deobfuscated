/- Reading edition
Defines a predicate that ratios of logarithmic derivatives approximate differences of
constant shifts, and states propositions asserting existence of such shift vectors and
locating eighth roots of their ratio.
-/

import P.Arithmetic.R.ResidualEighthRootCloseness

noncomputable section
namespace ArithmeticCore.GaussNorm
open Classical ArithmeticCore.ValuationComplexes ArithmeticCore.PadicCubicGrowth

section
variable {K F : Type} [Field K] [Field F] [Algebra K F]

def la (D : Derivation K F F) (a : Fin 4 → F) (i j : Fin 4) : F := derivativeBracket D a i j / (a i * a j)

def logDerivShiftApprox (D : Derivation K F F) (a : Fin 4 → F) (hK6 : K) (exceptionRateNNReal : Fin 4 → K) (w : Valuation F Γ) : Prop :=
  ∀ i j, w (a i) = n746359 w a → w (a j) = n746359 w a →
    w (la D a i j / algebraMap K F hK6 - algebraMap K F (exceptionRateNNReal j - exceptionRateNNReal i)) < 1
end

def Statement2.CostBoundStatement : Prop := ∀ (K F : Type) [Field K] [Field F] [CharZero F] [Algebra K F] (D : Derivation K F F)
  (w : Valuation F Γ) (δ : F → F) (b : Fin 4 → F) (X : Γ), w 2 < 1 →
      ExistsOcticWithUniqueSingularRoot.NondegenerateSolution D b → ExistsOcticWithUniqueSingularRoot.e721402 w b < 1 →
  (ExistsOcticWithUniqueSingularRoot.e721402 w b * f670928 D w b) ^ 2 ≤ X →
      ExistsOcticWithUniqueSingularRoot.normalizedFirstMinor D w b * f670928 D w b ≤ X →
      ExistsOcticWithUniqueSingularRoot.chartBoundSup D w δ b < X →
  ExistsOcticWithUniqueSingularRoot.normalizedCubicMinor D w δ b 2 ^ 2 < X ∧
      ExistsOcticWithUniqueSingularRoot.normalizedFirstMinor D w b * f670928 D w b < X

def Statement2.NoSmallSelectedBlock : Prop := ∀ (K F : Type) [Field K] [Field F] [CharZero F] [Algebra K F] (D : Derivation K F F)
  (w : Valuation F Γ) (δ : F → F) (a : Fin 4 → F) (ζ : F) (X : Γ), w 2 < 1 → ζ ^ 8 = -1 →
      ExistsOcticWithUniqueSingularRoot.NondegenerateSolution D a →
  ExistsOcticWithUniqueSingularRoot.IsSelectionBound D w δ a ζ X → (∀ q, ¬ ExistsOcticWithUniqueSingularRoot.e721402 w
      (ExistsOcticWithUniqueSingularRoot.selectedColumn a ζ q) < 1) ∧ f670928 D w a ^ 2 ≤ X

def Statement2.BalancedCaseBound : Prop := ∀ (K F : Type) [Field K] [Field F] [CharZero F] [Algebra K F] (D : Derivation K F F)
  (w : Valuation F Γ) (δ : F → F) (a : Fin 4 → F) (ζ : F) (X : Γ), w 2 < 1 → ζ ^ 8 = -1 →
      ExistsOcticWithUniqueSingularRoot.NondegenerateSolution D a →
  ExistsOcticWithUniqueSingularRoot.IsSelectionBound D w δ a ζ X → (∀ i, w (a i) = n746359 w a) →
  ExistsOcticWithUniqueSingularRoot.normalizedCubicMinorSup D w δ a ≤ f670928 D w a ∧ f670928 D w a ^ 2 = X ∧
      w ((la D a 0 1 + la D a 2 3) ^ 2) ≤ w 2 * X

def Statement2.Good : Prop := ∀ (K F : Type) [Field K] [IsAlgClosed K] [CharZero K] [Field F] [Algebra K F]
  (D : Derivation K F F) (S : DirectionalValuationSystem 2 K F D) (G : Finset F), (0 : F) ∉ G → Nonempty S.Dir →
  ∃ d, ∀ g ∈ G, secondaryOrder (S.w d g) = 0

def Statement2.logDerivShiftExists : Prop := ∀ (K F : Type) [NormedField K] [IsUltrametricDist K] [IsAlgClosed K] [CharZero K]
  [Field F] [Algebra K F] (D : Derivation K F F) (S : DirectionalValuationSystem 2 K F D) (a : Fin 4 → F) (ζ : K) (X : Γ) (hK6 : K),
  ‖(2 : K)‖ = 1 / 2 → ζ ^ 8 = -1 → ExistsOcticWithUniqueSingularRoot.NondegenerateSolution D a →
      ExistsOcticWithUniqueSingularRoot.HasBalancedPairMaxima K a → isNormCompatible K S.projectedUnitValuation →
      Nonempty S.Dir →
  (∀ d, ExistsOcticWithUniqueSingularRoot.IsSelectionBound D (S.w d) (S.δ d) a (algebraMap K F ζ) X) →
      S.projectedUnitValuation (algebraMap K F hK6) ^ 2 = X →
  ∃ exceptionRateNNReal : Fin 4 → K, exceptionRateNNReal 3 = 0 ∧ exceptionRateNNReal 0 = exceptionRateNNReal 1 +
      exceptionRateNNReal 2 ∧ (∀ i, ‖exceptionRateNNReal i‖ ≤ 1) ∧
    logDerivShiftApprox D a hK6 exceptionRateNNReal S.projectedUnitValuation ∧
        ∀ d, logDerivShiftApprox D a hK6 exceptionRateNNReal (S.w d)

def Statement2.shiftEighthRootLocated : Prop := ∀ (K F : Type) [NormedField K] [IsUltrametricDist K] [IsAlgClosed K] [CharZero K]
  [Field F] [Algebra K F] (D : Derivation K F F) (S : DirectionalValuationSystem 2 K F D) (a : Fin 4 → F) (ζ : K) (X : Γ) (hK6 : K)
  (exceptionRateNNReal : Fin 4 → K), ‖(2 : K)‖ = 1 / 2 → ζ ^ 8 = -1 →
      ExistsOcticWithUniqueSingularRoot.NondegenerateSolution D a →
      ExistsOcticWithUniqueSingularRoot.HasBalancedPairMaxima K a → isNormCompatible K S.projectedUnitValuation →
  Nonempty S.Dir → (∀ d, ExistsOcticWithUniqueSingularRoot.IsSelectionBound D (S.w d) (S.δ d) a (algebraMap K F ζ) X) →
  S.projectedUnitValuation (algebraMap K F hK6) ^ 2 = X → exceptionRateNNReal 3 = 0 → exceptionRateNNReal 0 =
      exceptionRateNNReal 1 + exceptionRateNNReal 2 → (∀ i, ‖exceptionRateNNReal i‖ ≤ 1) →
  logDerivShiftApprox D a hK6 exceptionRateNNReal S.projectedUnitValuation → (∀ d,
      logDerivShiftApprox D a hK6 exceptionRateNNReal (S.w d)) →
  (∃ w ∈ gaussValuations K (a 1 / a 3), S.projectedUnitValuation.IsEquiv w) →
  ‖exceptionRateNNReal 1‖ = 1 ∧ (∀ i, S.projectedUnitValuation (a i) = n746359 S.projectedUnitValuation a) ∧
  (∀ i j, S.projectedUnitValuation (derivativeBracket D a i j / a 3 ^ 2) ≤ S.projectedUnitValuation (algebraMap K F (hK6 *
      exceptionRateNNReal 1))) ∧
  S.projectedUnitValuation (derivativeBracket D a 2 0 / (a 3 ^ 2 * algebraMap K F (hK6 * exceptionRateNNReal 1)) -
      a 0 / a 3 * (a 2 / a 3)) < 1 ∧
  ∀ v : K, v ^ 8 = exceptionRateNNReal 2 / exceptionRateNNReal 1 → ‖v‖ = 1 ∧ ‖v - 1‖ = 1 ∧
    S.projectedUnitValuation (a 2 / a 3 - 1 - algebraMap K F v * (1 + a 1 / a 3)) < 1 ∧
    S.projectedUnitValuation (a 0 / a 3 - a 1 / a 3 - algebraMap K F v * (1 + a 1 / a 3)) < 1

end ArithmeticCore.GaussNorm
