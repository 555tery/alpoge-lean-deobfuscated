/- Reading edition
Defines conditional statements governing maximal coordinates, common logarithmic
derivative values, and a dichotomy between orders zero or eight and local valuation bounds
with directional alternatives.
-/

import P.Arithmetic.Q.QuadrilateralProofDependencies

noncomputable section
namespace ArithmeticCore.QuadrilateralBound
open Classical ArithmeticCore.ValuationComplexes ArithmeticCore.PadicCubicGrowth ArithmeticCore.DiophantineExamples

def DirectionalMaxAndDerivativeBounds : Prop := ForallStepGraphs fun {_ _} _ _ _ {D} u {_} C => (∃ x,
    ¬ HasSubmaximalPairing D (C.S x).projectedUnitValuation u) →
  (∀ x d m i, (C.S x).w d (u m) < n746359 ((C.S x).w d) u → i ≠ m → (C.S x).w d (u i) = n746359 ((C.S x).w d) u) ∧
  ∃ L, L ≠ 0 ∧ secondaryOrder L = 0 ∧ ∀ x, (∀ i, (C.S x).projectedUnitValuation (u i) = n746359 (C.S x).projectedUnitValuation u) →
    (∀ i j, i ≠ j → (C.S x).projectedUnitValuation (logDeriv2 D (u i / u j)) = L) ∧
        (C.S x).projectedUnitValuation (sumLogDerivRatios D u) ≤ (C.S x).projectedUnitValuation 2 * L ∧
    ∀ d i j k, i ≠ j → i ≠ k → j ≠ k →
      (C.S x).projectedUnitValuation (quadraticSymbol D ((C.S x).δ d) (C.q x d) (-u i / u k) (-u j / u k)) < L ^ 2
def OrderEightOrDirectionalBounds : Prop := ForallNondegenerateSolutions fun {K F} _ _ _ D u =>
    IsCurveFunctionField K F → AtNormalizedPlaces K u (fun _ e => e = 0 ∨ 7 ≤ e) → ∀ k : K,
  ∃ T₀ : Set F, T₀.Finite ∧
  ∀ B T (C : SquareStepGraph D B T) L Θ, fourthPowerBaseSet D u ⊆ B → (∀ δ q, fourthPowerComparisonSet D δ u ⊆ T δ q ∧ T₀ ⊆ T δ q) →
    (∀ x, UniformValuationHypotheses u (C.S x) L Θ ∧ SeventhPowerBound u (C.S x) L Θ) →
    (∃ x d v, agreesWithPlaceOn (C.S x) (C.q x d) (T ((C.S x).δ d) (C.q x d)) d v ∧ v (u 0) < n746359 v u ∧
      (v (u 2) = v (u 3) → v (logDeriv2 D (u 2 / u 3) - algebraMap K F k) < 1)) →
    (∀ x d v, agreesWithPlaceOn (C.S x) (C.q x d) (T ((C.S x).δ d) (C.q x d)) d v → ∀ i, normalizedCoordOrder v u i = 0 ∨
        normalizedCoordOrder v u i = 8) ∨
      ∀ x, UniformFourthPowerBound u (C.S x) Θ ∧ ∀ d, (∃ e', C.Edge ⟨x, d⟩ e') ∨ OrderEightDirectionBound u (C.S x) Θ d
def DirectionalBoundsFromTwoInputs : Prop := degreeBounded → EmptyIndexAndAuxiliaryBounds → DirectionalMaxAndDerivativeBounds
def OrderDichotomyFromLocalInput : Prop := DirectionalOrderEstimates → OrderEightOrDirectionalBounds

end ArithmeticCore.QuadrilateralBound
