/- Reading edition
Defines one proposition bundling basic facts such as scaling invariance of affine height
and of the place sum, positivity of heights, and positivity and monotonicity of successive
minima.
-/

import P.ExplicitBounds.L.LocalSchemesAndExteriorCoordinates
section

noncomputable section
namespace ArithBounds.SubspaceTheorem2
open ArithmeticCore ArithmeticCore.Roth2.Subspace2
open _root_.NumberField Matrix

def HeightBasicFacts : Prop :=
  (∀ (K : Type) [Field K] [NumberField K] (n : ℕ) (x : Fin n → K) (μ : K), μ ≠ 0 →
      absoluteLogProjectiveHeight (μ • x) = absoluteLogProjectiveHeight x) ∧
  (∀ (K : Type) [Field K] [NumberField K] (n R : ℕ) (L : Fin R → Fin n → K)
      (T : Finset (FinitePlace K)) (infiniteRowIndex : InfinitePlace K → Fin n → Fin R)
      (finiteRowIndex : FinitePlace K → Fin n → Fin R) (x : Fin n → K) (μ : K), μ ≠ 0 →
      lhs L T infiniteRowIndex finiteRowIndex (μ • x) = lhs L T infiniteRowIndex finiteRowIndex x) ∧
  (∀ (K : Type) [Field K] [NumberField K] (n : ℕ) (x : Fin n → K), x ≠ 0 →
      0 < relativeMultiplicativeHeight x ∧ 0 ≤ absoluteLogProjectiveHeight x) ∧
  (∀ (K : Type) [Field K] [NumberField K] (m n : ℕ) (x : Fin n → K) (e : Fin m ↪ Fin n),
      (fun i => x (e i)) ≠ 0 → absoluteLogProjectiveHeight (fun i => x (e i)) ≤ absoluteLogProjectiveHeight x) ∧
  (∀ (K : Type) [Field K] [NumberField K] (n : ℕ) (x : Fin n → K) (h : ℝ), x ≠ 0 →
      (∀ j, IsIntegral ℤ (x j)) → (∀ j, house (x j) ≤ Real.exp h) → absoluteLogProjectiveHeight x ≤ h) ∧
  (∀ (K : Type) [Field K] [NumberField K] (n R : ℕ) (L : Fin R → Fin n → K) (r : Fin R),
      L r ≠ 0 → absoluteLogProjectiveHeight (L r) ≤ formHeight2 (L r) ∧ formHeight2 (L r) ≤ listHeight2 L) ∧
  (∀ (K : Type) [Field K] [NumberField K] (n R : ℕ) (L : Fin R → Fin n → K)
      (T : Finset (FinitePlace K)), 0 ≤ Real.log |(discr K : ℝ)| ∧ 0 ≤ Real.log (placesNormProduct T) ∧
      0 ≤ listHeight2 L ∧ 1 ≤ subspaceHeightParameter L T) ∧
  (∀ (K : Type) [Field K] [NumberField K] (n R : ℕ) (L : Fin R → Fin n → K)
      (T : Finset (FinitePlace K)) (infiniteRowIndex : InfinitePlace K → Fin n → Fin R)
      (finiteRowIndex : FinitePlace K → Fin n → Fin R), PlacewiseLinearIndependent L T infiniteRowIndex finiteRowIndex →
      ∀ (a : FinitePlace K → Fin n → ℕ) (b : InfinitePlace K → Fin n → ℝ)
        (x : Fin n → Fin n → K) (lam : Fin n → ℝ), IsSuccessiveMinimaFamily (LocalFormMatrices.ofLinearForms
            L T infiniteRowIndex finiteRowIndex) a b x lam →
        (∀ k, 0 < lam k) ∧ Monotone lam)

end ArithBounds.SubspaceTheorem2
