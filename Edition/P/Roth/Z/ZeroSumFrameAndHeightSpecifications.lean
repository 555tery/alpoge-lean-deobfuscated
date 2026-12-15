/- Reading edition
Defines logarithmic proximity identities, height bounds and frame requirements for
zero-sum tuples without vanishing proper subsums, together with two transformations of
numerical bounds.
-/

import P.Roth.Q.QuantitativeSubspaceAndRadicalStatements

section

noncomputable section
namespace ArithmeticCore.Roth2.Subspace2
open NumberField

def lhsLogProximityIdentity : Prop :=
  ∀ (K : Type) [Field K] [NumberField K] (n R : ℕ) (L : Fin R → Fin n → K) (T : Finset (FinitePlace K))
    (matrixIndex2 : InfinitePlace K → Fin n → Fin R) (hSmulFixed5 : FinitePlace K → Fin n → Fin R) (x : Fin n → K), x ≠ 0 →
    (∀ w i, L (matrixIndex2 w i) ⬝ᵥ x ≠ 0) → (∀ v ∈ T, ∀ i, L (hSmulFixed5 v i) ⬝ᵥ x ≠ 0) →
      0 < lhs L T matrixIndex2 hSmulFixed5 x ∧
        Real.log (lhs L T matrixIndex2 hSmulFixed5 x) = -((Module.finrank ℚ K : ℝ) * frameProximitySum L T matrixIndex2 hSmulFixed5 x)

def relativeHeightPositive : Prop :=
  ∀ (K : Type) [Field K] [NumberField K] (n : ℕ) (x : Fin n → K), x ≠ 0 → 0 < relativeMultiplicativeHeight x

def listHeightAndLogBounds : Prop :=
  ∀ (K : Type) [Field K] [NumberField K] (n R : ℕ) (L : Fin R → Fin n → K) (T : Finset (FinitePlace K)),
    0 ≤ listHeight2 L ∧ 0 ≤ Real.log |(discr K : ℝ)| ∧ 0 ≤ Real.log (placesNormProduct T) ∧
        ∀ r, absoluteLogProjectiveHeight (L r) ≤ listHeight2 L

def zeroSumFrameProximityBound : Prop :=
  ∀ (K : Type) [Field K] [NumberField K] (n : ℕ), 2 ≤ n → ∀ x : Fin (n + 1) → K, ∑ i, x i = 0 →
    NoVanishingSubsum x → ∃ (T : Finset (FinitePlace K)) (matrixIndex2 : InfinitePlace K → Fin n → Fin (n + 1))
      (hSmulFixed5 : FinitePlace K → Fin n → Fin (n + 1)), PlacewiseLinearIndependent (sumAndCoordinateForms
          n) T matrixIndex2 hSmulFixed5 ∧
      Real.log (placesNormProduct T) / (Module.finrank ℚ K : ℝ) = logRadical2 x ∧
      ((n : ℝ) + 1) * absoluteLogProjectiveHeight x - n * Real.log n ≤ frameProximitySum
          (sumAndCoordinateForms n) T matrixIndex2 hSmulFixed5 (fun j : Fin n => x j.succ)

def zeroSumTailHeightBounds : Prop :=
  ∀ (K : Type) [Field K] [NumberField K] (n : ℕ), 1 ≤ n → ∀ x : Fin (n + 1) → K, ∑ i, x i = 0 →
    NoVanishingSubsum x →
      absoluteLogProjectiveHeight (fun j : Fin n => x j.succ) ≤ absoluteLogProjectiveHeight x ∧
          absoluteLogProjectiveHeight x ≤ absoluteLogProjectiveHeight (fun j : Fin n => x j.succ) + Real.log n

def sumCoordinateFormsDiscriminantIdentity : Prop :=
  ∀ (K : Type) [Field K] [NumberField K] (n : ℕ), hhNonneg2 (sumAndCoordinateForms (K := K) n) = 1 + Real.log |(discr K : ℝ)|

def pairCountMaxBound (A : ℕ → ℕ → ℕ → ℕ → ℕ) (n R d t : ℕ) : ℕ :=
  max (A n R d (2 * t + 1)) (2 * (t + 1) * n.choose 2 + 1)

def importedKappa40 (A : ℕ → ℕ → ℕ → ℕ) (n d t : ℕ) : ℕ :=
  A n d ((t + 1) * (n.choose 2 + 1)) + 2 * n * n

end ArithmeticCore.Roth2.Subspace2
