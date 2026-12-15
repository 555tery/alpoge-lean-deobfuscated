/- Reading edition
Formulates positivity and height estimates, specifies frames relating zero-sum tuples to
proximity, and defines numerical bounds involving the number of coordinate pairs.
-/

module
public import P.Roth.S.SubspaceAndRadicalBoundStatements

@[expose] public section

noncomputable section
namespace ArithmeticCore.Roth2.Subspace2
open NumberField

def lhsLogProximityIdentity : Prop :=
  ∀ (K : Type) [Field K] [NumberField K] (n R : ℕ) (L : Fin R → Fin n → K) (T : Finset (FinitePlace K))
    (fI2 : InfinitePlace K → Fin n → Fin R) (fF2 : FinitePlace K → Fin n → Fin R) (x : Fin n → K), x ≠ 0 →
    (∀ w i, L (fI2 w i) ⬝ᵥ x ≠ 0) → (∀ v ∈ T, ∀ i, L (fF2 v i) ⬝ᵥ x ≠ 0) →
      0 < lhs L T fI2 fF2 x ∧
        Real.log (lhs L T fI2 fF2 x) = -((Module.finrank ℚ K : ℝ) * frameProximitySum L T fI2 fF2 x)

def relativeHeightPositive : Prop :=
  ∀ (K : Type) [Field K] [NumberField K] (n : ℕ) (x : Fin n → K), x ≠ 0 → 0 < relativeLogHeight2 x

def listHeightAndLogBounds : Prop :=
  ∀ (K : Type) [Field K] [NumberField K] (n R : ℕ) (L : Fin R → Fin n → K) (T : Finset (FinitePlace K)),
    0 ≤ listHeight2 L ∧ 0 ≤ Real.log |(discr K : ℝ)| ∧ 0 ≤ Real.log (placesNormProduct T) ∧ ∀ r, affineHeight2 (L r) ≤ listHeight2 L

def zeroSumFrameProximityBound : Prop :=
  ∀ (K : Type) [Field K] [NumberField K] (n : ℕ), 2 ≤ n → ∀ x : Fin (n + 1) → K, ∑ i, x i = 0 →
    NoVanishingSubsum x → ∃ (T : Finset (FinitePlace K)) (fI2 : InfinitePlace K → Fin n → Fin (n + 1))
      (fF2 : FinitePlace K → Fin n → Fin (n + 1)), PlacewiseLinearIndependent (sumAndCoordinateForms n) T fI2 fF2 ∧
      Real.log (placesNormProduct T) / (Module.finrank ℚ K : ℝ) = logRadical2 x ∧
      ((n : ℝ) + 1) * affineHeight2 x - n * Real.log n ≤ frameProximitySum (sumAndCoordinateForms n) T fI2 fF2 (fun j : Fin n => x j.succ)

def zeroSumTailHeightBounds : Prop :=
  ∀ (K : Type) [Field K] [NumberField K] (n : ℕ), 1 ≤ n → ∀ x : Fin (n + 1) → K, ∑ i, x i = 0 →
    NoVanishingSubsum x →
      affineHeight2 (fun j : Fin n => x j.succ) ≤ affineHeight2 x ∧ affineHeight2 x ≤ affineHeight2 (fun j : Fin n => x j.succ) + Real.log n

def sumCoordinateFormsDiscriminantIdentity : Prop :=
  ∀ (K : Type) [Field K] [NumberField K] (n : ℕ), hhNonneg2 (sumAndCoordinateForms (K := K) n) = 1 + Real.log |(discr K : ℝ)|

def pairCountMaxBound (A : ℕ → ℕ → ℕ → ℕ → ℕ) (n R d t : ℕ) : ℕ :=
  max (A n R d (2 * t + 1)) (2 * (t + 1) * n.choose 2 + 1)

def kappa40_2 (A : ℕ → ℕ → ℕ → ℕ) (n d t : ℕ) : ℕ :=
  A n d ((t + 1) * (n.choose 2 + 1)) + 2 * n * n

end ArithmeticCore.Roth2.Subspace2
