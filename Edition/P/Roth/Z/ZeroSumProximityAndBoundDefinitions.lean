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
    (archIndex : InfinitePlace K → Fin n → Fin R) (finiteIndex3 : FinitePlace K → Fin n → Fin R) (x : Fin n → K), x ≠ 0 →
    (∀ w i, L (archIndex w i) ⬝ᵥ x ≠ 0) → (∀ v ∈ T, ∀ i, L (finiteIndex3 v i) ⬝ᵥ x ≠ 0) →
      0 < lhs L T archIndex finiteIndex3 x ∧
        Real.log (lhs L T archIndex finiteIndex3 x) = -((Module.finrank ℚ K : ℝ) * frameProximitySum L T archIndex finiteIndex3 x)

def relativeHeightPositive : Prop :=
  ∀ (K : Type) [Field K] [NumberField K] (n : ℕ) (x : Fin n → K), x ≠ 0 → 0 < relativeMultiplicativeHeight x

def listHeightAndLogBounds : Prop :=
  ∀ (K : Type) [Field K] [NumberField K] (n R : ℕ) (L : Fin R → Fin n → K) (T : Finset (FinitePlace K)),
    0 ≤ listHeight2 L ∧ 0 ≤ Real.log |(discr K : ℝ)| ∧ 0 ≤ Real.log (placesNormProduct T) ∧ ∀ r, absoluteLogProjectiveHeight (L r) ≤ listHeight2 L

def zeroSumFrameProximityBound : Prop :=
  ∀ (K : Type) [Field K] [NumberField K] (n : ℕ), 2 ≤ n → ∀ x : Fin (n + 1) → K, ∑ i, x i = 0 →
    NoVanishingSubsum x → ∃ (T : Finset (FinitePlace K)) (archIndex : InfinitePlace K → Fin n → Fin (n + 1))
      (finiteIndex3 : FinitePlace K → Fin n → Fin (n + 1)), PlacewiseLinearIndependent (sumAndCoordinateForms n) T archIndex finiteIndex3 ∧
      Real.log (placesNormProduct T) / (Module.finrank ℚ K : ℝ) = logRadical2 x ∧
      ((n : ℝ) + 1) * absoluteLogProjectiveHeight x - n * Real.log n ≤ frameProximitySum (sumAndCoordinateForms n) T archIndex finiteIndex3 (fun j : Fin n => x j.succ)

def zeroSumTailHeightBounds : Prop :=
  ∀ (K : Type) [Field K] [NumberField K] (n : ℕ), 1 ≤ n → ∀ x : Fin (n + 1) → K, ∑ i, x i = 0 →
    NoVanishingSubsum x →
      absoluteLogProjectiveHeight (fun j : Fin n => x j.succ) ≤ absoluteLogProjectiveHeight x ∧ absoluteLogProjectiveHeight x ≤ absoluteLogProjectiveHeight (fun j : Fin n => x j.succ) + Real.log n

def sumCoordinateFormsDiscriminantIdentity : Prop :=
  ∀ (K : Type) [Field K] [NumberField K] (n : ℕ), hhNonneg2 (sumAndCoordinateForms (K := K) n) = 1 + Real.log |(discr K : ℝ)|

def pairCountMaxBound (A : ℕ → ℕ → ℕ → ℕ → ℕ) (n R d t : ℕ) : ℕ :=
  max (A n R d (2 * t + 1)) (2 * (t + 1) * n.choose 2 + 1)

def kappa40_2 (A : ℕ → ℕ → ℕ → ℕ) (n d t : ℕ) : ℕ :=
  A n d ((t + 1) * (n.choose 2 + 1)) + 2 * n * n

end ArithmeticCore.Roth2.Subspace2
