/- Reading edition
Specifies how independent frames can bound point height using proximity and truncated
counting sums for forms in general position, and defines the resulting constant.
-/

module
public import P.Roth.Z.ZeroSumProximityAndBoundDefinitions

@[expose] public section

noncomputable section
namespace ArithmeticCore.Roth2.Subspace2
open NumberField

def TruncatedCountingSumNonneg : Prop :=
  ∀ (K : Type) [Field K] [NumberField K] (n q : ℕ) (L : Fin q → Fin n → K) (x : Fin n → K), 0 ≤ truncatedCountingSum L x

def GeneralPositionFormsNonzero : Prop :=
  ∀ (K : Type) [Field K] [NumberField K] (n q : ℕ) (L : Fin q → Fin n → K), 1 ≤ n → n ≤ q → FormsInGeneralPosition L →
    ∀ j, L j ≠ 0

def GeneralPositionFrameInequality (C : ℕ → ℕ → ℕ) : Prop :=
  ∀ (K : Type) [Field K] [NumberField K] (n q : ℕ) (L : Fin q → Fin n → K), 1 ≤ n → n < q → FormsInGeneralPosition L →
    ∀ x : Fin n → K, x ≠ 0 → (∀ j, L j ⬝ᵥ x ≠ 0) →
    ∃ (T : Finset (FinitePlace K)) (archIndex : InfinitePlace K → Fin n → Fin q) (finiteIndex3 : FinitePlace K → Fin n → Fin q),
      PlacewiseLinearIndependent L T archIndex finiteIndex3 ∧
      (q : ℝ) * absoluteLogProjectiveHeight x ≤ frameProximitySum L T archIndex finiteIndex3 x + truncatedCountingSum L x -
        (n.choose 2 : ℝ) * (Real.log (placesNormProduct T) / (Module.finrank ℚ K : ℝ)) + C n q * hhNonneg2 L

def truncatedCountingBoundConstant (A : ℕ → ℕ → ℕ → ℕ → ℕ) (C : ℕ → ℕ → ℕ) (n q d t : ℕ) : ℕ :=
  max (A n q d (2 * t + 1)) (2 * (t + 1) * C n q + 1)

end ArithmeticCore.Roth2.Subspace2
