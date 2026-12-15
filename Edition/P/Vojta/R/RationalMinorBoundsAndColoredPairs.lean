/- Reading edition
Defines local determinant estimates, rational lattice colorings, bounds for differences of
equally colored vectors and discriminant bounds for generators of number fields.
-/

import P.AdditionalResults.U.UniformNumberFieldCountingBounds
import P.ExplicitBounds.M.MinimalVectorDefinitions
import P.ExplicitBounds.R.RationalPlacesProductFormula
import P.ExplicitBounds.I.IntegralCoordinateTransferDefinitions

section

noncomputable section
namespace ArithmeticCore.V.ArithmeticRigidity
open NumberField Module StatementData Polynomial Matrix
open Fintype (card)

def selectedColumnDet {Φ : Type} {s : ℕ} (μ : Φ → Fin s → ℚ) (I : Fin s → Φ) : ℚ := (Matrix.of fun a k => μ (I k) a).det

def PlacewiseDeterminantBound {Φ : Type} {s : ℕ} (f : Φ → ℚ) (μ : Φ → Fin s → ℚ) (V : ℝ) : Prop :=
  ∀ (a : InfinitePlace ℚ → Fin s → Φ) (b : FinitePlace ℚ → Fin s → Φ), (∀ w, selectedColumnDet μ (a w) ≠ 0) →
    (∀ w, selectedColumnDet μ (b w) ≠ 0) → ArithmeticCore.V.localHeightSum (selectedColumnDet μ) (fun I k => f (I k)) a b ≤ V

def PadicPairingBound {Φ : Type} {s : ℕ} (M : ℕ) (f : Φ → ℚ) (μ : Φ → Fin s → ℚ) (v : Fin s → ℚ) : Prop :=
  ∀ (φ : Φ) (q : ℕ), q.Prime → padicNorm q (v ⬝ᵥ μ φ) ≤ if q ∣ M ∨ padicNorm q (f φ) = 1 then 1 else q

def RationalLatticeMinorEstimate : Prop := ∀ (s : ℕ) (Φ : Type) [Fintype Φ] (ν : Φ → Fin s → ℚ) (V : ℝ),
  (∀ a, Pi.single a 1 ∈ Submodule.span ℤ (Set.range ν)) →
  (∀ b : Nat.Primes → Fin s → Φ, (∀ q, selectedColumnDet ν (b q) ≠ 0) → ∑ᶠ q,
      Real.log (ArithBounds.RationalHeights.ratPlaceAbs (some q) (selectedColumnDet ν (b q))) ≤ V) →
    ∃ (C : ℕ) (cl : (Fin s → ℤ) → Fin C), (C : ℝ) ≤ Real.exp V ∧
      ∀ y y', cl y = cl y' → ∀ φ, ∃ t : ℤ, (fun a => ((y a - y' a : ℤ) : ℚ)) ⬝ᵥ ν φ = t

def BoundedMonochromaticPair : Prop := ∀ (s : ℕ) (Φ : Type) [Fintype Φ] (f : Φ → ℚ) (μ : Φ → Fin s → ℚ) (V : ℝ) (M ρ C : ℕ)
  (classifyCoords : (Fin s → ℚ) → Fin C), (∀ φ, f φ ≠ 0) → 0 < M → PlacewiseDeterminantBound f μ V → C * M * Real.exp V < ρ ^ s →
    ∃ v v', v ≠ v' ∧ classifyCoords v = classifyCoords v' ∧ (∀ φ, |v ⬝ᵥ μ φ| ≤ s * ρ ∧ |v' ⬝ᵥ μ φ| ≤ s * ρ) ∧
        PadicPairingBound M f μ (v - v')

def SmallConjugateFieldGenerators : Prop := ∀ (n : ℕ) (K : Type) [Field K] [NumberField K] (σ : K →+* ℂ) (m : ℕ),
  finrank ℚ K = n + 1 → (∀ x, ArithBounds.FieldCounting.radicalIntegral m (σ x)) → ∃ α : (Fin (n + 1) → Fin (n + 1)) → K,
    IntermediateField.adjoin ℚ (Set.range α) = ⊤ ∧ ∀ π, α π = 0 ∨ ∃ z, ArithBounds.FieldCounting.MinimalConjugateVector m π z ∧
      ‖z‖ ≤ Real.exp ((2 * (n + 1) + ArithBounds.IntegralCoordinateTransfer.coordinateHeightFactor (n + 1) :
          ℕ) * (1 + Real.log |(discr K : ℝ)|)) ∧ z 0 = σ (α π)

def ColoredPairFromLocalMinorBounds : Prop := ArithBounds.RationalHeights.ArithmeticFoundations.RationalFinitePlaceEquivalence → ArithBounds.RationalHeights.RationalPlaces.rationalPlacesFacts → RationalLatticeMinorEstimate → BoundedMonochromaticPair

end ArithmeticCore.V.ArithmeticRigidity
