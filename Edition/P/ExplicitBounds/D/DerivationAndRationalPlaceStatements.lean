/- Reading edition
Defines height estimates, derivation expansion and compatibility statements, and the
correspondence between rational finite places and primes used in logarithmic sums.
-/

import P.ExplicitBounds.R.RationalPlaceAbsoluteValues
import P.ExplicitBounds.L.LogJacobianIntegralityStatements
import P.ExplicitBounds.L.LogJacobianSpecializationStatements

section

noncomputable section
namespace ArithBounds.RationalHeights.ArithmeticFoundations
open NumberField Module StatementData Filter MvPolynomial

def DegreeEstimates : Prop := (∀ (F : Type) [Field F] [NumberField F], ht (0 : F) = 0 ∧ ht (1 : F) = 0 ∧
    ∀ x y : F, 0 ≤ ht x ∧ ht (x + y) ≤ ht x + ht y + 1 ∧ ht (x * y) ≤ ht x + ht y ∧ ht (-x) = ht x ∧
    ht x⁻¹ = ht x) ∧
  ∀ q : ℚ, ∃ C : ℝ, ∀ (F : Type) [Field F] [NumberField F], ht (q : F) ≤ C

def DerivationBasisExpansion : Prop := ∀ (K : Type) [Field K] [CharZero K] (κ : IntermediateField ℚ K)
    (s : ℕ) (T : Fin s → K)
  (D : Fin s → Derivation ℚ K K), IsTranscendenceBasis κ T → ArithBounds.Verification.DualDerivationBasis κ D T →
    ∀ E : Derivation ℚ K K, (∀ x ∈ κ, E x = 0) → E = ∑ j, E (T j) • D j

def DerivationEmbeddingCompatibility : Prop := ∀ (K₀ K : Type) [Field K₀] [CharZero K₀] [Field K] [CharZero K]
    (j : K₀ →+* K)
  (integerShift : IntermediateField ℚ K₀) (κ : IntermediateField ℚ K) (s : ℕ) (T₀ : Fin s → K₀)
  (D₀ : Fin s → Derivation ℚ K₀ K₀)
  (D : Fin s → Derivation ℚ K K), IsTranscendenceBasis integerShift T₀ → (∀ x ∈ integerShift, j x ∈ κ) →
    ArithBounds.Verification.DualDerivationBasis integerShift D₀ T₀ → ArithBounds.Verification.DualDerivationBasis κ D
        (j ∘ T₀) → ∀ a x, j (D₀ a x) = D a (j x)

def RationalFinitePlaceEquivalence : Prop := ∃ e : FinitePlace ℚ ≃ Nat.Primes, ∀ w : FinitePlace ℚ,
  Ideal.absNorm w.maximalIdeal.asIdeal = (e w : ℕ) ∧ ∀ x : ℚ, w x = ratPlaceAbs (some (e w)) x

open Classical in
def RationalPlaceSumRepresentation : Prop := ∀ (B τ : Type) [Finite B] [Finite τ] (j : B → ℚ) (u : B → τ → ℚ),
  (∀ β k, u β k ≠ 0) → ∀ b : Option Nat.Primes → B, ∃ a b', ArithmeticCore.V.localHeightSum j u a b' = ∑ᶠ w,
    (Real.log (ratPlaceAbs w (j (b w))) - w.elim 0 fun q => if ∃ k,
        ratPlaceAbs w (u (b w) k) ≠ 1 then Real.log (q : ℕ) else 0)

def DerivationConsequencesOfUniqueness : Prop := ArithmeticCore.V.Verification.DerivationBasisExtensionality →
    DerivationBasisExpansion ∧ DerivationEmbeddingCompatibility
def PlaceSumOfPrimeEquivalence : Prop := RationalFinitePlaceEquivalence → RationalPlaceSumRepresentation

end ArithBounds.RationalHeights.ArithmeticFoundations
