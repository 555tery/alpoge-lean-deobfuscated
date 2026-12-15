/- Reading edition
Formulates integral closure and valuation separation hypotheses for deriving divisorial
separation with control of logarithmic derivative determinants on smooth algebras.
-/

import P.GeometricBounds.D.DivisorialSectionBoundsAndSeparation

namespace ArithmeticCore.HeightTransfer2

open MilnorWood2 MilnorWood2.Cone MilnorWood2.CombinedExplicitBoundsForm

def SmoothLocalDomainsIntegrallyClosed : Prop := ∀ (B : Type) [CommRing B] [IsDomain B] [IsLocalRing B] [Algebra ℚ B]
  [Algebra.EssFiniteType ℚ B] [Algebra.FormallySmooth ℚ B], IsIntegrallyClosed B

def ValuationLocalizationSeparation : Prop := ∀ (K : Type) [Field K] (B : Subring K), IsNoetherianRing B → IsIntegrallyClosed B →
  IsFractionRing B K → ∀ x ∉ B, ∃ O : Subring K, B ≤ O ∧ (∀ y : K, y ∈ O ∨ y⁻¹ ∈ O) ∧
    (∀ y ∈ O, ∃ b ∈ B, ∃ s ∈ B, s ≠ 0 ∧ s⁻¹ ∈ O ∧ y = b * s⁻¹) ∧ x ∉ O

def DivisorialLogDetSeparation : Prop := ∀ (n : ℕ) (X : DifferentialField n) (A : Subalgebra ℚ X.K), A.FG → Algebra.FormallySmooth ℚ A →
  IsFractionRing A X.K → (∀ i, X.τ i ∈ A) → (∀ i, ∀ w ∈ A, X.D i w ∈ A) → ∀ φ ∉ A, ∃ O : ValuationSubring X.K,
    IsDivisorial2 n O ∧ (∀ w ∈ A, w ∈ O) ∧ φ ∉ O ∧ ∀ u, ((∀ l, O.valuation (u l) = 1) → placeVolumeSum X.D u ∈ O) ∧
      ∀ π, O.valuation π < 1 → π * placeVolumeSum X.D u ∈ O

def DivisorialValuationCriterion : Prop := SmoothLocalDomainsIntegrallyClosed → ValuationLocalizationSeparation →
    DivisorialVolumeFacts → DivisorialLogDetSeparation

end ArithmeticCore.HeightTransfer2
