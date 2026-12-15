/- Reading edition
Defines residue class counting estimates, unimodal summation bounds, periodic averaging
identities, prime power densities, and a divisor sum factorization used in conductor
counting.
-/

module
public import P.Consequences.C.ConductorCountingStatementsAndTateModels

@[expose] public section

namespace ArithmeticResults.ConductorCount2

open ArithmeticResults.DiscriminantCounting MeasureTheory

def VerticalResidueCountBound : Prop :=
  ∀ σ : ℤ, (σ = 1 ∨ σ = -1) → ∀ V : ℝ, 0 ≤ V → ∀ m : ℕ, 1 ≤ m → ∀ A b : ℤ,
    |(({B : ℤ | B ≡ b [ZMOD m] ∧ 0 < σ * discriminantForm A B ∧
        ((σ * discriminantForm A B : ℤ) : ℝ) ≤ V}.ncard : ℕ) : ℝ) - verticalSliceLength σ V A / m| ≤ 2

def SignedSliceBoundsAndUnimodality : Prop :=
  ∀ σ : ℤ, (σ = 1 ∨ σ = -1) → ∀ V : ℝ, 0 ≤ V →
    (∀ a : ℝ, 0 ≤ verticalSliceLength σ V a ∧ verticalSliceLength σ V a ≤ V ^ ((1 : ℝ) / 2)) ∧
    ∃ c : ℝ, MonotoneOn (verticalSliceLength σ V) (Set.Iic c) ∧ AntitoneOn (verticalSliceLength σ V) (Set.Ici c)

def UnimodalResidueSumBound : Prop :=
  ∀ (g : ℝ → ℝ) (M c : ℝ), (∀ x, 0 ≤ g x ∧ g x ≤ M) → MonotoneOn g (Set.Iic c) →
    AntitoneOn g (Set.Ici c) → ∀ m : ℕ, 1 ≤ m → ∀ a l r : ℤ,
      |∑ A ∈ Finset.Icc l r with A ≡ a [ZMOD m], g A - (∑ A ∈ Finset.Icc l r, g A) / m| ≤ 4 * M

def SignedRegionResidueCount : Prop :=
  ∀ σ : ℤ, (σ = 1 ∨ σ = -1) → ∀ V Z : ℝ, 1 ≤ V → V ≤ Z → ∀ m : ℕ, 1 ≤ m → ∀ a b : ℤ,
    |(({q : ℤ × ℤ | q ∈ truncatedDiscriminantLattice σ V Z ∧ q.1 ≡ a [ZMOD m] ∧ q.2 ≡ b [ZMOD m]}.ncard : ℕ) :
        ℝ) - unitDiscriminantVolume σ * V ^ ((5 : ℝ) / 6) / (m : ℝ) ^ 2| ≤
      8 * (Z ^ ((1 : ℝ) / 3) + V ^ ((1 : ℝ) / 2) + V * Z ^ (-(1 : ℝ) / 6))

def SignedCountFromSliceEstimates : Prop :=
  VerticalResidueCountBound → SignedSliceBoundsAndUnimodality → UnimodalResidueSumBound → SliceSumVolumeBound →
      DiscriminantVolumeScaling → DiscriminantVolumeTailBound →
    TruncatedLatticeFiniteness → SignedRegionResidueCount

def UnsignedRegionResidueCount : Prop :=
  ∀ V Z : ℝ, 0 < V → V ≤ Z → 1 ≤ Z → ∀ m : ℕ, 1 ≤ m → ∀ a b : ℤ, ∀ S : Finset (ℤ × ℤ),
    (∀ q : ℤ × ℤ, q ∈ S ↔ discriminantForm q.1 q.2 ≠ 0 ∧ ((|discriminantForm q.1 q.2| : ℤ) : ℝ) ≤ V ∧
      ((|q.1| ^ 3 : ℤ) : ℝ) ≤ Z ∧ q.1 ≡ a [ZMOD m] ∧ q.2 ≡ b [ZMOD m]) →
    |(S.card : ℝ) - archimedeanVolumeFactor * V ^ ((5 : ℝ) / 6) / (m : ℝ) ^ 2| ≤
      16 * (Z ^ ((1 : ℝ) / 3) + V ^ ((1 : ℝ) / 2) + V * Z ^ (-(1 : ℝ) / 6))

def UnsignedCountFromSignedCounts : Prop := SignedRegionResidueCount → DiscriminantVolumeScaling → UnsignedRegionResidueCount

def PeriodicRectangleSum : Prop :=
  ∀ (m k l : ℕ) (φ : ℤ → ℤ → ℝ), IsPeriodicMod m φ →
    ∑ a ∈ Finset.range (m * k), ∑ b ∈ Finset.range (m * l), φ a b =
      k * l * ∑ a ∈ Finset.range m, ∑ b ∈ Finset.range m, φ a b

def CoprimeAverageMultiplicativity : Prop :=
  ∀ (m n : ℕ) (φ ψ : ℤ → ℤ → ℝ), 1 ≤ m → 1 ≤ n → m.Coprime n → IsPeriodicMod m φ →
    IsPeriodicMod n ψ →
    residuePairAverage (m * n) (fun A B => φ A B * ψ A B) = residuePairAverage m φ * residuePairAverage n ψ

def UnitADiscriminantDensity : Prop :=
  ∀ p : ℕ, p.Prime → 5 ≤ p → ∀ n M : ℕ, 1 ≤ n → n ≤ M →
    residuePairAverage (p ^ M) (fun A B => realIndicator (HasUnitAAndDiscriminantDivisibility p n A B)) =
      (1 - 1 / (p : ℝ)) / (p : ℝ) ^ n

def UnitADensityFromPeriodicSums : Prop := PeriodicRectangleSum → UnitADiscriminantDensity

def CoefficientDivisibilityDensity : Prop :=
  ∀ p : ℕ, 1 ≤ p → ∀ i j M : ℕ, i ≤ M → j ≤ M →
    residuePairAverage (p ^ M) (fun A B => realIndicator (HasCoefficientDivisibility p i j A B)) = 1 / (p : ℝ) ^ (i + j)

def ScaledUnitADiscriminantDensity : Prop :=
  ∀ p : ℕ, p.Prime → 5 ≤ p → ∀ n M : ℕ, 1 ≤ n → n + 6 ≤ M →
    residuePairAverage (p ^ M) (fun A B => realIndicator (HasScaledDiscriminantDivisibility p n A B)) =
      (1 - 1 / (p : ℝ)) / (p : ℝ) ^ (n + 5)

def ScaledDensityFromUnitADensity : Prop := PeriodicRectangleSum → UnitADiscriminantDensity → ScaledUnitADiscriminantDensity

def SmallPrimePrimitiveDensityBound : Prop :=
  ∀ p : ℕ, (p = 2 ∨ p = 3) → ∀ k M : ℕ, k ≤ M →
    residuePairAverage (p ^ M)
        (fun A B => realIndicator (IsLocallyFourthSixthPrimitive p A B ∧ (p : ℤ) ^ k ∣ discriminantForm A B)) ≤
      (p : ℝ) ^ 12 / (p : ℝ) ^ k

def DivisorSumEulerProduct : Prop :=
  ∀ (R : Type) [CommSemiring R] (g : ℕ → ℕ → R), (∀ p, g p 0 = 1) → ∀ M : ℕ, M ≠ 0 →
    ∑ n ∈ M.divisors, n.factorization.prod g =
      ∏ p ∈ M.primeFactors, ∑ e ∈ Finset.range (M.factorization p + 1), g p e

end ArithmeticResults.ConductorCount2
