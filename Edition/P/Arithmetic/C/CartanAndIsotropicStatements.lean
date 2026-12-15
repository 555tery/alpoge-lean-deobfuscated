/- Reading edition
States fiber bounds and injectivity for Cartan normalizers, isotropic vectors avoiding
spans, linear independence of quadratic phases and nonvanishing of phase sums over 𝔽ₚ.
-/

module
public import P.Consequences.T.ThetaSeriesAndCyclotomicHeightEstimates

@[expose] public section

namespace ArithmeticCore.ExtendedVars.RationalPlaces

open ArithmeticResults Matrix
open scoped MatrixGroups

def CartanNormalizerFirstColumnInjective : Prop :=
  ∀ (p : ℕ) [Fact p.Prime], p ≠ 2 → ∀ J : Matrix (Fin 2) (Fin 2) (ZMod p), J.trace = 0 → J.det ≠ 0 →
    ∀ g ∈ cartanNormalizer J, ∀ g' ∈ cartanNormalizer J, g 0 0 = g' 0 0 → g 1 0 = g' 1 0 → g = g'

def CartanNormalizerLineFiberBound : Prop :=
  ∀ (p : ℕ) [Fact p.Prime], p ≠ 2 → ∀ J : Matrix (Fin 2) (Fin 2) (ZMod p), J.trace = 0 → J.det ≠ 0 →
    J 1 0 ≠ 0 → ∀ a b c : ZMod p, (a ≠ 0 ∨ b ≠ 0 ∨ c ≠ 0) →
      ((cartanNormalizer J).filter fun g => a * g 0 0 + b = c * g 1 0).card ≤ 4

def IsotropicVectorFamily : Prop :=
  ∀ (p : ℕ) [Fact p.Prime], p ≠ 2 → ∃ ν : ZMod p → Fin 3 → ZMod p,
    (∀ t, ν t ≠ 0 ∧ ν t ⬝ᵥ ν t = 0) ∧ ∀ t t' (a : ZMod p), t ≠ t' → ν t' ≠ a • ν t

def IsotropicNotInSpan : Prop :=
  ∀ (p : ℕ) [Fact p.Prime], p ≠ 2 → ∀ u₁ secondVolume u₃ : Fin 3 → ZMod p, u₁ ⬝ᵥ u₁ = 0 → secondVolume ⬝ᵥ secondVolume = 0 →
    u₃ ⬝ᵥ u₃ = 0 → (∀ a : ZMod p, secondVolume ≠ a • u₁) → (∀ a : ZMod p, u₃ ≠ a • u₁) →
      (∀ a : ZMod p, u₃ ≠ a • secondVolume) → ∀ a b : ZMod p, u₃ ≠ a • u₁ + b • secondVolume

def ExistsIsotropicAvoidingSpans : Prop :=
  ∀ (p : ℕ) [Fact p.Prime], 10 ^ 4 ≤ p → ∀ V : Finset (Fin 3 → ZMod p), V.card ≤ 36 →
    ∃ ν ν' : Fin 3 → ZMod p, ν ≠ 0 ∧ ν ⬝ᵥ ν = 0 ∧ ν ⬝ᵥ ν' = 0 ∧ ν' ⬝ᵥ ν' ≠ 0 ∧
      (∀ w : Fin 3 → ZMod p, w ⬝ᵥ ν = 0 → w ⬝ᵥ ν' = 0 → ∃ l : ZMod p, w = l • ν) ∧
      ∀ v ∈ V, ∀ v' ∈ V, ∀ a b : ZMod p, ν ≠ a • v + b • v'

def IsotropicAvoidingAssembly : Prop := IsotropicVectorFamily → IsotropicNotInSpan → ExistsIsotropicAvoidingSpans

def CartanScaledVectorInjective : Prop :=
  ∀ (p : ℕ) [Fact p.Prime], p ≠ 2 → ∀ J : Matrix (Fin 2) (Fin 2) (ZMod p), J.trace = 0 → J.det ≠ 0 →
    ∀ g ∈ cartanNormalizer J, ∀ g' ∈ cartanNormalizer J, ∀ v v' : Fin 3 → ZMod p, v ⬝ᵥ v ≠ 0 →
      v' ⬝ᵥ v' = v ⬝ᵥ v → g 1 0 ≠ 0 → g' 1 0 ≠ 0 → g 0 0 / g 1 0 = g' 0 0 / g' 1 0 →
        (g 1 0)⁻¹ • v = (g' 1 0)⁻¹ • v' → (g' = g ∧ v' = v) ∨ (g' = -g ∧ v' = -v)

def ScaledVectorInjectiveFromFirstColumn : Prop := CartanNormalizerFirstColumnInjective → CartanScaledVectorInjective

def PhaseSumLinearIndependence : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (K : Type) [Field K] (ψ : AddChar (ZMod p) K) (ι : Type) (S : Finset ι)
    (f a b : ι → ZMod p) (c : ι → K) (R : ℕ), ψ ≠ 1 → (R + 1) ^ 2 ^ R < p →
    (∀ i ∈ S, ∀ j ∈ S, f i = f j → a i = a j → b i = b j → i = j) →
    (∀ z : ZMod p, (S.filter fun i => f i = z).card ≤ R) →
    (∀ s t : ZMod p, ∑ i ∈ S, c i * ψ (f i * s + a i * t ^ 2 + b i * t) = 0) → ∀ i ∈ S, c i = 0

def PhaseSumIndependenceAssembly : Prop := SparseQuadraticCharacterIndependence → PhaseSumLinearIndependence

def ExistsNonvanishingPhaseSum : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (K : Type) [Field K] (ψ : AddChar (ZMod p) K)
    (J : Matrix (Fin 2) (Fin 2) (ZMod p)) (s : Finset SL(2, ZMod p)) (V Z : Finset (Fin 3 → ZMod p))
    (ν : ZMod p) (c : SL(2, ZMod p) → (Fin 3 → ZMod p) → K), ψ ≠ 1 → hugePrimeThreshold ≤ p →
    J.trace = 0 → J.det ≠ 0 → J 1 0 ≠ 0 → s ⊆ cartanNormalizer J → s.Nonempty →
    (∀ g ∈ s, g 1 0 ≠ 0 ∧ -g ∉ s) → V.Nonempty → V.card ≤ 36 → ν ≠ 0 → (∀ v ∈ V, v ⬝ᵥ v = ν) →
    Z.card ≤ 200 → (∀ g ∈ s, ∀ v ∈ V, c g v ≠ 0) → ∃ x ∉ Z,
      ∑ g ∈ s, ∑ v ∈ V, c g v * ψ ((g 0 0 * (x ⬝ᵥ x) - 2 * (x ⬝ᵥ v)) / g 1 0) ≠ 0

def PhaseSumNonvanishingAssembly : Prop :=
  CartanNormalizerLineFiberBound → ExistsIsotropicAvoidingSpans → CartanScaledVectorInjective → PhaseSumLinearIndependence → ExistsNonvanishingPhaseSum

end ArithmeticCore.ExtendedVars.RationalPlaces
