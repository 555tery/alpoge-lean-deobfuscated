/- Reading edition
Defines pluricanonical coefficients through determinant powers over discrete valuation
rings and formulates field generation by ratios and its implication for ordered levels.
-/

import P.Arithmetic.P.ProjectiveHeightReductionCriteria

namespace ArithmeticCore.ProjectiveHeights2

open IntermediateField

variable (k K : Type) [Field k] [Field K] [Algebra k K]

variable {k K} in
def isPluricanonicalCoeff {n : ℕ} (D : Fin n → Derivation k K K) (m : ℕ) (g : K) : Prop :=
  ∀ O : ValuationSubring K, IsDiscreteValuationRing O → (∀ c : k, algebraMap k K c ∈ O) →
    ∃ (a : O) (u : Fin n → O), g = a * (Matrix.of fun i j => D i (u j)).det ^ m

def hasPluricanonicalCoordinates : Prop := (⊤ : IntermediateField k K).FG ∧
  ∃ (n : ℕ) (z : Fin n → K) (D : Fin n → Derivation k K K) (m : ℕ) (g : K), IsTranscendenceBasis k z ∧
    (Matrix.of fun i j => D i (z j)) = 1 ∧ 0 < m ∧ g ≠ 0 ∧ isPluricanonicalCoeff D m g ∧ ∀ i, isPluricanonicalCoeff D m (g * z i)

def Birational2 (m₀ : ℕ → ℕ) : Prop := ∀ (n : ℕ) (k K : Type) [Field k] [CharZero k] [Field K] [Algebra k K]
  (z : Fin n → K) (D : Fin n → Derivation k K K), (∀ a : K, IsAlgebraic k a → a ∈ (⊥ : IntermediateField k K)) →
    hasPluricanonicalCoordinates k K → IsTranscendenceBasis k z → (Matrix.of fun i j => D i (z j)) = 1 →
      adjoin k {a | ∃ g g', isPluricanonicalCoeff D (m₀ n) g ∧ isPluricanonicalCoeff D (m₀ n) g' ∧ a = g / g'} = ⊤

def OrderedLevelsFromControlledRatios : Prop := ∀ m₀, (∀ n, 0 < m₀ n) → Birational2 m₀ → OrderedLevels fun n => n * m₀ n

end ArithmeticCore.ProjectiveHeights2
