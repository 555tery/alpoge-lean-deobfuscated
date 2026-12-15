/- Reading edition
Defines conditions for choosing conjugation invariant positive root weights from cross
ratio bounds and deriving a height estimate for an equivalent integral polynomial.
-/

module
public import P.Arithmetic.W.WeightedQuadraticFormReductionCriteria

@[expose] public section

noncomputable section

namespace ArithmeticCore.BinaryFormReduction

open Polynomial Real ComplexConjugate

def rootInjectivityOfDiscrNeZero : Prop :=
  ∀ (K : Type) [Field K] [CharZero K] (p : ℤ[X]) (n : ℕ) (α : Fin n → K), p.natDegree = n →
    p.discr ≠ 0 → IsRootFactorization p α → Function.Injective α

def rootConjugationPermutation : Prop :=
  ∀ (p : ℤ[X]) (n : ℕ) (α : Fin n → ℂ), p ≠ 0 → IsRootFactorization p α → Function.Injective α →
    ∃ σ : Equiv.Perm (Fin n), ∀ i, α (σ i) = conj (α i)

def balancedWeightsOfCrossRatioBound : Prop :=
  ∀ (n : ℕ) (α : Fin n → ℂ) (σ : Equiv.Perm (Fin n)) (M : ℝ), 3 ≤ n → 0 ≤ M →
    Function.Injective α → (∀ i, α (σ i) = conj (α i)) →
    (∀ i j k l : Fin n, i ≠ j → i ≠ k → i ≠ l → j ≠ k → j ≠ l → k ≠ l →
      ‖crossRatio (α i) (α j) (α k) (α l)‖ ≤ exp M) →
    ∃ (c : Fin n → ℝ) (s : ℝ), 0 < s ∧ (∀ i, 0 < c i) ∧ (∀ i, c (σ i) = c i) ∧
      ∀ i j, i ≠ j → exp (-2 * M) ≤ s * weightedRootDistanceSq α c i j ∧ s * weightedRootDistanceSq α c i j ≤ exp (2 * M)

def detBoundOfWeightedDistances : Prop :=
  ∀ (n : ℕ) (α : Fin n → ℂ) (σ : Equiv.Perm (Fin n)) (c : Fin n → ℝ) (E : ℝ),
    (∀ i, α (σ i) = conj (α i)) → (∀ i, 0 < c i) → (∀ i, c (σ i) = c i) → 0 ≤ E →
      (∀ i j, i ≠ j → weightedRootDistanceSq α c i j ≤ E) → quadraticFormDet α c ≤ (n : ℝ) ^ 2 * E

def reductionOfCrossRatioBound : Prop :=
  ∀ (p : ℤ[X]) (n : ℕ) (α : Fin n → ℂ) (M : ℝ), 3 ≤ n → p.natDegree = n → p.discr ≠ 0 →
    IsRootFactorization p α → 0 ≤ M →
    (∀ i j k l : Fin n, i ≠ j → i ≠ k → i ≠ l → j ≠ k → j ≠ l → k ≠ l →
      ‖crossRatio (α i) (α j) (α k) (α l)‖ ≤ exp M) →
    ∃ q : ℤ[X], q.natDegree ≤ n ∧ binaryFormEquivalent n p q ∧ (maxCoeffNatAbs2 q : ℝ) ≤ crossRatioHeightBound n M p.discr

def crossRatioReductionOfWeightBounds : Prop :=
  weightedReductionHeightBound → rootInjectivityOfDiscrNeZero → rootConjugationPermutation →
      balancedWeightsOfCrossRatioBound → detBoundOfWeightedDistances → quadraticFormDetPositive →
    reductionOfCrossRatioBound

end ArithmeticCore.BinaryFormReduction
