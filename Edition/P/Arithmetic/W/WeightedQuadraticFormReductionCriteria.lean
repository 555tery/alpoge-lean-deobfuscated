/- Reading edition
Formulates discriminant identities, quadratic form reduction and weighted product
estimates sufficient to bound the height of an equivalent polynomial of degree at most n.
-/

module
public import P.Arithmetic.B.BinaryFormReductionAndDiscriminantBounds

@[expose] public section

noncomputable section

namespace ArithmeticCore.BinaryFormReduction

open Polynomial Real

def discrRootProductFormula : Prop :=
  ∀ (K : Type) [Field K] [CharZero K] (p : ℤ[X]) (n : ℕ) (α : Fin n → K), p ≠ 0 → IsRootFactorization p α →
    (p.discr : K) = (p.leadingCoeff : K) ^ (2 * n - 2) * ∏ i, ∏ j ∈ Finset.Ioi i, (α i - α j) ^ 2

def transformHomogenizationExists : Prop :=
  ∀ (γ : Matrix (Fin 2) (Fin 2) ℤ) (n : ℕ) (p : ℤ[X]), p.natDegree ≤ n →
    ∃ q : ℤ[X], q.natDegree ≤ n ∧ transformBinaryForm γ n p = q.homogenize n

def transformedHeightProductBound : Prop :=
  ∀ (p : ℤ[X]) (n : ℕ) (α : Fin n → ℂ) (γ : Matrix (Fin 2) (Fin 2) ℤ) (q : ℤ[X]),
    p ≠ 0 → IsRootFactorization p α → q.natDegree ≤ n → transformBinaryForm γ n p = q.homogenize n →
      (maxCoeffNatAbs2 q : ℝ) ≤ |(p.leadingCoeff : ℝ)| *
        ∏ i, (‖(γ 0 0 : ℂ) - α i * γ 1 0‖ + ‖(γ 0 1 : ℂ) - α i * γ 1 1‖)

def binaryQuadraticFormReduction : Prop :=
  ∀ A B C : ℝ, 0 < A → 0 < 4 * A * C - B ^ 2 →
    ∃ γ : Matrix (Fin 2) (Fin 2) ℤ, γ.det = 1 ∧
      A * (γ 0 0 : ℝ) ^ 2 + B * γ 0 0 * γ 1 0 + C * (γ 1 0 : ℝ) ^ 2 ≤
        A * (γ 0 1 : ℝ) ^ 2 + B * γ 0 1 * γ 1 1 + C * (γ 1 1 : ℝ) ^ 2 ∧
      (A * (γ 0 0 : ℝ) ^ 2 + B * γ 0 0 * γ 1 0 + C * (γ 1 0 : ℝ) ^ 2) *
          (A * (γ 0 1 : ℝ) ^ 2 + B * γ 0 1 * γ 1 1 + C * (γ 1 1 : ℝ) ^ 2) ≤
        4 / 3 * (A * C - B ^ 2 / 4)

def quadraticFormExpansion : Prop :=
  ∀ (n : ℕ) (α : Fin n → ℂ) (c : Fin n → ℝ) (x y : ℝ),
    weightedQuadraticForm α c x y = (∑ i, c i) * x ^ 2 + (-2 * ∑ i, c i * (α i).re) * x * y +
      (∑ i, c i * ‖α i‖ ^ 2) * y ^ 2

def quadraticFormDetPositive : Prop :=
  ∀ (n : ℕ) (α : Fin n → ℂ) (c : Fin n → ℝ), 2 ≤ n → Function.Injective α → (∀ i, 0 < c i) →
    0 < quadraticFormDet α c

def weightedColumnProductLowerBound : Prop :=
  ∀ (p : ℤ[X]) (n : ℕ) (α : Fin n → ℂ) (c : Fin n → ℝ) (γ : Matrix (Fin 2) (Fin 2) ℤ),
    2 ≤ n → p.natDegree = n → p.discr ≠ 0 → IsRootFactorization p α → (∀ i, 0 < c i) → IsUnit γ.det →
      weightedQuadraticForm α c (γ 0 0) (γ 1 0) ≤ weightedQuadraticForm α c (γ 0 1) (γ 1 1) →
        1 ≤ (p.leadingCoeff : ℝ) ^ 2 * (∏ i, (c i)⁻¹) * weightedQuadraticForm α c (γ 0 0) (γ 1 0) ^ (n - 1) *
          weightedQuadraticForm α c (γ 0 1) (γ 1 1)

def weightedNormProductUpperBound : Prop :=
  ∀ (n : ℕ) (α : Fin n → ℂ) (c : Fin n → ℝ) (u₀ u₁ w₀ w₁ : ℝ), 1 ≤ n → (∀ i, 0 < c i) →
    ∏ i, (c i * (‖(u₀ : ℂ) - α i * u₁‖ + ‖(w₀ : ℂ) - α i * w₁‖) ^ 2) ≤
      (2 * (weightedQuadraticForm α c u₀ u₁ + weightedQuadraticForm α c w₀ w₁) / n) ^ n

def weightedReductionHeightBound : Prop :=
  ∀ (p : ℤ[X]) (n : ℕ) (α : Fin n → ℂ) (c : Fin n → ℝ), 3 ≤ n → p.natDegree = n → p.discr ≠ 0 →
    IsRootFactorization p α → (∀ i, 0 < c i) →
      ∃ q : ℤ[X], q.natDegree ≤ n ∧ binaryFormEquivalent n p q ∧
        (maxCoeffNatAbs2 q : ℝ) ≤ 3 ^ n * (|(p.discr : ℝ)| * weightedDetRatio α c) ^ (1 / ((n : ℝ) - 2))

def weightedReductionOfFormEstimates : Prop :=
  discrRootProductFormula → transformHomogenizationExists → transformedHeightProductBound → binaryQuadraticFormReduction →
      quadraticFormExpansion →
    quadraticFormDetPositive → weightedColumnProductLowerBound → weightedNormProductUpperBound → weightedReductionHeightBound

end ArithmeticCore.BinaryFormReduction
