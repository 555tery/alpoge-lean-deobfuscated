/- Reading edition
Defines integral binary form equivalence, coefficient height bounds in terms of
discriminants, and auxiliary quantities for reduction using weighted complex roots.
-/

module
public import P.AdditionalResults.A.AbcAndEffectiveNumberFieldVariants

@[expose] public section

noncomputable section

namespace ArithmeticCore.BinaryFormReduction

open Polynomial Real Module

def maxCoeffNatAbs2 (q : ℤ[X]) : ℕ := q.support.sup fun i => (q.coeff i).natAbs

def transformBinaryForm (γ : Matrix (Fin 2) (Fin 2) ℤ) (n : ℕ) (q : ℤ[X]) : MvPolynomial (Fin 2) ℤ :=
  MvPolynomial.aeval (fun k : Fin 2 => MvPolynomial.C (γ k 0) * MvPolynomial.X 0 +
    MvPolynomial.C (γ k 1) * MvPolynomial.X 1) (q.homogenize n)

def binaryFormEquivalent (n : ℕ) (p q : ℤ[X]) : Prop :=
  ∃ γ : Matrix (Fin 2) (Fin 2) ℤ, IsUnit γ.det ∧ transformBinaryForm γ n p = q.homogenize n

def reductionHeightBound (n : ℕ) (C e : ℝ) : Prop :=
  ∀ p : ℤ[X], p.natDegree = n → p.discr ≠ 0 →
    ∃ q : ℤ[X], q.natDegree ≤ n ∧ binaryFormEquivalent n p q ∧ (maxCoeffNatAbs2 q : ℝ) ≤ C * |(p.discr : ℝ)| ^ e

def uniformReductionBound : Prop := ∀ n : ℕ, 2 ≤ n → ∃ C e : ℝ, reductionHeightBound n C e

def effectiveReductionBound : Prop :=
  ∃ C e : ℕ → ℕ, Computable C ∧ Computable e ∧ ∀ n : ℕ, 2 ≤ n → reductionHeightBound n (C n) (e n)

def IsRootFactorization {K : Type} [Field K] (p : ℤ[X]) {n : ℕ} (α : Fin n → K) : Prop :=
  p.map (Int.castRingHom K) = C (p.leadingCoeff : K) * ∏ i, (X - C (α i))

def crossRatio {K : Type} [Field K] (a b c d : K) : K := (a - c) * (b - d) / ((a - d) * (b - c))

def splittingFieldDiscrBound : Prop :=
  ∀ (p : ℤ[X]) (n : ℕ) (L : Type) [Field L] [NumberField L] (α : Fin n → L),
    p ≠ 0 → p.discr ≠ 0 → IsRootFactorization p α → IntermediateField.adjoin ℚ (Set.range α) = ⊤ →
      log |(NumberField.discr L : ℝ)| ≤
        finrank ℚ L * (1 + 2 * log (finrank ℚ L)) * log |(p.discr : ℝ)|

def weightedQuadraticForm {n : ℕ} (α : Fin n → ℂ) (c : Fin n → ℝ) (x y : ℝ) : ℝ :=
  ∑ i, c i * ‖(x : ℂ) - α i * y‖ ^ 2

def quadraticFormDet {n : ℕ} (α : Fin n → ℂ) (c : Fin n → ℝ) : ℝ :=
  (∑ i, c i) * (∑ i, c i * ‖α i‖ ^ 2) - (∑ i, c i * (α i).re) ^ 2

def weightedRootDistanceSq {n : ℕ} (α : Fin n → ℂ) (c : Fin n → ℝ) (i j : Fin n) : ℝ :=
  c i * c j * ‖α i - α j‖ ^ 2

def weightedDetRatio {n : ℕ} (α : Fin n → ℂ) (c : Fin n → ℝ) : ℝ :=
  quadraticFormDet α c ^ (n * (n - 1) / 2) / ∏ i, ∏ j ∈ Finset.Ioi i, weightedRootDistanceSq α c i j

def crossRatioHeightBound (n : ℕ) (M D : ℝ) : ℝ :=
  3 ^ n * (|D| * ((n : ℝ) ^ 2 * exp (4 * M)) ^ (n * (n - 1) / 2)) ^ (1 / ((n : ℝ) - 2))

def reductionExponent (n : ℕ) (A : ℝ) : ℝ :=
  2 * n * (n - 1) / ((n : ℝ) - 2) * (n.factorial * (2 + A * n.factorial * (1 + 2 * log n.factorial)))
    + 1 / ((n : ℝ) - 2)

def reductionConstant2 (n : ℕ) (A : ℝ) : ℝ :=
  3 ^ n * (n : ℝ) ^ ((n : ℝ) * (n - 1) / (n - 2)) *
    exp (2 * n * (n - 1) / ((n : ℝ) - 2) * (n.factorial * A))

end ArithmeticCore.BinaryFormReduction
