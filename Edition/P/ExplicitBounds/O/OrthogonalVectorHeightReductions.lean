/- Reading edition
Defines height bounds for nonzero vectors orthogonal to independent integral rows and
formulates reductions between variants with different coefficient restrictions and
thresholds.
-/

import P.Roth.N.NormalHeightAndExponentRescalingPart2
import P.ExplicitBounds.A.AuxiliaryPolynomialWeightParameters

noncomputable section
namespace ArithBounds.SubspaceTheorem2.AuxiliaryPolynomial
open ArithmeticCore ArithmeticCore.Roth2 ArithmeticCore.Roth2.Subspace2
open _root_.NumberField

def orthogonalVectorHeightBound (growthFn : ℕ → ℕ → ℕ → ℕ → ℕ → ℕ) : Prop :=
  ∀ (N q d t u : ℕ), 2 ≤ N →
  ∀ (F : Type) [Field F] [NumberField F], Module.finrank ℚ F = d →
  ∀ (B : Fin q → Matrix (Fin N) (Fin N) (𝓞 F)), (∀ f, (B f).det ≠ 0) →
  ∀ (T : Finset (FinitePlace F)) (matrixIndex2 : InfinitePlace F → Fin q) (hSmulFixed5 : FinitePlace F → Fin q)
    (y : Fin (N - 1) → Fin N → 𝓞 F), LinearIndependent F (fun b i => ((y b i : 𝓞 F) : F)) →
  ∀ (c : InfinitePlace F → Fin N → ℝ) (a : FinitePlace F → Fin N → ℕ) (J : ℝ),
    (∀ w i, c w i ≤ 1) →
    (∀ w i b, w (blockMatrixRow B (matrixIndex2 w) i fun j => ((y b j : 𝓞 F) : F)) ≤ Real.exp (c w i * J)) →
    (∀ v ∈ T, ∀ i b, v (blockMatrixRow B (hSmulFixed5 v) i fun j => ((y b j : 𝓞 F) : F)) ≤
      ((Ideal.absNorm v.maximalIdeal.asIdeal : ℝ) ^ a v i)⁻¹) →
    (∑ w : InfinitePlace F, ∑ i : Fin N, (w.mult : ℝ) * c w i) * J - finiteExponentExcessSum T a ≤
      -((d : ℝ) * J / ((t : ℝ) + 1)) →
    (growthFn N q d t u : ℝ) * matrixDiscriminantHeight B ≤ J →
    (substitutionScale N q t : ℝ) * Real.log (placesNormProduct T) ≤ J →
    ∀ ξ : Fin N → F, ξ ≠ 0 → (∀ b, ξ ⬝ᵥ (fun i => ((y b i : 𝓞 F) : F)) = 0) → absoluteLogProjectiveHeight ξ ≤
        J / ((u : ℝ) + 1)

def boundedWeightOrthogonalHeightBound (growthFn : ℕ → ℕ → ℕ → ℕ → ℕ → ℕ) : Prop :=
  ∀ (N q d t u : ℕ), 2 ≤ N →
  ∀ (F : Type) [Field F] [NumberField F], Module.finrank ℚ F = d →
  ∀ (B : Fin q → Matrix (Fin N) (Fin N) (𝓞 F)), (∀ f, (B f).det ≠ 0) →
  ∀ (T : Finset (FinitePlace F)) (matrixIndex2 : InfinitePlace F → Fin q) (hSmulFixed5 : FinitePlace F → Fin q)
    (y : Fin (N - 1) → Fin N → 𝓞 F), LinearIndependent F (fun b i => ((y b i : 𝓞 F) : F)) →
  ∀ (c : InfinitePlace F → Fin N → ℝ) (a : FinitePlace F → Fin N → ℕ) (J : ℝ),
    (∀ w i, c w i ≤ 1) → (∀ w i, -(2 * (d : ℝ) * N) ≤ c w i) →
    (∀ f i, ∃ b, blockMatrixRow B f i (fun j => ((y b j : 𝓞 F) : F)) ≠ 0) →
    (∀ v ∈ T, 2 ≤ ∑ i, a v i) →
    (∀ v ∈ T, Real.log (Ideal.absNorm v.maximalIdeal.asIdeal) ≤ ((d : ℝ) + 1) * J) →
    finiteExponentSum T a ≤ 6 * (d : ℝ) * N * J →
    (∀ w i b, w (blockMatrixRow B (matrixIndex2 w) i fun j => ((y b j : 𝓞 F) : F)) ≤ Real.exp (c w i * J)) →
    (∀ v ∈ T, ∀ i b, v (blockMatrixRow B (hSmulFixed5 v) i fun j => ((y b j : 𝓞 F) : F)) ≤
      ((Ideal.absNorm v.maximalIdeal.asIdeal : ℝ) ^ a v i)⁻¹) →
    (∑ w : InfinitePlace F, ∑ i : Fin N, (w.mult : ℝ) * c w i) * J - finiteExponentExcessSum T a ≤
      -((d : ℝ) * J / ((t : ℝ) + 1)) →
    (growthFn N q d t u : ℝ) * matrixDiscriminantHeight B ≤ J →
    (substitutionScale N q t : ℝ) * Real.log (placesNormProduct T) ≤ J →
    ∀ ξ : Fin N → F, ξ ≠ 0 → (∀ b, ξ ⬝ᵥ (fun i => ((y b i : 𝓞 F) : F)) = 0) → absoluteLogProjectiveHeight ξ ≤
        J / ((u : ℝ) + 1)

def weightLowerBoundReduction : Prop := ∀ growthFn : ℕ → ℕ → ℕ → ℕ → ℕ → ℕ, boundedWeightOrthogonalHeightBound growthFn →
    orthogonalVectorHeightBound (importedKappa30 growthFn)

def adjustedHeightThreshold (growthFn : ℕ → ℕ → ℕ → ℕ → ℕ → ℕ) (N q d t u : ℕ) : ℕ :=
  normalHeightTransferConstant growthFn N q d t u + substitutionScale N q (2 * t + 1)

def orthogonalHeightThresholdReduction : Prop := ∀ growthFn : ℕ → ℕ → ℕ → ℕ → ℕ →
    ℕ, orthogonalVectorHeightBound growthFn → OrthogonalHeightBoundWith (adjustedHeightThreshold growthFn)

end ArithBounds.SubspaceTheorem2.AuxiliaryPolynomial
