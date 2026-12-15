/- Reading edition
Defines normal height estimates for independent integral vectors, reductions between
variants and bounds on the loss from rescaling finite-place exponents.
-/

import P.Roth.O.OrthogonalVectorHeightSpecifications

section

noncomputable section
namespace ArithmeticCore.Roth2.Subspace2
open NumberField

variable {F : Type} [Field F] [NumberField F]

def matrixDiscriminantHeight {q N : ℕ} (B : Fin q → Matrix (Fin N) (Fin N) (𝓞 F)) : ℝ :=
  1 + Real.log |(discr F : ℝ)| + Real.log (matrixFamilyHouse B)

def finiteExponentExcessSum {N : ℕ} (T : Finset (FinitePlace F)) (a : FinitePlace F → Fin N → ℕ) : ℝ :=
  ∑ v ∈ T, (((∑ i, a v i) - 1 : ℕ) : ℝ) * Real.log (Ideal.absNorm v.maximalIdeal.asIdeal)

def finiteExponentSum {N : ℕ} (T : Finset (FinitePlace F)) (a : FinitePlace F → Fin N → ℕ) : ℝ :=
  ∑ v ∈ T, ((∑ i, a v i : ℕ) : ℝ) * Real.log (Ideal.absNorm v.maximalIdeal.asIdeal)

def IntegralNormalHeightBound (growthFn : ℕ → ℕ → ℕ → ℕ → ℕ → ℕ) : Prop :=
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
    ∀ ξ : Fin N → F, ξ ≠ 0 → (∀ b, ξ ⬝ᵥ (fun i => ((y b i : 𝓞 F) : F)) = 0) → absoluteLogProjectiveHeight ξ ≤ J / ((u : ℝ) + 1)

def BoundedWeightNormalHeightBound (growthFn : ℕ → ℕ → ℕ → ℕ → ℕ → ℕ) : Prop :=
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
    ∀ ξ : Fin N → F, ξ ≠ 0 → (∀ b, ξ ⬝ᵥ (fun i => ((y b i : 𝓞 F) : F)) = 0) → absoluteLogProjectiveHeight ξ ≤ J / ((u : ℝ) + 1)

def importedKappa30 (growthFn : ℕ → ℕ → ℕ → ℕ → ℕ → ℕ) (N q d t u : ℕ) : ℕ :=
  growthFn N q d t u + (u + 1) + 6 * d ^ 2 * N ^ 2

def NormalHeightFromBoundedWeights : Prop := ∀ growthFn : ℕ → ℕ → ℕ → ℕ → ℕ → ℕ, BoundedWeightNormalHeightBound growthFn →
    IntegralNormalHeightBound (importedKappa30 growthFn)

def exponentDivisor {N : ℕ} (r : ℕ) (a : Fin N → ℕ) : ℕ :=
  if Finset.univ.sup a ≤ r ^ 2 then 1 else Finset.univ.sup a / r

def reducedExponent {N : ℕ} (r : ℕ) (a : Fin N → ℕ) (i : Fin N) : ℕ := a i / exponentDivisor r a

def ExponentRescalingBounds : Prop :=
  ∀ (N r : ℕ) (a : Fin N → ℕ), 2 ≤ r →
    (∀ i, reducedExponent r a i ≤ r ^ 2) ∧
    ((∑ i, a i : ℕ) : ℝ) - 1 - ((N : ℝ) + 1) * (∑ i, a i : ℕ) / r ≤
      (exponentDivisor r a : ℝ) * (((∑ i, reducedExponent r a i : ℕ) : ℝ) - 1) ∧
    1 ≤ exponentDivisor r a ∧ (1 ≤ ∑ i, a i → exponentDivisor r a ≤ ∑ i, a i)

def normalHeightTransferConstant (growthFn : ℕ → ℕ → ℕ → ℕ → ℕ → ℕ) (N q d t u : ℕ) : ℕ :=
  growthFn N q d (2 * t + 1) u + 2 * (t + 1)

def IntegralNormalHeightTransfer : Prop := ∀ growthFn : ℕ → ℕ → ℕ → ℕ → ℕ → ℕ, IntegralNormalHeightBound growthFn →
    OrthogonalHeightBoundWith (normalHeightTransferConstant growthFn)

def WeightedExponentRescalingBound : Prop :=
  ∀ (N d r : ℕ) (l s₃ Δ J : ℝ) (ι : Type) [Fintype ι] (a : ι → Fin N → ℕ) (size2 : ι → ℝ), 2 ≤ r →
    0 ≤ l → 0 ≤ s₃ → 0 < Δ → 0 ≤ J → (∀ P, 0 ≤ size2 P) → 24 * (N : ℝ) * (N + 1) ≤ Δ * r →
    ∑ P, ((∑ i, a P i : ℕ) : ℝ) * size2 P ≤ 6 * (d : ℝ) * N * J →
    l * ∑ P, (((∑ i, a P i : ℕ) : ℝ) - 1) * size2 P - l * d * Δ * J / 4 - 6 * (d : ℝ) * N * s₃ * J ≤
      ∑ P, max 0 (l * (((∑ i, reducedExponent r (a P) i : ℕ) : ℝ) - 1) - s₃) * (exponentDivisor r (a P) : ℝ) * size2 P

end ArithmeticCore.Roth2.Subspace2
