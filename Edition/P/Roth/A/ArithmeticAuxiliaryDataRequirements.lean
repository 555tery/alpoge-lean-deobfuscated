/- Reading edition
Specifies auxiliary data for infinite places, finite places and signed minors, together
with norm estimates and constants for assembling an arithmetic solution.
-/

module
public import P.Roth.S.SpecializedArithmeticRelationSystem
public import P.Roth.D.DiscriminantControlledArithmeticBounds

@[expose] public section

noncomputable section
namespace ArithmeticCore.Roth2.Subspace2
open NumberField ArithmeticCore

def localWeightAllowance {N : ℕ} (q t : ℕ) (c : Fin N → ℝ) : ℝ := exponentScale N q t * ∑ i, c i + N * logOffset2 N q

section Field
variable {F : Type} [Field F] [NumberField F]

structure InfinitePlaceLiftBounds (N q d t : ℕ) (B : Fin q → Matrix (Fin N) (Fin N) (𝓞 F)) (archIndex : InfinitePlace F → Fin q)
    (y : Fin (N - 1) → Fin N → 𝓞 F) (c : InfinitePlace F → Fin N → ℝ) (J : ℝ) (num : InfinitePlace F → Fin d)
    (ε : Fin d → 𝓞 F) (θ : 𝓞 F) : Prop where
  inj : Function.Injective num
  zero : ∀ ρ, ρ ∉ Set.range num → ε ρ = 0
  hYHeight : ∀ b i, HeightElimination.logHouse (y b i) ≤ (1 + 1 / (8 * (N : ℝ))) * J
  hEpsHeight : ∀ ρ, HeightElimination.logHouse (ε ρ) ≤ (2 * heightParam2 N q d t + 1 / (2 * approxDenominator N q d t)) * J
  hThetaHeight : HeightElimination.logHouse θ ≤ 2 * heightParam2 N q d t * J
  hEpsCombHeight : ∀ w i b, HeightElimination.logHouse (ε (num w) * ∑ j, B (archIndex w) i j * y b j) ≤
    (2 * heightParam2 N q d t + c w i + 1 / (2 * approxDenominator N q d t)) * J
  hEpsilonThetaHeight : ∀ w, HeightElimination.logHouse (ε (num w) * θ) ≤ (3 * heightParam2 N q d t - localWeightAllowance q t (c w) + 1 / (2 * approxDenominator N q d t)) * J
  hSumPowHeight : HeightElimination.logHouse ((∑ ρ, ε ρ) ^ approxDenominator N q d t * θ) ≤
    ((2 * heightParam2 N q d t + 1 / (2 * approxDenominator N q d t)) * approxDenominator N q d t + 2 * heightParam2 N q d t) * J
  hNonvanish2 : (∑ ρ, ε ρ) ^ approxDenominator N q d t * θ ≠ 0
  hExponentBound : ((d : ℝ) * (2 * heightParam2 N q d t * approxDenominator N q d t + heightParam2 N q d t) -
      exponentScale N q t * ∑ w : InfinitePlace F, ∑ i, (w.mult : ℝ) * c w i - d * N * logOffset2 N q - d) * J ≤
    Real.log |(Algebra.norm ℤ ((∑ ρ, ε ρ) ^ approxDenominator N q d t * θ) : ℝ)|

structure FinitePlaceLiftBounds (N q d t : ℕ) (B : Fin q → Matrix (Fin N) (Fin N) (𝓞 F)) (T : Finset (FinitePlace F))
    (a : FinitePlace F → Fin N → ℕ) (y : Fin (N - 1) → Fin N → 𝓞 F) (o J : ℝ)
    (u : ControlIndex N q (rankBound2 N t) → 𝓞 F) (y' : ControlIndex N q (rankBound2 N t) × Fin N × Fin (N - 1) → 𝓞 F)
    (A : ControlIndex N q (rankBound2 N t) → 𝓞 F) (M : ℤ) : Prop where
  hMNeZero : M ≠ 0
  heightLe : integerLogHeight M ≤ o
  huNonzero : ∀ g, u g ≠ 0
  relation2 : ∀ g i b, (M : 𝓞 F) ^ rankBound2 N t * ∑ j, B g.1 i j * y b j = u g ^ (g.2 i : ℕ) * y' (g, i, b)
  sumIdentity : ∑ g, A g * ∏ g' ∈ Finset.univ.erase g, u g' ^ controlExponent N q t g' = (M : 𝓞 F) ^ maxExponent2 N q t
  uHeightLe : ∀ g, HeightElimination.logHouse (u g) ≤ (8 * (d : ℝ) * N + 8) * J
  yHeightLe : ∀ x, HeightElimination.logHouse (y' x) ≤ heightCap N q d t * J
  aHeightLe : ∀ g, HeightElimination.logHouse (A g) ≤ heightCap N q d t * J
  auxiliary_structure_of_components : exponentScale N q t * finiteExponentExcessSum T a - exponentScale N q t * d * J / (4 * ((t : ℝ) + 1)) - 6 * d * N * logOffset2 N q * J ≤
    ∑ g, (controlExponent N q t g : ℝ) * Real.log |(Algebra.norm ℤ (u g) : ℝ)|

structure MinorRelationBounds (N q d t u : ℕ) (y : Fin (N - 1) → Fin N → 𝓞 F) (o J : ℝ) (j₁ j₂ : Fin N) (shiftCoeff2 : ℕ)
    (M₀ : ℤ) (a cc g s₀ t₀ : 𝓞 F) (h' : ℝ) : Prop where
  derivation_det_ne_zero : j₁ ≠ j₂
  hDegreeLe5 : shiftCoeff2 ≤ d
  hMNe : M₀ ≠ 0
  hMHeight : integerLogHeight M₀ ≤ o
  hFirstEq3 : (M₀ : 𝓞 F) * signedMinor y j₁ = g * a
  hCombEq : (M₀ : 𝓞 F) * (signedMinor y j₂ + (shiftCoeff2 : 𝓞 F) * signedMinor y j₁) = g * cc
  bezoutIdentity : s₀ * a + t₀ * cc = (M₀ : 𝓞 F)
  hgNeZero2 : g ≠ 0
  ccNeZero : cc ≠ 0
  h_pos : 1 < ((u : ℝ) + 1) * ((N : ℝ) - 1) * h'
  h_le : h' ≤ N
  haHeight : HeightElimination.logHouse a ≤ (1 + 1 / (4 * (d : ℝ))) * h' * J
  ccHeightLe : HeightElimination.logHouse cc ≤ (1 + 1 / (4 * (d : ℝ))) * h' * J
  hgHeight : HeightElimination.logHouse g ≤ N * J
  hsHeight : HeightElimination.logHouse s₀ ≤ heightCap N q d t * J
  htHeight : HeightElimination.logHouse t₀ ≤ heightCap N q d t * J
  norm : ((d : ℝ) - 1 / 4) * h' * J ≤ Real.log |(Algebra.norm ℤ cc : ℝ)|
end Field

def InfinitePlaceLiftExistence (cI2 : ℕ → ℕ → ℕ → ℕ → ℕ → ℕ) : Prop :=
  ∀ (N q d t u : ℕ), 2 ≤ N →
  ∀ (F : Type) [Field F] [NumberField F], Module.finrank ℚ F = d →
  ∀ (B : Fin q → Matrix (Fin N) (Fin N) (𝓞 F)), (∀ f, (B f).det ≠ 0) →
  ∀ (archIndex : InfinitePlace F → Fin q) (y : Fin (N - 1) → Fin N → 𝓞 F),
    LinearIndependent F (fun b i => ((y b i : 𝓞 F) : F)) →
  ∀ (c : InfinitePlace F → Fin N → ℝ) (J : ℝ), (∀ w i, c w i ≤ 1) → (∀ w i, -(2 * (d : ℝ) * N) ≤ c w i) →
    (∀ w i b, w (blockMatrixRow B (archIndex w) i fun j => ((y b j : 𝓞 F) : F)) ≤ Real.exp (c w i * J)) →
    (cI2 N q d t u : ℝ) * matrixDiscriminantHeight B ≤ J →
    ∃ (num : InfinitePlace F → Fin d) (ε : Fin d → 𝓞 F) (θ : 𝓞 F), InfinitePlaceLiftBounds N q d t B archIndex y c J num ε θ

def FinitePlaceLiftExistence (cN : ℕ → ℕ → ℕ → ℕ → ℕ → ℕ) : Prop :=
  ∀ (N q d t u : ℕ), 2 ≤ N →
  ∀ (F : Type) [Field F] [NumberField F], Module.finrank ℚ F = d →
  ∀ (B : Fin q → Matrix (Fin N) (Fin N) (𝓞 F)), (∀ f, (B f).det ≠ 0) →
  ∀ (T : Finset (FinitePlace F)) (finiteIndex3 : FinitePlace F → Fin q) (y : Fin (N - 1) → Fin N → 𝓞 F),
    LinearIndependent F (fun b i => ((y b i : 𝓞 F) : F)) →
  ∀ (a : FinitePlace F → Fin N → ℕ) (J : ℝ),
    (∀ f i, ∃ b, blockMatrixRow B f i (fun j => ((y b j : 𝓞 F) : F)) ≠ 0) →
    (∀ v ∈ T, 2 ≤ ∑ i, a v i) →
    (∀ v ∈ T, Real.log (Ideal.absNorm v.maximalIdeal.asIdeal) ≤ ((d : ℝ) + 1) * J) →
    finiteExponentSum T a ≤ 6 * (d : ℝ) * N * J →
    (∀ v ∈ T, ∀ i b, v (blockMatrixRow B (finiteIndex3 v) i fun j => ((y b j : 𝓞 F) : F)) ≤
      ((Ideal.absNorm v.maximalIdeal.asIdeal : ℝ) ^ a v i)⁻¹) →
    (∀ b i, HeightElimination.logHouse (y b i) ≤ (1 + 1 / (8 * (N : ℝ))) * J) →
    (cN N q d t u : ℝ) * matrixDiscriminantHeight B ≤ J →
    ∃ (upperUnit : ControlIndex N q (rankBound2 N t) → 𝓞 F) (y' : ControlIndex N q (rankBound2 N t) × Fin N × Fin (N - 1) → 𝓞 F)
      (A : ControlIndex N q (rankBound2 N t) → 𝓞 F) (M : ℤ),
      FinitePlaceLiftBounds N q d t B T a y ((cN N q d t u : ℝ) * matrixDiscriminantHeight B) J upperUnit y' A M

def MinorRelationExistence (cP2 : ℕ → ℕ → ℕ → ℕ → ℕ → ℕ) : Prop :=
  ∀ (N q d t u : ℕ), 2 ≤ N →
  ∀ (F : Type) [Field F] [NumberField F], Module.finrank ℚ F = d →
  ∀ (B : Fin q → Matrix (Fin N) (Fin N) (𝓞 F)) (y : Fin (N - 1) → Fin N → 𝓞 F),
    LinearIndependent F (fun b i => ((y b i : 𝓞 F) : F)) →
  ∀ J : ℝ, (∀ b i, HeightElimination.logHouse (y b i) ≤ (1 + 1 / (8 * (N : ℝ))) * J) → (cP2 N q d t u : ℝ) * matrixDiscriminantHeight B ≤ J →
  ∀ ξ : Fin N → F, ξ ≠ 0 → (∀ b, ξ ⬝ᵥ (fun i => ((y b i : 𝓞 F) : F)) = 0) → J / ((u : ℝ) + 1) < absoluteLogProjectiveHeight ξ →
    ∃ (j₁ j₂ : Fin N) (shiftCoeff2 : ℕ) (M₀ : ℤ) (a cc g s₀ t₀ : 𝓞 F) (h' : ℝ),
      MinorRelationBounds N q d t u y ((cP2 N q d t u : ℝ) * matrixDiscriminantHeight B) J j₁ j₂ shiftCoeff2 M₀ a cc g s₀ t₀ h'

def InitialStageWeightGap : Prop :=
  ∀ (N q d t u : ℕ) (S E psiCoeff radius6 x J : ℝ), 2 ≤ N → 1 ≤ d → 0 < J →
    S * J - E ≤ -((d : ℝ) * J / ((t : ℝ) + 1)) →
    ((d : ℝ) * (2 * heightParam2 N q d t * approxDenominator N q d t + heightParam2 N q d t) - exponentScale N q t * S - d * N * logOffset2 N q - d) * J ≤ psiCoeff →
    exponentScale N q t * E - exponentScale N q t * d * J / (4 * ((t : ℝ) + 1)) - 6 * d * N * logOffset2 N q * J ≤ radius6 →
    psiCoeff + radius6 ≤ x →
    0 ≤ slotHeightSeq N q d t u 0 0 ∧ slotHeightSeq N q d t u 0 0 + 1 / (totalSize N q d t u : ℝ) ≤ shiftedSlotDegree N q d t u 0 * (x / J)

def PositiveStageWeightGap : Prop :=
  ∀ (N q d t u : ℕ) (h' x J : ℝ), 2 ≤ N → 1 ≤ d → 0 < J → 1 < ((u : ℝ) + 1) * ((N : ℝ) - 1) * h' → h' ≤ N →
    ((d : ℝ) - 1 / 4) * h' * J ≤ x →
    ∀ j, 1 ≤ j → j ≤ d →
      0 ≤ slotHeightSeq N q d t u h' j ∧ slotHeightSeq N q d t u h' j + 1 / (totalSize N q d t u : ℝ) ≤ shiftedSlotDegree N q d t u j * (x / J)

def kappa23_2 (cI2 cN cP2 : ℕ → ℕ → ℕ → ℕ → ℕ → ℕ) (N q d t u : ℕ) : ℕ :=
  (maxExponent2 N q t + rankBound2 N t + approxDenominator N q d t * d + d + 4) * (cI2 N q d t u + cN N q d t u + cP2 N q d t u + 1)

def ArithmeticSolutionReduction : Prop :=
  ∀ cI2 cN cP2 : ℕ → ℕ → ℕ → ℕ → ℕ → ℕ, InfinitePlaceLiftExistence cI2 → FinitePlaceLiftExistence cN → MinorRelationExistence cP2 → InitialStageWeightGap → PositiveStageWeightGap →
    NormAndPlaceLogHouseBounds → BoundedPresentationExistence (kappa23_2 cI2 cN cP2)

def kappa24_2 (N d : ℕ) : ℕ := 16 * (d + 1) ^ 2 + (d + 1) * N ^ 2 + (d + 1) * N + 2 * N + d + 3

def kappa25_2 (N q d t _ : ℕ) : ℕ := 8 * (N + 1) * (approxDenominator N q d t + 1) * kappa24_2 N d

def kappa26_2 (N q d t _u : ℕ) : ℕ :=
  discriminantHeightConstant d * (2 + controlCount N q t * d + (d + 2) * maxExponent2 N q t * controlCount N q t + maxExponent2 N q t * controlCount N q t * d +
    controlCount N q t + rankBound2 N t * controlCount N q t * d + rankBound2 N t * d) + N + 1

def kappa27_2 (N q d t u : ℕ) : ℕ := 2 * N.factorial + 64 * (d + 1) ^ 3 * (u + 1) * N

end ArithmeticCore.Roth2.Subspace2
