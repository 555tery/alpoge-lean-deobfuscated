/- Reading edition
Defines projected lattice minima, Gram–Schmidt bounds, triangular matrix reduction,
fractional ideal approximation, and simultaneous bounds on integral bases and their
coordinates.
-/

import P.NumberFields.D.DiscriminantAndBinaryFormHeightData

noncomputable section
namespace ArithmeticCore.NumberFields
open NumberField Module
open scoped nonZeroDivisors InnerProductSpace

def isTraceFreeDualVector {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] (L : Submodule ℤ E)
    (y : E) : Prop :=
  ∀ x ∈ L, ∃ m : ℤ, ⟪y, x⟫_ℝ = m

def shortLatticeVectorBound : Prop :=
  ∀ (E : Type) [NormedAddCommGroup E] [InnerProductSpace ℝ E] (d : ℕ) (b : Fin d → E), 0 < d →
      LinearIndependent ℝ b →
    ∃ x ∈ Submodule.span ℤ (Set.range b), x ≠ 0 ∧ ‖x‖ ^ d ≤ √d ^ d * ∏ i,
        ‖InnerProductSpace.gramSchmidt ℝ b i‖

def isProjectionReduced {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] {d : ℕ}
    (b : Fin d → E) : Prop :=
  ∀ i, ∀ x ∈ Submodule.span ℤ (Set.range b), x ∉ Submodule.span ℝ (b '' Set.Iio i) →
    ∀ y ∈ Submodule.span ℝ (b '' Set.Iio i), ‖InnerProductSpace.gramSchmidt ℝ b i‖ ≤ ‖x - y‖

def projectionReducedBasisExistence : Prop :=
  ∀ (E : Type) [NormedAddCommGroup E] [InnerProductSpace ℝ E] (d : ℕ) (b : Fin d → E),
      LinearIndependent ℝ b →
    ∃ b' : Fin d → E, LinearIndependent ℝ b' ∧ Submodule.span ℤ (Set.range b') =
        Submodule.span ℤ (Set.range b) ∧
      isProjectionReduced b'

def gramSchmidtDualMinimumBound : Prop :=
  ∀ (E : Type) [NormedAddCommGroup E] [InnerProductSpace ℝ E] (d : ℕ) (b : Fin d → E) (ρ : ℝ),
      LinearIndependent ℝ b →
    isProjectionReduced b → (∀ y ∈ Submodule.span ℝ (Set.range b), y ≠ 0 →
      isTraceFreeDualVector (Submodule.span ℤ (Set.range b)) y → 1 ≤ ρ * ‖y‖) →
    ∀ i, ‖InnerProductSpace.gramSchmidt ℝ b i‖ ≤ d * ρ

def gramSchmidtRatioBound : Prop :=
  ∀ (E : Type) [NormedAddCommGroup E] [InnerProductSpace ℝ E] (d : ℕ) (b : Fin d → E),
      LinearIndependent ℝ b →
    isProjectionReduced b → ∀ i j, i ≤ j → ‖InnerProductSpace.gramSchmidt ℝ b i‖ ≤
      Real.exp (Real.log d * (1 + Real.log d / 2)) * ‖InnerProductSpace.gramSchmidt ℝ b j‖

def latticeRoundingBound : Prop :=
  ∀ (E : Type) [NormedAddCommGroup E] [InnerProductSpace ℝ E] (d : ℕ) (b : Fin d → E),
      LinearIndependent ℝ b →
    ∀ y ∈ Submodule.span ℝ (Set.range b), ∃ x ∈ Submodule.span ℤ (Set.range b),
      ‖y - x‖ ^ 2 ≤ (∑ i, ‖InnerProductSpace.gramSchmidt ℝ b i‖ ^ 2) / 4

def isLowerUnitriangular {R : Type} [Zero R] [One R] {d : ℕ} (N : Matrix (Fin d) (Fin d) R) : Prop :=
  (∀ i, N i i = 1) ∧ ∀ i j, i < j → N i j = 0

def unitriangularReductionBound : Prop :=
  ∀ (d : ℕ) (N : Matrix (Fin d) (Fin d) ℝ), isLowerUnitriangular N → ∃ U : Matrix (Fin d) (Fin d) ℤ,
      isLowerUnitriangular U ∧
    ∀ i j, |(U.map (Int.cast : ℤ → ℝ) * N) i j| ≤ (d : ℝ) ^ Nat.clog 2 d ∧
      |(U.map (Int.cast : ℤ → ℝ) * N)⁻¹ i j| ≤ (d : ℝ) ^ Nat.clog 2 d

section Field
variable (F : Type) [Field F] [NumberField F]

def idealApproximationConstant : ℝ := 2 * (finrank ℚ F : ℝ) ^ 2 * Real.exp (logRootDiscriminant F)

def integralBasisConstant : ℝ := Real.exp (4 * (1 + Real.log (finrank ℚ F)) ^ 2)

structure IntegralBasisBounds (ω : Basis (Fin (finrank ℚ F)) ℤ (𝓞 F)) : Prop where
  house_le_of_places : ∀ j, house ((ω j : 𝓞 F) : F) ≤ integralBasisConstant F * Real.exp (logRootDiscriminant F)
  repr_le_house : ∀ (a : 𝓞 F) i, |(ω.repr a i : ℝ)| ≤ integralBasisConstant F * house (a : F)
end Field

def fractionalIdealApproximation : Prop :=
  ∀ (F : Type) [Field F] [NumberField F] (I : FractionalIdeal (𝓞 F)⁰ F) (N : InfinitePlace F → ℝ),
      I ≠ 0 → (∀ w, 0 < N w) →
    ((FractionalIdeal.absNorm I : ℚ) : ℝ) ≤ ∏ w, N w ^ w.mult → ∀ x : mixedEmbedding.mixedSpace F,
        ∃ u ∈ I,
      ∀ w, mixedEmbedding.normAtPlace w (x - mixedEmbedding F u) ≤ idealApproximationConstant F * N w

def fractionalIdealPlaceBounds : Prop :=
  ∀ (F : Type) [Field F] [NumberField F] (I : FractionalIdeal (𝓞 F)⁰ F) (N : InfinitePlace F → ℝ),
      I ≠ 0 → (∀ w, 0 < N w) →
    ((FractionalIdeal.absNorm I : ℚ) : ℝ) ≤ ∏ w, N w ^ w.mult →
    ∃ u ∈ I, ∀ w : InfinitePlace F, idealApproximationConstant F * N w ≤ w u ∧ w u ≤ 3 * idealApproximationConstant F * N w

def boundedIntegralRemainder : Prop :=
  ∀ (F : Type) [Field F] [NumberField F] (a u : 𝓞 F), u ≠ 0 →
    ∃ c : 𝓞 F, ∀ w : InfinitePlace F, w ((a - c * u : 𝓞 F) : F) ≤ idealApproximationConstant F * w (u : F)

def boundedIntegralBasisExistence : Prop := ∀ (F : Type) [Field F] [NumberField F], ∃ ω, IntegralBasisBounds F ω

def squarefreeMonomialDerivative {R : Type} [CommRing R] {r : ℕ} (s : Fin r → R) (I J : Finset (Fin r)) : R :=
  if I ⊆ J then ∏ i ∈ J \ I, s i else 0

abbrev NonemptySmallSubsets (n r : ℕ) : Type := {I : Finset (Fin r) // 1 ≤ I.card ∧ I.card < n}

end ArithmeticCore.NumberFields
