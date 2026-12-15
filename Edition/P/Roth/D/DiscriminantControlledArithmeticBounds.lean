/- Reading edition
Formulates discriminant-dependent bounds for approximating archimedean data, finding small
ideal elements, controlling Bézout coefficients and relating algebraic norms to
logarithmic houses.
-/

module
public import P.Roth.S.SubspacePolynomialPresentation
public import P.Arithmetic.H.HeightConductorEliminationFramework

@[expose] public section

noncomputable section
namespace ArithmeticCore.Roth2.Subspace2
open NumberField ArithmeticCore

def discriminantHeightConstant (d : ℕ) : ℕ := 16 * (d + 1) ^ 2

def discriminantHeightBound (F : Type) [Field F] [NumberField F] (d : ℕ) : ℝ :=
  (discriminantHeightConstant d : ℝ) * (1 + Real.log |(discr F : ℝ)|)

def signedMinor {R : Type} [CommRing R] {N : ℕ} (y : Fin (N - 1) → Fin N → R) (j : Fin N) : R :=
  (-1) ^ (j : ℕ) * Matrix.det (Matrix.of fun b i : Fin (N - 1) => y b (skipIndex j i))

def InfinitePlaceMagnitudeApproximation : Prop :=
  ∀ (d : ℕ) (F : Type) [Field F] [NumberField F], Module.finrank ℚ F = d →
  ∀ x : InfinitePlace F → ℝ, (∀ w, 0 ≤ x w) → ∃ θ : 𝓞 F, ∀ w : InfinitePlace F, |w (θ : F) - x w| ≤ Real.exp (discriminantHeightBound F d)

def IntegralApproximationBound : Prop :=
  ∀ (d : ℕ) (F : Type) [Field F] [NumberField F], Module.finrank ℚ F = d →
  ∀ x : F, ∃ β : 𝓞 F, ∀ w : InfinitePlace F, w (x - (β : F)) ≤ Real.exp (discriminantHeightBound F d)

def SmallNonzeroIdealElement : Prop :=
  ∀ (d : ℕ) (F : Type) [Field F] [NumberField F], Module.finrank ℚ F = d →
  ∀ U : Ideal (𝓞 F), U ≠ ⊥ → ∃ u ∈ U, u ≠ 0 ∧
    ∀ w : InfinitePlace F, w (u : F) ≤ Real.exp (discriminantHeightBound F d) * (Ideal.absNorm U : ℝ) ^ ((1 : ℝ) / d)

def BoundedComplementaryProductRepresentation : Prop :=
  ∀ (d : ℕ) (F : Type) [Field F] [NumberField F], Module.finrank ℚ F = d →
  ∀ (ι : Type) [Fintype ι] [DecidableEq ι] (V : ι → 𝓞 F) (x : ℤ), (∀ g, V g ≠ 0) → x ≠ 0 →
    (∀ v : FinitePlace F, ∃ g, v ((x : 𝓞 F) : F) ≤ v ((∏ g' ∈ Finset.univ.erase g, V g' : 𝓞 F) : F)) →
    ∃ A : ι → 𝓞 F, ∑ g, A g * ∏ g' ∈ Finset.univ.erase g, V g' = (x : 𝓞 F) ∧
      ∀ g, HeightElimination.logHouse (A g) ≤ ((d : ℝ) + 2) * ∑ g', HeightElimination.logHouse (V g') +
          integerLogHeight x + ((Fintype.card ι : ℝ) + 1) * discriminantHeightBound F d

def SignedMinorProportionality : Prop :=
  ∀ (N : ℕ) (F : Type) [Field F], 2 ≤ N → ∀ y : Fin (N - 1) → Fin N → F, LinearIndependent F y →
  ∀ ξ : Fin N → F, ξ ≠ 0 → (∀ b, ξ ⬝ᵥ y b = 0) → ∃ μ : F, μ ≠ 0 ∧ ∀ j, signedMinor y j = μ * ξ j

def PairAffineHeightBound : Prop :=
  ∀ (N : ℕ) (F : Type) [Field F] [NumberField F], 2 ≤ N → ∀ ξ : Fin N → F, ξ ≠ 0 →
    ∃ j₁ j₂ : Fin N, j₁ ≠ j₂ ∧ ξ j₁ ≠ 0 ∧ absoluteLogProjectiveHeight ξ ≤ ((N : ℝ) - 1) * absoluteLogProjectiveHeight
        (![ξ j₁, ξ j₂] : Fin 2 → F)

def BoundedShiftedPairFactorization : Prop :=
  ∀ (d : ℕ) (F : Type) [Field F] [NumberField F], Module.finrank ℚ F = d →
  ∀ ξ₁ ξ₂ : 𝓞 F, ξ₁ ≠ 0 →
    ∃ (a cc g s₀ t₀ : 𝓞 F) (M₀ : ℤ) (shiftCoeff2 : ℕ), shiftCoeff2 ≤ d ∧ M₀ ≠ 0 ∧ integerLogHeight M₀ ≤ discriminantHeightBound F d ∧
      (M₀ : 𝓞 F) * ξ₁ = g * a ∧ (M₀ : 𝓞 F) * (ξ₂ + (shiftCoeff2 : 𝓞 F) * ξ₁) = g * cc ∧
      s₀ * a + t₀ * cc = (M₀ : 𝓞 F) ∧ cc ≠ 0 ∧
      (∀ x ∈ [a, cc, s₀, t₀], HeightElimination.logHouse x ≤ absoluteLogProjectiveHeight (![(ξ₁ : F),
          (ξ₂ : F)] : Fin 2 → F) + discriminantHeightBound F d) ∧
      HeightElimination.logHouse g ≤ max (HeightElimination.logHouse ξ₁) (HeightElimination.logHouse ξ₂) + discriminantHeightBound F d ∧
      (d : ℝ) * absoluteLogProjectiveHeight (![(ξ₁ : F), (ξ₂ : F)] : Fin 2 → F) - discriminantHeightBound F d ≤
          Real.log |(Algebra.norm ℤ cc : ℝ)|

def NormAndPlaceLogHouseBounds : Prop :=
  ∀ (d : ℕ) (F : Type) [Field F] [NumberField F], Module.finrank ℚ F = d → ∀ x : 𝓞 F,
    integerLogHeight (Algebra.norm ℤ x) ≤ (d : ℝ) * HeightElimination.logHouse x ∧
    (x ≠ 0 → ∀ w : InfinitePlace F, -(((d : ℝ) - 1) * HeightElimination.logHouse x) ≤ Real.log (w (x : F)))

end ArithmeticCore.Roth2.Subspace2
