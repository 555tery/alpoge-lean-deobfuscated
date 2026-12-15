/- Reading edition
Defines local multiplicities and formulates reductions from height estimates to four-point
algebraic relations and from sextic finiteness to bounds on points outside lines and
circles.
-/

module
public import P.Consequences.R.RationalDistanceConjecturesAndCounting
public import P.Consequences.H.HeightBoundsAndRationalDistanceReductions

@[expose] public section

noncomputable section

namespace ArithmeticResults.AuxiliaryLemmas

open NumberField IsDedekindDomain Module Polynomial StatementData

section Defs

variable {F : Type} [Field F] [NumberField F]

def numeratorMultiplicity (v : HeightOneSpectrum (𝓞 F)) (y : F) : ℕ :=
  (-WithZero.log (v.valuation F y)).toNat

def poleOrder (v : HeightOneSpectrum (𝓞 F)) (y : F) : ℕ :=
  (WithZero.log (v.valuation F y)).toNat

def poleHeight (y : F) : ℝ :=
  (∑ᶠ v : HeightOneSpectrum (𝓞 F), (poleOrder v y : ℝ) * Real.log (Ideal.absNorm v.asIdeal)) /
    finrank ℚ F

def countingHeight (y : F) : ℝ :=
  (∑ᶠ v : HeightOneSpectrum (𝓞 F), (numeratorMultiplicity v y : ℝ) * Real.log (Ideal.absNorm v.asIdeal)) /
    finrank ℚ F

def IsIntegralSeparatedPair {M : ℕ} (v : HeightOneSpectrum (𝓞 F)) (p q : Fin M → F) : Prop :=
  (∀ i, v.valuation F (p i) ≤ 1) ∧ (∀ i, v.valuation F (q i) ≤ 1) ∧
    (∀ i j, i ≠ j → v.valuation F (p i - p j) = 1) ∧ ∀ i j, i ≠ j → v.valuation F (q i - q j) = 1

end Defs

def complexLine (a b c : ℝ) : Set ℂ := {z | a * z.re + b * z.im = c}

def PrimeLogHeightBounds : Prop :=
  ∀ (F : Type) [Field F] [NumberField F] (y : F),
    poleHeight y ≤ ht y ∧ (y ≠ 0 → countingHeight y ≤ ht y)

def SquarePairLocalMultiplicityBound : Prop :=
  ∀ (F : Type) [Field F] [NumberField F] (M : ℕ) (p q : Fin M → F)
      (v : HeightOneSpectrum (𝓞 F)) (z w : F),
    1 ≤ M → IsIntegralSeparatedPair v p q → (∀ i, z ≠ p i) → (∀ i, w ≠ q i) →
      (∀ i, ∃ r : F, (z - p i) * (w - q i) = r ^ 2) →
      (1 < v.valuation F z ∨ 1 < v.valuation F w ∨ (∃ i, v.valuation F (z - p i) < 1) ∨
        ∃ i, v.valuation F (w - q i) < 1) →
      2 ≤ ∑ i, numeratorMultiplicity v (z - p i) + poleOrder v z + ∑ i, numeratorMultiplicity v (w - q i) + poleOrder v w

open scoped Classical in
def SquarePairTruncatedCountBound : Prop :=
  ∀ (F : Type) [Field F] [NumberField F] (M : ℕ) (p q : Fin M → F), 1 ≤ M →
    Function.Injective p → Function.Injective q → ∃ C : ℝ, ∀ z w : F,
      (∀ i, z ≠ p i) → (∀ i, w ≠ q i) → (∀ i, ∃ r : F, (z - p i) * (w - q i) = r ^ 2) →
        pairTruncCount (Finset.univ.image p) (Finset.univ.image q) z w ≤
          ((∑ i, ht (z - p i)) + ht z + (∑ i, ht (w - q i)) + ht w) / 2 + C

def LocalBoundsToSquarePairCount : Prop := PrimeLogHeightBounds → SquarePairLocalMultiplicityBound → SquarePairTruncatedCountBound

def FourPointHeightOffHypersurface : Prop :=
  ∀ (F : Type) [Field F] [NumberField F], HeightInequalityStatement F → ∀ (τ : F ≃ₐ[ℚ] F) (p : Fin 4 → F),
    Function.Injective p → ∃ (G : MvPolynomial (Fin 2) F) (B : ℝ), G ≠ 0 ∧ ∀ z : F,
      (∀ i, z ≠ p i) → (∀ i, ∃ r : F, (z - p i) * τ (z - p i) = r ^ 2) →
        MvPolynomial.eval ![z, τ z] G ≠ 0 → ht z ≤ B

def SquarePairCountToFourPointHeight : Prop :=
  SquarePairTruncatedCountBound → ArithmeticResults.HeightAutomorphismInvariant → ArithmeticResults.HeightSubBound →
      FourPointHeightOffHypersurface

def FourPointConjugateRelation : Prop :=
  ∀ (F : Type) [Field F] [NumberField F], HeightInequalityStatement F → ∀ (τ : F ≃ₐ[ℚ] F) (p : Fin 4 → F),
    Function.Injective p → ∃ G : MvPolynomial (Fin 2) F, G ≠ 0 ∧ ∀ z : F,
      (∀ i, ∃ r : F, (z - p i) * τ (z - p i) = r ^ 2) → MvPolynomial.eval ![z, τ z] G = 0

def FourPointHeightToConjugateRelation : Prop := FourPointHeightOffHypersurface → FourPointConjugateRelation

def GaussianQuadraticFieldExists : Prop :=
  ∃ (F : Type) (_ : Field F) (_ : NumberField F), finrank ℚ F = 2 ∧
    ∃ (τ : F ≃ₐ[ℚ] F) (j : F), j ^ 2 = -1 ∧ τ j = -j

def GaussianPolynomialDescent : Prop :=
  ∀ (F : Type) [Field F] [NumberField F], finrank ℚ F = 2 → ∀ (τ : F ≃ₐ[ℚ] F) (j : F),
    j ^ 2 = -1 → τ j = -j → ∀ G : MvPolynomial (Fin 2) F, G ≠ 0 →
      ∃ Q : MvPolynomial (Fin 2) ℚ, Q ≠ 0 ∧ ∀ x y : ℚ,
        MvPolynomial.eval ![(x : F) + j * y, τ ((x : F) + j * y)] G = 0 →
          MvPolynomial.eval ![x, y] Q = 0

def GaussianDescentToRationalLocus : Prop :=
  GaussianQuadraticFieldExists → GaussianPolynomialDescent → FourPointConjugateRelation → QuadraticCountToRationalLocus

def RationalLocusToRealLocus : Prop := FourPointRationalLocus → FourPointRealLocus

def RealLocusToUnitSquareLocus : Prop := FourPointRealLocus → UnitSquareRationalDistanceLocus

def SexticSquareValuesFinite : Prop :=
  ∀ f : ℚ[X], f.Separable → f.natDegree = 6 → {x : ℚ | ∃ y : ℚ, f.eval x = y ^ 2}.Finite

def ImpliesSexticFiniteness : Prop := RadicalHeightBound → SexticSquareValuesFinite

def RealAxisOutlierBound : Prop :=
  ∀ S : Set ℂ, ArithmeticResults.HasRationalComplexDistances S → 0 ∈ S → 1 ∈ S →
    {z ∈ S | z.im = 0}.Infinite → {z ∈ S | z.im ≠ 0}.encard ≤ 4

def SexticFinitenessToAxisOutliers : Prop := SexticSquareValuesFinite → RealAxisOutlierBound

def ComplexLineOutlierBound : Prop :=
  ∀ S : Set ℂ, ArithmeticResults.HasRationalComplexDistances S → ∀ a b c : ℝ, (a ≠ 0 ∨ b ≠ 0) →
    (S ∩ complexLine a b c).Infinite → (S \ complexLine a b c).encard ≤ 4

def AxisToComplexLineOutliers : Prop := RealAxisOutlierBound → ComplexLineOutlierBound

def ComplexCircleOutlierBound : Prop :=
  ∀ S : Set ℂ, ArithmeticResults.HasRationalComplexDistances S → ∀ (c : ℂ) (r : ℝ), 0 < r →
    (S ∩ Metric.sphere c r).Infinite → (S \ Metric.sphere c r).encard ≤ 4

def ComplexLineToCircleOutliers : Prop := ComplexLineOutlierBound → ComplexCircleOutlierBound

def ComplexToEuclideanOutlierBounds : Prop :=
  ComplexLineOutlierBound → ComplexCircleOutlierBound → EuclideanLineOutlierBound ∧ EuclideanCircleOutlierBound

end ArithmeticResults.AuxiliaryLemmas
