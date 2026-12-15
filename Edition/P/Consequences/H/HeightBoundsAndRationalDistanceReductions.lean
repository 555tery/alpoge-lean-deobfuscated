/- Reading edition
Defines height estimates and reductions connecting powerful polynomial values to root
bounds and rational distance sets to algebraic curves over quadratic fields.
-/

module
public import P.Consequences.R.RationalDistanceAndPowerValueConjectures

@[expose] public section

noncomputable section

namespace ArithmeticResults

open NumberField IsDedekindDomain Module Polynomial StatementData

section Defs

variable {F : Type} [Field F] [NumberField F]

def logDenominatorSupport (y : F) : ℝ :=
  (∑ᶠ (v : HeightOneSpectrum (𝓞 F)) (_ : 1 < v.valuation F y),
    Real.log (Ideal.absNorm v.asIdeal)) / finrank ℚ F

def logSquareDivisorSupport (y : F) : ℝ :=
  (∑ᶠ (v : HeightOneSpectrum (𝓞 F)) (_ : v.valuation F y ≤ WithZero.exp (-2)),
    Real.log (Ideal.absNorm v.asIdeal)) / finrank ℚ F

def HasRationalSquareNormDifferences (τ : F ≃ₐ[ℚ] F) (T : Set F) : Prop :=
  ∀ x ∈ T, ∀ y ∈ T, ∃ q : ℚ, (x - y) * τ (x - y) = (q : F) ^ 2

open scoped Classical in
def pointsAndConjugates (τ : F ≃ₐ[ℚ] F) {n : ℕ} (p : Fin n → F) : Finset F :=
  Finset.univ.image p ∪ Finset.univ.image (fun i => τ (p i))

open scoped Classical in
def distinctMinpolyProduct {n : ℕ} (p : Fin n → F) : ℚ[X] :=
  ∏ m ∈ Finset.univ.image (fun i => minpoly ℚ (p i)), m

def IsSquareNormInterpolationData (τ : F ≃ₐ[ℚ] F) (T : Set F) (p : Fin 100 → F) (P : MvPolynomial (Fin 2) F) :
    Prop :=
  HasRationalSquareNormDifferences τ T ∧ Function.Injective p ∧ (∀ i, p i ∈ T) ∧
    ∀ i, MvPolynomial.eval ![p i, τ (p i)] P = 0

end Defs

def IsPowerfulAwayFrom (D m : ℤ) : Prop :=
  ∀ p : ℕ, p.Prime → (p : ℤ) ∣ m → ¬ (p : ℤ) ∣ D → (p : ℤ) ^ 2 ∣ m

def HasPowerfulValuesAwayFromDiscr (g : ℤ[X]) (J : ℕ) : Prop :=
  ∀ i < J, g.eval (i : ℤ) ≠ 0 ∧ IsPowerfulAwayFrom g.discr (g.eval (i : ℤ))

def initialSegmentPolynomial (J : ℕ) : ℚ[X] := ∏ i ∈ Finset.range J, (X - C (i : ℚ))

def SquareDivisorSupportHeightBound : Prop :=
  ∀ (F : Type) [Field F] [NumberField F] (y : F), y ≠ 0 → logSquareDivisorSupport y ≤ ht y / 2

def DenominatorSupportHeightBound : Prop :=
  ∀ (F : Type) [Field F] [NumberField F] (y : F), logDenominatorSupport y ≤ ht y

def IntegerNumeratorSupportBound : Prop :=
  ∀ (F : Type) [Field F] [NumberField F] (n : ℤ), n ≠ 0 →
    logNumeratorSupport (n : F) ≤ Real.log |(n : ℝ)|

def HeightSubBound : Prop :=
  ∀ (F : Type) [Field F] [NumberField F] (x y : F), ht (x - y) ≤ ht x + ht y + Real.log 2

def NatCastHeightBound : Prop :=
  ∀ (F : Type) [Field F] [NumberField F] (n : ℕ), ht (n : F) ≤ Real.log (n + 1)

def HeightNonneg : Prop :=
  ∀ (F : Type) [Field F] [NumberField F] (x : F), 0 ≤ ht x

def EmbeddingLogNormHeightBound : Prop :=
  ∀ (F : Type) [Field F] [NumberField F]
      (φ : F →+* ℂ) (x : F), Real.log (max 1 ‖φ x‖) ≤ finrank ℚ F * ht x

def HeightAutomorphismInvariant : Prop :=
  ∀ (F : Type) [Field F] [NumberField F] (τ : F ≃ₐ[ℚ] F) (x : F), ht (τ x) = ht x

def BivariateEvalHeightBound : Prop :=
  ∀ (F : Type) [Field F] [NumberField F] (P : MvPolynomial (Fin 2) F), ∃ C : ℝ, ∀ z w : F,
    ht (MvPolynomial.eval ![z, w] P) ≤ P.totalDegree * (ht z + ht w) + C

def PowerfulValueRootValuationBound : Prop :=
  ∀ (F : Type) [Field F] [NumberField F]
      (g : ℤ[X]) (x : F) (i : ℤ) (v : HeightOneSpectrum (𝓞 F)), g.Monic → aeval x g = 0 →
    g.eval i ≠ 0 → IsPowerfulAwayFrom g.discr (g.eval i) → v.valuation F (x - (i : F)) < 1 →
      v.valuation F (g.discr : F) = 1 → v.valuation F (x - (i : F)) ≤ WithZero.exp (-2)

def InitialSegmentSeparableDegree : Prop :=
  ∀ J : ℕ, (initialSegmentPolynomial J).Separable ∧ (initialSegmentPolynomial J).natDegree = J

def PowerfulValuesTruncCountBound : Prop :=
  ∀ (F : Type) [Field F] [NumberField F]
      (g : ℤ[X]) (x : F) (J : ℕ), g.Monic → g.discr ≠ 0 → aeval x g = 0 →
    HasPowerfulValuesAwayFromDiscr g J →
    truncCount2 (initialSegmentPolynomial J) x ≤
      Real.log |(g.discr : ℝ)| + ∑ i ∈ Finset.range J, ht (x - (i : F)) / 2

def TruncCountFromSupportBounds : Prop :=
  SquareDivisorSupportHeightBound → IntegerNumeratorSupportBound → PowerfulValueRootValuationBound → PowerfulValuesTruncCountBound

def PowerfulValuesRootHeightBound : Prop :=
  ∀ d J : ℕ, ∃ C : ℝ, ∀ (F : Type) [Field F] [NumberField F],
    finrank ℚ F = d → ∀ (g : ℤ[X]) (x : F), g.Monic → g.discr ≠ 0 →
    aeval x g = 0 → HasPowerfulValuesAwayFromDiscr g J → ((J : ℝ) / 2 - 2) * ht x ≤
      Real.log |(g.discr : ℝ)| + Real.log |(NumberField.discr F : ℝ)| / d + C

def RootHeightFromTruncCount : Prop :=
  UniformSeparablePolynomialHeightBound → InitialSegmentSeparableDegree → PowerfulValuesTruncCountBound →
      HeightSubBound → NatCastHeightBound →
    PowerfulValuesRootHeightBound

def FieldDiscrFromGeneratorBound : Prop :=
  ∀ (F : Type) [Field F] [NumberField F] (x : F) (B : ℝ), 1 ≤ B → IsIntegral ℤ x →
    IntermediateField.adjoin ℚ ({x} : Set F) = ⊤ →
    (∀ φ : F →+* ℂ, ‖φ x‖ ≤ B) →
      Real.log |(NumberField.discr F : ℝ)| ≤
        finrank ℚ F * ((finrank ℚ F : ℝ) - 1) * Real.log (2 * B)

def PolynomialDiscrFromRootBound : Prop :=
  ∀ (g : ℤ[X]) (B : ℝ), g.Monic → 1 ≤ B →
    (∀ z : ℂ, aeval z g = 0 → ‖z‖ ≤ B) →
    Real.log |(g.discr : ℝ)| ≤ g.natDegree * ((g.natDegree : ℝ) - 1) * Real.log (2 * B)

def UniformRootBoundInBoundedDegree : Prop :=
  ∀ r : ℕ, ∃ J : ℕ, ∃ B : ℝ, ∀ g : ℤ[X], g.Monic → g.natDegree ≤ r →
    g.discr ≠ 0 →
    HasPowerfulValuesAwayFromDiscr g J → ∀ z : ℂ, aeval z g = 0 → ‖z‖ ≤ B

def RootBoundOfAuxiliaryHypotheses : Prop :=
  PowerfulValuesRootHeightBound → EmbeddingLogNormHeightBound → HeightNonneg → FieldDiscrFromGeneratorBound →
    PolynomialDiscrFromRootBound →
    UniformRootBoundInBoundedDegree

def FiniteMonicPolynomialsOfBoundedRoots : Prop :=
  ∀ (r : ℕ) (B : ℝ),
    {g : ℤ[X] | g.Monic ∧ g.natDegree ≤ r ∧
      ∀ z : ℂ, aeval z g = 0 → ‖z‖ ≤ B}.Finite

def DiscrTranslationInvariant : Prop := ∀ (g : ℤ[X]) (k : ℤ), (g.comp (X + C k)).discr = g.discr

def SeparableIffDiscrNeZero : Prop :=
  ∀ f : ℤ[X], f.Monic → ((f.map (Int.castRingHom ℚ)).Separable ↔ f.discr ≠ 0)

def SeparableValueRunFromRootBound : Prop :=
  UniformRootBoundInBoundedDegree → FiniteMonicPolynomialsOfBoundedRoots → DiscrTranslationInvariant →
      SeparableIffDiscrNeZero → NoLongPowerfulValueRuns

def ValueRunFromSeparableCase : Prop := SeparableIffDiscrNeZero → NoLongPowerfulValueRuns → SquaresSecondDifferenceRigidity

def ExistsSquarefreeMonicPart : Prop :=
  ∀ f : ℤ[X], f.Monic → 1 ≤ f.natDegree →
    ∃ g : ℤ[X], g.Monic ∧ 1 ≤ g.natDegree ∧
    g.discr ≠ 0 ∧ g ∣ f ∧ f ∣ g ^ f.natDegree

def PowerValueGivesPowerfulPart : Prop :=
  ∀ (r : ℕ) (f g : ℤ[X]) (k y : ℤ), g.Monic → 2 ≤ g.natDegree → g.discr ≠ 0 →
    f.natDegree = r → g ∣ f → f ∣ g ^ r → f.eval k = y ^ r → f.eval k ≠ 0 →
      IsPowerfulAwayFrom g.discr (g.eval k)

def PowerValueRunFromSquarefreePart : Prop :=
  UniformRootBoundInBoundedDegree → FiniteMonicPolynomialsOfBoundedRoots → DiscrTranslationInvariant →
      ExistsSquarefreeMonicPart → PowerValueGivesPowerfulPart →
    PerfectPowerValuesRigidity

def HasRationalComplexDistances (S : Set ℂ) : Prop :=
  ∀ z ∈ S, ∀ w ∈ S, ∃ q : ℚ, ‖z - w‖ = (q : ℝ)

def ComplexRationalDistanceCurve : Prop :=
  ∀ S : Set ℂ, HasRationalComplexDistances S → ∃ P : MvPolynomial (Fin 2) ℝ, P ≠ 0 ∧
    ∀ z ∈ S, MvPolynomial.eval ![z.re, z.im] P = 0

def CollinearOrImaginaryQuadraticSimilarity : Prop :=
  ∀ S : Set ℂ, HasRationalComplexDistances S →
    (∃ P : MvPolynomial (Fin 2) ℝ, P ≠ 0 ∧ P.totalDegree ≤ 1 ∧
      ∀ z ∈ S, MvPolynomial.eval ![z.re, z.im] P = 0) ∨
    ∃ (K : IntermediateField ℚ ℂ) (a b : ℂ), finrank ℚ K = 2 ∧ a ≠ 0 ∧
      (∀ x ∈ K, starRingEnd ℂ x ∈ K) ∧ (∃ x ∈ K, starRingEnd ℂ x ≠ x) ∧
      (∀ z ∈ S, a * z + b ∈ K) ∧
      ∀ z ∈ S, ∀ w ∈ S,
        ∃ q : ℚ, a * (z - w) * starRingEnd ℂ (a * (z - w)) = (q : ℂ) ^ 2

def QuadraticSquareNormCurve : Prop :=
  ∀ (F : Type) [Field F] [NumberField F],
    finrank ℚ F = 2 → ∀ τ : F ≃ₐ[ℚ] F, τ ≠ AlgEquiv.refl → ∀ T : Set F,
    HasRationalSquareNormDifferences τ T → ∃ P : MvPolynomial (Fin 2) F, P ≠ 0 ∧
      ∀ x ∈ T, MvPolynomial.eval ![x, τ x] P = 0

def ComplexCurveFromQuadraticReduction : Prop := CollinearOrImaginaryQuadraticSimilarity → QuadraticSquareNormCurve →
    ComplexRationalDistanceCurve

def PlaneCurveFromComplexCurve : Prop := ComplexRationalDistanceCurve → RationalDistanceSetsAlgebraic

def PlaneDistanceConsequenceFromCurve : Prop := RationalDistanceSetsAlgebraic → RationalDistanceSetsNotDense

def HundredPointDegreeThirteenCurve : Prop :=
  ∀ (F : Type) [Field F] (s : Finset (F × F)), s.card ≤ 100 → ∃ P : MvPolynomial (Fin 2) F,
    P ≠ 0 ∧ P.totalDegree ≤ 13 ∧ ∀ p ∈ s, MvPolynomial.eval ![p.1, p.2] P = 0

def QuadraticMinpolyProductFactorization : Prop :=
  ∀ (F : Type) [Field F] [NumberField F],
    finrank ℚ F = 2 → ∀ τ : F ≃ₐ[ℚ] F, τ ≠ AlgEquiv.refl →
    ∀ (n : ℕ) (p : Fin n → F),
    (distinctMinpolyProduct p).Separable ∧ (distinctMinpolyProduct p).natDegree = (pointsAndConjugates τ p).card ∧
      ∀ z : F, aeval z (distinctMinpolyProduct p) = ∏ ρ ∈ pointsAndConjugates τ p, (z - ρ)

def ConjugateNonunitAtSimpleZero : Prop :=
  ∀ (F : Type) [Field F] [NumberField F]
      (τ : F ≃ₐ[ℚ] F) (v : HeightOneSpectrum (𝓞 F)) (w : F) (q : ℚ),
    w * τ w = (q : F) ^ 2 → v.valuation F w = WithZero.exp (-1) → v.valuation F (τ w) ≠ 1

def BivariateEvalCongruenceAtRoot : Prop :=
  ∀ (F : Type) [Field F] [NumberField F]
      (P : MvPolynomial (Fin 2) F) (v : HeightOneSpectrum (𝓞 F)) (a b a' b' : F),
    (∀ m, v.valuation F (P.coeff m) ≤ 1) → v.valuation F a ≤ 1 → v.valuation F b ≤ 1 →
      v.valuation F a' ≤ 1 → v.valuation F b' ≤ 1 → v.valuation F (a - a') < 1 →
        v.valuation F (b - b') < 1 → MvPolynomial.eval ![a', b'] P = 0 →
          v.valuation F (MvPolynomial.eval ![a, b] P) < 1

open scoped Classical in
def ReciprocalDifferenceHeights : Prop :=
  ∀ (F : Type) [Field F] [NumberField F], finrank ℚ F = 2 →
    ∀ τ : F ≃ₐ[ℚ] F, τ ≠ AlgEquiv.refl →
    ∀ (T : Set F) (p : Fin 100 → F) (P : MvPolynomial (Fin 2) F), IsSquareNormInterpolationData τ T p P →
      ∃ C : ℝ, ∀ z ∈ T, (∀ i, z ≠ p i ∧ z ≠ τ (p i)) → MvPolynomial.eval ![z, τ z] P ≠ 0 →
        truncCount2 (distinctMinpolyProduct p) z ≤ logDenominatorSupport z + logDenominatorSupport (τ z) +
          logNumeratorSupport (MvPolynomial.eval ![z, τ z] P) + ∑ i, ht (z - p i) / 2 +
            ∑ ρ ∈ pointsAndConjugates τ p \ Finset.univ.image p, ht (z - ρ) + C

def SquareNormCountFromLocalBounds : Prop :=
  SquareDivisorSupportHeightBound → NumeratorSupportHeightBound → ConjugateNonunitAtSimpleZero → BivariateEvalCongruenceAtRoot →
    QuadraticMinpolyProductFactorization → ReciprocalDifferenceHeights

def HeightBoundOffInterpolatingCurve : Prop :=
  ∀ (F : Type) [Field F] [NumberField F], finrank ℚ F = 2 →
    ∀ τ : F ≃ₐ[ℚ] F, τ ≠ AlgEquiv.refl →
    ∀ (T : Set F) (p : Fin 100 → F) (P : MvPolynomial (Fin 2) F), IsSquareNormInterpolationData τ T p P →
      P.totalDegree ≤ 13 → ∃ C : ℝ, ∀ z ∈ T, (∀ i, z ≠ p i ∧ z ≠ τ (p i)) →
        MvPolynomial.eval ![z, τ z] P ≠ 0 → ht z ≤ C

def OffCurveHeightFromCountBounds : Prop :=
  AllQuadraticFieldsSatisfy → ReciprocalDifferenceHeights → QuadraticMinpolyProductFactorization →
      DenominatorSupportHeightBound → NumeratorSupportHeightBound →
    BivariateEvalHeightBound → HeightAutomorphismInvariant → HeightSubBound → HeightNonneg → HeightBoundOffInterpolatingCurve

def QuadraticCurveFromOffCurveHeight : Prop := HundredPointDegreeThirteenCurve → HeightBoundOffInterpolatingCurve →
    QuadraticSquareNormCurve

end ArithmeticResults
