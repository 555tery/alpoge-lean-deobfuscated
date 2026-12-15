/- Reading edition
States cross-ratio invariance, auxiliary polynomial construction, discriminant and height
counting estimates, and a Vojta-type inequality, combining them to cover quadratic
rational distance sets by few low-height cross-ratio points.
-/

module
public import P.Consequences.R.RationalDistanceStructureReductions

@[expose] public section

noncomputable section

namespace ArithmeticResults.HyperellipticHeights

open NumberField IsDedekindDomain Module Real StatementData
open ArithmeticResults.QuadraticModelGenusFormula ArithmeticResults.ConjugateSquareBounds

def CrossRatioHeightBound : Prop :=
  ∀ (K : Type) [Field K] [NumberField K] (a b c z : K), a ≠ b → a ≠ c → b ≠ c → z ≠ c →
    ht z ≤ ht (crossRatio2 a b c z) + 4 * (1 + ht a + ht b + ht c)

def CrossRatioMapProperties : Prop :=
  ∀ (K : Type) [Field K] [NumberField K] (σ : K ≃ₐ[ℚ] K) (S : Set K) (a b c : K),
    a ≠ b → a ≠ c → b ≠ c → Set.InjOn (crossRatio2 a b c) {c}ᶜ ∧
      (∀ a' b' c' z, a' ≠ c → b' ≠ c → c' ≠ c → z ≠ c →
        crossRatio2 (crossRatio2 a b c a') (crossRatio2 a b c b') (crossRatio2 a b c c') (crossRatio2 a b c z) =
          crossRatio2 a' b' c' z) ∧
      (a ∈ S → b ∈ S → c ∈ S → HasRationalSquareNormDifferences3 σ S → HasRationalSquareNormDifferences3 σ
          (crossRatio2 a b c '' (S \ {c}))) ∧
      ∀ B, BoundedBilinearIntersections σ S B → BoundedBilinearIntersections σ (crossRatio2 a b c '' (S \ {c})) B

def HouseAndDenominatorBound : Prop :=
  ∀ (K : Type) [Field K] [NumberField K] (x : K), house x ≤ Height.mulHeight₁ x ∧
    ∃ D : ℕ, 0 < D ∧ IsIntegral ℤ ((D : K) * x) ∧ (D : ℝ) ≤ Height.mulHeight₁ x

def PolynomialValueHeightBound : Prop :=
  ∀ (K : Type) [Field K] [NumberField K] (P : MvPolynomial (Fin 2) ℤ) (a : ℕ) (L : ℝ) (z w : K),
    1 ≤ L → (∀ i, P.degreeOf i ≤ a) → (∀ μ, |(P.coeff μ : ℝ)| ≤ L) →
      ht (MvPolynomial.aeval ![z, w] P) ≤ a * (ht z + ht w) + log (((a : ℝ) + 1) ^ 2 * L)

def AuxiliaryPolynomialExists2 : Prop :=
  ∀ a M : ℕ, 4 * M ≤ (a + 1) ^ 2 → ∀ (K : Type) [Field K] [NumberField K] (σ : K ≃ₐ[ℚ] K)
    (e : Fin M → K) (J : ℝ), finrank ℚ K = 2 → 0 ≤ J → (∀ i, ht (e i) ≤ J) →
      ∃ P : MvPolynomial (Fin 2) ℤ, P ≠ 0 ∧ (∀ i, P.degreeOf i ≤ a) ∧
        (∀ i, MvPolynomial.aeval ![e i, σ (e i)] P = 0) ∧
        ∀ z : K, ht (MvPolynomial.aeval ![z, σ z] P) ≤ 12 * a * (ht z + J) + (4 * a + 1)

def AuxiliaryPolynomialReduction : Prop := HouseAndDenominatorBound → PolynomialValueHeightBound → AuxiliaryPolynomialExists2

def DiscriminantHeightBound4 : Prop :=
  ∀ (K : Type) [Field K] [NumberField K] (x : K), finrank ℚ K = 2 → (∀ q : ℚ, x ≠ q) →
    log |(discr K : ℝ)| ≤ 8 * ht x + 2

def DiscriminantBoundFromHouse : Prop := HouseAndDenominatorBound → DiscriminantHeightBound4

def quadraticHeightCount (j : ℕ) : ℕ := 30 * 9 ^ (7 * j)

def BoundedHeightCount3 : Prop :=
  ∀ (j : ℕ) (K : Type) [Field K] [NumberField K], finrank ℚ K = 2 →
    {z : K | ht z ≤ j}.encard ≤ quadraticHeightCount j

def HeightCountFromHouse : Prop := HouseAndDenominatorBound → BoundedHeightCount3

def VojtaInequalityAt (N k d t n C : ℕ) : Prop :=
  ∀ (L : Type) [Field L] [NumberField L], finrank ℚ L = d → ∀ e : Fin N → L, DistinctNonzeroRoots e →
    ∃ G : MvPolynomial (Fin k) L, G ≠ 0 ∧ G.totalDegree ≤ n ∧ ∀ x : Fin k → L,
      (∀ i a, x i ≠ e a) → MvPolynomial.eval x G ≠ 0 →
        ∑ i, normalizedLogHeight (invDiffVector e (x i)) ≤ exceptionalPlaceSum e x +
          1 / ((t : ℝ) + 1) * normalizedLogHeight (configurationCoordinates e x) + (log |(discr L : ℝ)| / d + C)

def VojtaFromSharpError : Prop :=
  VojtaTypeInequality sharpError → ∀ N k d t : ℕ, ∃ n C : ℕ, VojtaInequalityAt N k d t n C

def BadPlaceDecomposition : Prop :=
  ∀ (L : Type) [Field L] [NumberField L] (N k : ℕ) (e e' : Fin N → L) (x : Fin k → L),
    DistinctNonzeroRoots e → DistinctNonzeroRoots e' → (∀ i a, x i ≠ e a) →
      exceptionalPlaceSum e x ≤ badPlaceSum e + badPlaceSum e' +
          ∑ i, (normalizedLogHeight (invDiffVector e (x i)) - heightMinusMass e e' (x i)) ∧
        normalizedLogHeight (configurationCoordinates e x) ≤ rootHeightSum e + ∑ i, ht (x i)

def BadPlaceSumBound : Prop :=
  ∀ (L : Type) [Field L] [NumberField L] (N : ℕ) (e : Fin N → L), DistinctNonzeroRoots e →
    badPlaceSum e ≤ (4 * N + 2) * rootHeightSum e + 2 * N ^ 2

def QuantitativeSmallExcessSelection (M d t R C : ℕ) : Prop :=
  ∀ (K : Type) [Field K] [NumberField K] (e e' : Fin M → K) (T : Set K), finrank ℚ K = d →
    DistinctNonzeroRoots e → DistinctNonzeroRoots e' → R < T.encard → ∃ x ∈ T, (∀ a, x ≠ e a) ∧
      heightMinusMass e e' x ≤ 1 / ((t : ℝ) + 1) *
        (ht x + rootHeightSum e + rootHeightSum e' + log |(discr K : ℝ)|) + C

def DegreeAndConstantBoundReduction : Prop :=
  BadPlaceDecomposition → BadPlaceSumBound → ∀ M d t n C : ℕ,
    VojtaInequalityAt M ((4 * M + 3) * (t + 1)) d t n C →
      QuantitativeSmallExcessSelection M d t (n + M) (4 * M ^ 2 + C)

def SmallHeightCoverAt (B M n R C : ℕ) : Prop :=
  ∀ (K : Type) [Field K] [NumberField K] (σ : K ≃ₐ[ℚ] K) (S : Set K) (e : Fin M → K) (J : ℝ),
    finrank ℚ K = 2 → HasRationalSquareNormDifferences3 σ S → BoundedBilinearIntersections σ S B →
        DistinctNonzeroRoots e → (∀ i, e i ∈ S) →
      1 ≤ J → (∀ i, ht (e i) ≤ J) →
        ∃ P : MvPolynomial (Fin 2) ℤ, P ≠ 0 ∧ (∀ i, P.degreeOf i ≤ n) ∧
          {z ∈ S | MvPolynomial.aeval ![z, σ z] P ≠ 0 ∧ ¬ ((∀ i, z ≠ e i) ∧
            ∃ a b c, a ≠ b ∧ a ≠ c ∧ b ≠ c ∧
              ht (crossRatio2 (e a) (e b) (e c) z) ≤ (ht z + J) / 68 + C)}.encard ≤ R

def SmallHeightCoverReduction : Prop :=
  AuxiliaryPolynomialExists2 → SimpleMassEvaluationBound → CrossRatioHeightSelection → DiscriminantHeightBound4 → ∀ B m t R C : ℕ,
    B < m ^ 2 → 10200 ≤ m → 136 * (2 * m ^ 2 + 10) ≤ t + 1 → QuantitativeSmallExcessSelection (m ^ 2) 2 t R C →
      SmallHeightCoverAt B (m ^ 2) (2 * m) R (C + 10)

def QuantitativePolynomialCover (B n N : ℕ) : Prop :=
  ∀ (K : Type) [Field K] [NumberField K] (σ : K ≃ₐ[ℚ] K) (S : Set K), finrank ℚ K = 2 →
    HasRationalSquareNormDifferences3 σ S → BoundedBilinearIntersections σ S B → N < S.encard →
      ∃ a ∈ S, ∃ b ∈ S, ∃ c ∈ S, a ≠ b ∧ a ≠ c ∧ b ≠ c ∧ ∃ P : MvPolynomial (Fin 2) ℤ, P ≠ 0 ∧
        (∀ i, P.degreeOf i ≤ n) ∧
        {z ∈ crossRatio2 a b c '' (S \ {c}) | MvPolynomial.aeval ![z, σ z] P ≠ 0}.encard ≤ N

def coverCardinalityBound (M R C : ℕ) : ℕ := R + M ^ 4 + quadraticHeightCount (138 * C + 136) + M + 3

def CrossRatioCurveBoundReduction : Prop :=
  CrossRatioHeightBound → CrossRatioMapProperties → BoundedHeightCount3 → ∀ B M n R C : ℕ,
    SmallHeightCoverAt B M n R C → QuantitativePolynomialCover B n (coverCardinalityBound M R C)

end ArithmeticResults.HyperellipticHeights
