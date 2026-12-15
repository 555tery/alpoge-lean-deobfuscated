/- Reading edition
States reductions from quadratic field point bounds and sextic curve bounds to the result
that large planar rational distance sets lie, up to four points, on a line or a circle.
-/

module
public import P.Consequences.C.CrossRatioSmallHeightCover
public import P.Consequences.H.HyperellipticSquareProductReduction

@[expose] public section

noncomputable section

namespace ArithmeticResults.HyperellipticHeights

open NumberField Module Polynomial
open ArithmeticResults.Curves2 ArithmeticResults.ConjugateSquareBounds

def BivariateSwapProperties : Prop :=
  ∀ (K : Type) [Field K] (G : K[X][X]),
    (∀ n, DegreeLe2 G n ↔ G.natDegree ≤ n ∧ (Bivariate.swap G).natDegree ≤ n) ∧
      Bivariate.swap (Bivariate.swap G) = G ∧
      (Irreducible G → Irreducible (Bivariate.swap G)) ∧
      ∀ x y : K, (Bivariate.swap G).evalEval x y = G.evalEval y x

def IntegerPolyAsBivariate : Prop :=
  ∀ (K : Type) [Field K] [CharZero K] (P : MvPolynomial (Fin 2) ℤ) (n : ℕ), P ≠ 0 →
    (∀ i, P.degreeOf i ≤ n) → ∃ G : K[X][X], G ≠ 0 ∧ DegreeLe2 G n ∧
      ∀ x y : K, G.evalEval x y = MvPolynomial.aeval ![x, y] P

def ReducibleCurvePointBound : Prop :=
  ∀ (K : Type) [Field K] (Z : Set (K × K)) (n N : ℕ),
    (∀ Q : K[X][X], Irreducible Q → DegreeLe2 Q n →
      {p ∈ Z | Q.evalEval p.1 p.2 = 0}.encard ≤ N) →
    ∀ G : K[X][X], G ≠ 0 → DegreeLe2 G n →
      {p ∈ Z | G.evalEval p.1 p.2 = 0}.encard ≤ (2 * n * N : ℕ)

def ReducibleBoundFromSwap : Prop := BivariateSwapProperties → ReducibleCurvePointBound

def QuantitativeQuadraticFieldBound (B N : ℕ) : Prop :=
  ∀ (K : Type) [Field K] [NumberField K] (σ : K ≃ₐ[ℚ] K) (S : Set K), finrank ℚ K = 2 →
    HasRationalSquareNormDifferences3 σ S → BoundedBilinearIntersections σ S B → S.encard ≤ N

def CombinedCurvePointBoundReduction : Prop :=
  CrossRatioMapProperties → BivariateSwapProperties → IntegerPolyAsBivariate → ReducibleCurvePointBound →
      ∀ B n N N' : ℕ, QuantitativePolynomialCover B n N →
    QuantitativeCurveSquareBound n 2 N' → QuantitativeQuadraticFieldBound B (N + 2 * n * (B + N') + 1)

def SexticGenusTwoPointBound (B : ℕ) : Prop :=
  ∀ f : ℚ[X], f.natDegree = 6 → Squarefree f → (superellipticPoints 2 f).encard ≤ B

def OffAxisPointBound (B : ℕ) : Prop :=
  ∀ S : Set ℂ, HasRationalComplexDistances S → 0 ∈ S → 1 ∈ S → B < {z ∈ S | z.im = 0}.encard →
    {z ∈ S | z.im ≠ 0}.encard ≤ 4

def OffAxisFromSexticBound : Prop := ∀ B : ℕ, SexticGenusTwoPointBound B → OffAxisPointBound B

def CollinearExtensionBound (B : ℕ) : Prop :=
  ∀ S T : Set ℂ, HasRationalComplexDistances S → T ⊆ S → B < T.encard → Collinear ℝ T →
    ∃ T' ⊆ S, (S \ T').encard ≤ 4 ∧ Collinear ℝ T'

def CollinearFromOffAxis : Prop := ∀ B : ℕ, OffAxisPointBound B → CollinearExtensionBound (B + 1)

def LineOrCircleExtension (B : ℕ) : Prop :=
  ∀ S T : Set ℂ, HasRationalComplexDistances S → T ⊆ S → B < T.encard →
    (Collinear ℝ T ∨ EuclideanGeometry.Cospherical T) →
      ∃ T' ⊆ S, (S \ T').encard ≤ 4 ∧ (Collinear ℝ T' ∨ EuclideanGeometry.Cospherical T')

def LineOrCircleFromCollinear : Prop := ∀ B : ℕ, CollinearExtensionBound B → LineOrCircleExtension (B + 1)

def ConicEquationLineOrCircle : Prop :=
  ∀ (α β a b c d : ℂ) (T : Set ℂ), α ≠ 0 → (a, b, c, d) ≠ (0, 0, 0, 0) →
    (∀ z ∈ T, a * (α * z + β) * starRingEnd ℂ (α * z + β) + b * (α * z + β) +
      c * starRingEnd ℂ (α * z + β) + d = 0) → Collinear ℝ T ∨ EuclideanGeometry.Cospherical T

def QuadraticFieldOfInvolution : Prop :=
  ∀ (K : Type) [Field K] [NumberField K] (σ : K ≃ₐ[ℚ] K), (∀ x, σ (σ x) = x) →
    (∀ x, σ x = x → ∃ q : ℚ, x = q) → (∃ x, σ x ≠ x) → finrank ℚ K = 2

def ComplexRationalDistanceBound (N : ℕ) : Prop :=
  ∀ S : Set ℂ, HasRationalComplexDistances S → N < S.encard →
    ∃ T ⊆ S, (S \ T).encard ≤ 4 ∧ (Collinear ℝ T ∨ EuclideanGeometry.Cospherical T)

def ComplexDistanceReduction : Prop :=
  NormalizedRationalDistanceCoordinates → ImaginaryQuadraticFieldRealization → QuadraticFieldOfInvolution →
      ConicEquationLineOrCircle → ∀ B N : ℕ,
    QuantitativeQuadraticFieldBound B N → LineOrCircleExtension B → ComplexRationalDistanceBound (B + N + 1)

def RationalDistanceStructureAt (N : ℕ) : Prop :=
  ∀ S : Set (EuclideanSpace ℝ (Fin 2)), IsRationalDistanceSet S → N < S.encard →
    ∃ T ⊆ S, (S \ T).encard ≤ 4 ∧ (Collinear ℝ T ∨ EuclideanGeometry.Cospherical T)

def SameBoundTransfer : Prop := ∀ N : ℕ, ComplexRationalDistanceBound N → RationalDistanceStructureAt N

def GeneralPositionBoundAt (N : ℕ) : Prop :=
  ∀ S : Set (EuclideanSpace ℝ (Fin 2)), IsRationalDistanceSet S →
    (∀ T ⊆ S, T.encard = 3 → ¬ Collinear ℝ T) →
      (∀ T ⊆ S, T.encard = 4 → ¬ EuclideanGeometry.Cospherical T) → S.encard ≤ N

def BoundTransferWithSevenExtraPoints : Prop :=
  ∀ N : ℕ, RationalDistanceStructureAt N → GeneralPositionBoundAt (N + 7)

end ArithmeticResults.HyperellipticHeights
