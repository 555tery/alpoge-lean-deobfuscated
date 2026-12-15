/- Reading edition
Defines a covering of integral points by four types of sets and specifies how their
counting estimates combine into an explicit uniform bound.
-/

module
public import P.Arithmetic.C.CurveIntegralPointCellDecomposition
public import P.Consequences.C.CurvePointCountingCorollaries

@[expose] public section

noncomputable section
namespace ArithmeticCore.IntegralPointCounting2.CoverCaseAnalysis
open MvPolynomial ArithmeticCore.V.Vojta ArithmeticResults.RelativeHeightBounds

def BinaryFormLevelCountBound (K : ℕ → ℕ) : Prop := ∀ n D : ℕ, D ≤ n → ∀ X ≥ (1 : ℝ), ∀ (q : MvPolynomial (Fin 2) ℤ) (h : ℤ)
  (T : Finset (Fin 2 → ℤ)), q.IsHomogeneous D → h ≠ 0 → (∀ a, |(q.coeff a : ℝ)| ≤ X) →
    (¬ ∃ c a b : ℚ, map (Int.castRingHom ℚ) q = C c * (C a * MvPolynomial.X 0 + C b * MvPolynomial.X 1) ^ D) →
    (∀ z ∈ T, (∀ i, |(z i : ℝ)| ≤ X) ∧ eval z q = h) → (T.card : ℝ) ≤ K n * X ^ (1 / (n + 1) : ℝ)

def EllipticRationalPointCountBound (K : ℕ → ℕ) : Prop := ∀ n : ℕ, ∀ X ≥ (1 : ℝ), ∀ (a b : ℤ) (T : Finset (ℚ × ℚ)),
  4 * a ^ 3 + 27 * b ^ 2 ≠ 0 → |(a : ℝ)| ≤ X → |(b : ℝ)| ≤ X →
    (∀ z ∈ T, |(z.1.num : ℝ)| ≤ X ∧ (z.1.den : ℝ) ≤ X ∧ z.2 ^ 2 = z.1 ^ 3 + a * z.1 + b) →
      (T.card : ℝ) ≤ K n * X ^ (1 / (n + 1) : ℝ)

def HigherGenusRationalPointBound (U : ℕ → ℕ) : Prop := ∀ (n : ℕ) (K : Type) [Field K] [Algebra ℚ K] (P : Polynomial (Polynomial ℚ))
  (t y : K), ArithmeticResults.Curves2.IsCurveFunctionField ℚ K → 2 ≤ ArithmeticResults.Curves2.genus2 ℚ K →
      ArithmeticResults.Curves2.importedIsModel P t y →
    ArithmeticResults.Curves2.DegreeLe2 P n → P.IsPrimitive → {p : ℚ × ℚ | P.evalEval p.1 p.2 = 0}.encard ≤ U n

section HasWeightedChartVolume
variable {m : ℕ}

def SmallCardinalityPiece (N : ℕ) (S : Finset (Fin m → ℤ)) : Prop := S.card ≤ N

def BinaryFormPiece (N g : ℕ) (X : ℝ) (S : Finset (Fin m → ℤ)) : Prop :=
  ∃ (D : ℕ) (q : MvPolynomial (Fin 2) ℤ) (H : Finset ℤ) (φ : (Fin m → ℤ) → Fin 2 → ℤ), D ≤ N ∧
    q.IsHomogeneous D ∧ (∀ a, |(q.coeff a : ℝ)| ≤ X ^ N) ∧
    (¬ ∃ c a b : ℚ, map (Int.castRingHom ℚ) q = C c * (C a * MvPolynomial.X 0 + C b * MvPolynomial.X 1) ^ D) ∧ 0 ∉ H ∧
    (H.card : ℝ) ≤ N * X ^ (1 / (2 * (g + 1)) : ℝ) ∧
    (∀ x ∈ S, (∀ i, |(φ x i : ℝ)| ≤ X ^ N) ∧ eval (φ x) q ∈ H) ∧ ∀ w, (S.filter fun x => φ x = w).card ≤ N

def EllipticCurvePiece (N : ℕ) (X : ℝ) (S : Finset (Fin m → ℤ)) : Prop :=
  ∃ (a b : ℤ) (φ : (Fin m → ℤ) → ℚ × ℚ), 4 * a ^ 3 + 27 * b ^ 2 ≠ 0 ∧ |(a : ℝ)| ≤ X ^ N ∧ |(b : ℝ)| ≤ X ^ N ∧
    (∀ x ∈ S, |((φ x).1.num : ℝ)| ≤ X ^ N ∧ ((φ x).1.den : ℝ) ≤ X ^ N ∧
      (φ x).2 ^ 2 = (φ x).1 ^ 3 + a * (φ x).1 + b) ∧ ∀ w, (S.filter fun x => φ x = w).card ≤ N

def HigherGenusPiece (N : ℕ) (S : Finset (Fin m → ℤ)) : Prop :=
  ∃ (K : Type) (_ : Field K) (_ : Algebra ℚ K) (P : Polynomial (Polynomial ℚ)) (t y : K) (φ : (Fin m → ℤ) → ℚ × ℚ),
    ArithmeticResults.Curves2.IsCurveFunctionField ℚ K ∧ 2 ≤ ArithmeticResults.Curves2.genus2 ℚ K ∧
        ArithmeticResults.Curves2.importedIsModel P t y ∧
    ArithmeticResults.Curves2.DegreeLe2 P N ∧ P.IsPrimitive ∧ (∀ x ∈ S, P.evalEval (φ x).1 (φ x).2 = 0) ∧
    ∀ w, (S.filter fun x => φ x = w).card ≤ N

end HasWeightedChartVolume

def IntegralPointCover (M : ℕ → ℕ) : Prop := ∀ n m : ℕ, m ≤ n → ∀ X ≥ (1 : ℝ), ∀ (I : Set (MvPolynomial (Fin m) ℚ))
  (T : Finset (Fin m → ℤ)), (∀ F ∈ I, F.totalDegree ≤ n) →
    ringKrullDim (MvPolynomial (Fin m) ℚ ⧸ Ideal.span I) ≤ 1 →
    (∀ x ∈ T, (∀ i, |(x i : ℝ)| ≤ X) ∧ (∀ F ∈ I, aeval (fun i => (x i : ℚ)) F = 0) ∧
      ¬ CellDecomposition.LiesOnPolynomialCurve I x) →
    ∃ P : Fin (M n) → Finset (Fin m → ℤ), T ⊆ Finset.univ.biUnion P ∧ ∀ j,
      SmallCardinalityPiece (M n) (P j) ∨ BinaryFormPiece (M n) n X (P j) ∨ EllipticCurvePiece (M n) X (P j) ∨
          HigherGenusPiece (M n) (P j)

def coverCaseBound (M K₀ K₁ U : ℕ → ℕ) (n : ℕ) : ℕ :=
  M n * (M n + M n * (M n * K₀ (2 * (n + 1) * M n)) + M n * K₁ ((n + 1) * M n) + M n * U (M n))

def RationalCaseBound : Prop := ∀ (K₀ : ℕ → ℕ) (m N g : ℕ) (X : ℝ) (S : Finset (Fin m → ℤ)), BinaryFormLevelCountBound K₀ →
  1 ≤ X → BinaryFormPiece N g X S → (S.card : ℝ) ≤ N * (N * K₀ (2 * (g + 1) * N)) * X ^ (1 / (g + 1) : ℝ)

def EllipticCaseBound : Prop := ∀ (K₁ : ℕ → ℕ) (m N g : ℕ) (X : ℝ) (S : Finset (Fin m → ℤ)), EllipticRationalPointCountBound K₁ →
  1 ≤ X → EllipticCurvePiece N X S → (S.card : ℝ) ≤ N * K₁ ((g + 1) * N) * X ^ (1 / (g + 1) : ℝ)

def HigherGenusCaseBound : Prop := ∀ (U : ℕ → ℕ) (m N : ℕ) (S : Finset (Fin m → ℤ)), HigherGenusRationalPointBound U →
  HigherGenusPiece N S → S.card ≤ N * U N

def IntegralPointBoundFromCover : Prop := ∀ M K₀ K₁ U : ℕ → ℕ, IntegralPointCover M → BinaryFormLevelCountBound K₀ →
  EllipticRationalPointCountBound K₁ → HigherGenusRationalPointBound U → CellDecomposition.IntegralPointBound (coverCaseBound M K₀ K₁ U)

def BinaryFormBoundFromLift : Prop := ∀ G G', Lift G G' → UnrestrictedDenseHeightBound G → BinaryFormLevelCountBound G'

def EllipticBoundFromLift : Prop := ∀ G G', Lift G G' → UnrestrictedDenseHeightBound G → EllipticRationalPointCountBound G'

end ArithmeticCore.IntegralPointCounting2.CoverCaseAnalysis
