/- Reading edition
Defines growth function bounds for integral points, coefficient rescaling and Thue
solutions together with the intermediate estimates and implications needed to lift them.
-/

module
public import P.Consequences.I.IntegralPointAndThueBoundStatements
public import P.Consequences.U.UniformCurvePointCountSpecifications

@[expose] public section

noncomputable section
namespace ArithmeticResults.Integral
open NumberField Height Module Polynomial StatementData ArithmeticCore.V.Vojta ArithmeticResults.RelativeHeightBounds
    ArithmeticResults.Curves2

def rationalIntegralPointBoundWith (N : ℕ) : Prop := ∀ a b : ℤ, 4 * a ^ 3 + 27 * b ^ 2 ≠ 0 →
  (∀ p : ℕ, p.Prime → 5 ≤ p → ¬ ((p : ℤ) ^ 4 ∣ a ∧ (p : ℤ) ^ 6 ∣ b)) →
    {P : ℚ × ℚ | P.2 ^ 2 = P.1 ^ 3 + a * P.1 + b ∧
      ∀ p : ℕ, p.Prime → p ∣ P.1.den → (p : ℤ) ∣ 6 * (4 * a ^ 3 + 27 * b ^ 2)}.encard ≤ N

def scalingHeightBoundWith (G : ℕ → ℕ) : Prop := ∀ (F : Type) [Field F] [NumberField F] (a b c : F), c ≠ 0 →
  4 * a ^ 3 + 27 * b ^ 2 ≠ 0 → G 0 < (integralPointsAwayFrom a b c).encard →
    ∃ u : F, u ≠ 0 ∧ ht (u ^ 4 * a) + ht (u ^ 6 * b) ≤ ht c + G (finrank ℚ F) * (1 + Real.log |(discr F : ℝ)|)

def integralPointBoundWith (G : ℕ → ℕ) : Prop := ∀ (F : Type) [Field F] [NumberField F] (a b c : F) (H : ℕ), c ≠ 0 →
  ht c ≤ H → 4 * a ^ 3 + 27 * b ^ 2 ≠ 0 → (integralPointsAwayFrom a b c).encard ≤ G (finrank ℚ F + H)

def UniformPrimitiveThueSolutionBound (G : ℕ → ℕ) : Prop := ∀ n, 3 ≤ n → ∀ (φ : ℤ[X]) (H : ℕ) (m : ℤ),
  IsSquarefreeBinaryForm n (φ.map (Int.castRingHom ℚ)) → (∀ i, |φ.coeff i| ≤ H) →
    {p : ℤ × ℤ | homogeneousEval n φ p.1 p.2 = m ∧ IsCoprime p.1 p.2}.encard ≤ G (n + H) ∧
      (G n * H ^ G n < |m| → {p : ℤ × ℤ | homogeneousEval n φ p.1 p.2 = m ∧ IsCoprime p.1 p.2}.encard ≤ G n)

def numberFieldThueBoundWith (G : ℕ → ℕ) : Prop := ∀ n, 4 ≤ n → ∀ (F : Type) [Field F] [NumberField F] (φ : F[X]) (m : F),
  IsSquarefreeBinaryForm n φ → m ≠ 0 → {p : F × F | homogeneousEval n φ p.1 p.2 = m}.encard ≤ G (n + finrank ℚ F)

def QuantitativeIntegralAndThueBounds : Prop := ∀ G G' : ℕ → ℕ, IteratedLift 1 G G' →
  (UnrestrictedDenseHeightBound G → rationalIntegralPointBoundWith (G' 0) ∧ scalingHeightBoundWith G' ∧
      UniformPrimitiveThueSolutionBound G') ∧
    (BoundedDegreeDenseHeightBound G → integralPointBoundWith G') ∧ (UniformAffineZeroCountBound G → numberFieldThueBoundWith G')

def ExplicitWeightedMassHeightBounds : Prop := ∀ (F : Type) [Field F] [NumberField F] (a b x y : F),
  y ^ 2 = x ^ 3 + a * x + b → 4 * a ^ 3 + 27 * b ^ 2 ≠ 0 →
    ht x + ht y ≤ 100 * (1 + ht a + ht b + weightedPointHeight2 a b x) ∧
      ht ((x / y) ^ 4 * a) + ht ((x / y) ^ 6 * b) ≤ 100 * (1 + weightedPointHeight2 a b x)

def FibreImpliesExplicitSmallMass : Prop := ∀ (N : ℕ → ℕ) (Q : ℕ → ℕ → Prop) (err : ℕ → ℕ → ℝ → ℝ), DenseRelativeHeightBound N Q err →
  ∀ (k : ℕ) (F : Type) [Field F] [NumberField F] (a b c : F) (T : Set (F × F)), Q (10 ^ 4 * (k + 1)) (finrank ℚ F) →
    c ≠ 0 → 4 * a ^ 3 + 27 * b ^ 2 ≠ 0 → (∀ p ∈ T, p.2 ^ 2 = p.1 ^ 3 + a * p.1 + b ∧ ∀ w : FinitePlace F, w 6 = 1 →
      w c = 1 → w a ≤ 1 → w b ≤ 1 → w (4 * a ^ 3 + 27 * b ^ 2) = 1 → w p.1 ≤ 1) →
    (2 * N (10 ^ 4 * (k + 1)) + 20 : ℕ) < T.encard → ∃ p ∈ T, weightedPointHeight2 a b p.1 ≤ (ht a + ht b + ht c) / (k + 1) +
      2 * max 0 (err (10 ^ 4 * (k + 1)) (finrank ℚ F) (Real.log |(discr F : ℝ)|)) + 10

def binaryFormGradientBoundsWith (G : ℕ → ℕ) : Prop := ∀ n, 3 ≤ n → ∀ (φ : ℤ[X]) (H : ℕ),
  IsSquarefreeBinaryForm n (φ.map (Int.castRingHom ℚ)) → (∀ i, |φ.coeff i| ≤ H) → ∃ R : ℤ, R ≠ 0 ∧ |R| ≤ G n * H ^ G n ∧
    ∀ x y : ℤ, (IsCoprime x y → ∀ q : ℤ, q ∣ homogeneousEval (n - 1) φ.derivative x y →
      q ∣ homogeneousEval (n - 1) (n • φ - X * φ.derivative) x y → q ∣ R) ∧
    max |x| |y| ^ (n - 1) ≤ G n * H ^ G n *
      max |homogeneousEval (n - 1) φ.derivative x y| |homogeneousEval (n - 1) (n • φ - X * φ.derivative) x y|

def smallThueSolutionBoundWith (G : ℕ → ℕ) : Prop := ∀ n, 3 ≤ n → ∀ (r : ℕ) (φ : ℤ[X]) (H : ℕ) (m : ℤ) (T : Set (ℤ × ℤ)),
  IsSquarefreeBinaryForm n (φ.map (Int.castRingHom ℚ)) → (∀ i, |φ.coeff i| ≤ H) → m ≠ 0 →
    (∀ p ∈ T, homogeneousEval n φ p.1 p.2 = m ∧ IsCoprime p.1 p.2) → G (n + r) < T.encard →
      ∃ p ∈ T, max |p.1| |p.2| ^ r ≤ G (n + r) * H ^ G (n + r) * |m|

def LocalBoundsImplyExplicitSmallMass : Prop := EllipticLocalEstimates → WeightedMassHeightProperties →
    ExplicitWeightedMassHeightBounds → FibreImpliesExplicitSmallMass
def LiftedRationalAndScalingBounds : Prop := WeightedMassHeightProperties → ExplicitWeightedMassHeightBounds →
    FibreImpliesExplicitSmallMass → ∀ G G' : ℕ → ℕ, Lift G G' →
  DiscriminantAndHeightCountBound G → UnrestrictedDenseHeightBound G → rationalIntegralPointBoundWith (G' 0) ∧ scalingHeightBoundWith G'
def LiftedIntegralPointBound : Prop := WeightedMassHeightProperties → ExplicitWeightedMassHeightBounds →
    FibreImpliesExplicitSmallMass → ∀ G G' : ℕ → ℕ, Lift G G' →
  DiscriminantAndHeightCountBound G → BoundedDegreeDenseHeightBound G → integralPointBoundWith G'
def LiftedBinaryFormGradientBounds : Prop := ∀ G G' : ℕ → ℕ, Lift G G' → binaryFormGradientBoundsWith G'
def LiftedSmallThueSolutionBound : Prop := ∀ G G' : ℕ → ℕ, Lift G G' → binaryFormGradientBoundsWith G →
    UnrestrictedDenseHeightBound G → smallThueSolutionBoundWith G'
def LiftedPrimitiveThueBounds : Prop := ∀ G G' : ℕ → ℕ, Lift G G' → smallThueSolutionBoundWith G → UniformPrimitiveThueSolutionBound G'
def LiftedNumberFieldThueBound : Prop := SuperellipticModelExistence → SuperellipticGenusLowerBound → ∀ G G' : ℕ →
    ℕ, Lift G G' → UniformAffineZeroCountBound G →
  numberFieldThueBoundWith G'

end ArithmeticResults.Integral
