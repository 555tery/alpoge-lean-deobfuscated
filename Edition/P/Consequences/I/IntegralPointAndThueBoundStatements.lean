/- Reading edition
Defines integral point sets, homogenized polynomial evaluations, uniform counting and
height bounds, and the hypotheses connecting them to curve models and differential
estimates.
-/

module
public import P.Consequences.C.CurveSpecializationAndHeightReductions

@[expose] public section

noncomputable section
namespace ArithmeticResults.Integral
open NumberField Height Module Polynomial ArithmeticCore.V StatementData ArithmeticResults.Curves2

section Defs
variable {F : Type} [Field F] [NumberField F]

def IsIntegralAtGoodReductionAwayFrom (a b c x : F) : Prop := ∀ (w : FinitePlace F) (u : F), w 6 = 1 → w c = 1 → w (u ^ 4 * a) ≤ 1 →
  w (u ^ 6 * b) ≤ 1 → w (u ^ 12 * (4 * a ^ 3 + 27 * b ^ 2)) = 1 → w (u ^ 2 * x) ≤ 1

def integralPointsAwayFrom (a b c : F) : Set (F × F) := {p | p.2 ^ 2 = p.1 ^ 3 + a * p.1 + b ∧
    IsIntegralAtGoodReductionAwayFrom a b c p.1}

def weightedPointHeight2 (a b x : F) : ℝ := logHeight ![x ^ 6, a ^ 3, b ^ 2] / (12 * finrank ℚ F)

def homogeneousEval {R : Type} [CommRing R] (n : ℕ) (φ : R[X]) (x y : R) : R :=
  ∑ i ∈ Finset.range (n + 1), φ.coeff i * x ^ i * y ^ (n - i)

def IsSquarefreeBinaryForm {k : Type} [Field k] (n : ℕ) (φ : k[X]) : Prop :=
  Squarefree φ ∧ (φ.natDegree = n ∨ φ.natDegree + 1 = n)
end Defs

def RationalIntegralPointBound : Prop := ∃ N : ℕ, ∀ a b : ℤ, 4 * a ^ 3 + 27 * b ^ 2 ≠ 0 →
  (∀ p : ℕ, p.Prime → 5 ≤ p → ¬ ((p : ℤ) ^ 4 ∣ a ∧ (p : ℤ) ^ 6 ∣ b)) →
    {P : ℚ × ℚ | P.2 ^ 2 = P.1 ^ 3 + a * P.1 + b ∧
      ∀ p : ℕ, p.Prime → p ∣ P.1.den → (p : ℤ) ∣ 6 * (4 * a ^ 3 + 27 * b ^ 2)}.encard ≤ N

def FixedFieldIntegralPointBound : Prop := ∀ (F : Type) [Field F] [NumberField F] (c : F), c ≠ 0 → ∃ N : ℕ, ∀ a b : F,
  4 * a ^ 3 + 27 * b ^ 2 ≠ 0 → (integralPointsAwayFrom a b c).encard ≤ N

def ManyPointsScalingHeightBound : Prop := ∃ N : ℕ, ∀ d, ∃ C : ℝ, ∀ (F : Type) [Field F] [NumberField F], finrank ℚ F = d →
  ∀ a b c : F, c ≠ 0 → 4 * a ^ 3 + 27 * b ^ 2 ≠ 0 → N < (integralPointsAwayFrom a b c).encard →
    ∃ u : F, u ≠ 0 ∧ ht (u ^ 4 * a) + ht (u ^ 6 * b) ≤ ht c + C * (1 + Real.log |(discr F : ℝ)|)

def FixedDegreeIntegralPointBound : Prop := ∀ d c : ℕ, c ≠ 0 → ∃ N : ℕ, ∀ (F : Type) [Field F] [NumberField F], finrank ℚ F = d →
  ∀ a b : F, 4 * a ^ 3 + 27 * b ^ 2 ≠ 0 → (integralPointsAwayFrom a b (c : F)).encard ≤ N

def LargeValueThueBound : Prop := ∀ n, 3 ≤ n → ∃ N C : ℕ, ∀ (φ : ℤ[X]) (H : ℕ) (m : ℤ),
  IsSquarefreeBinaryForm n (φ.map (Int.castRingHom ℚ)) → (∀ i, |φ.coeff i| ≤ H) → C * H ^ C < |m| →
    {p : ℤ × ℤ | homogeneousEval n φ p.1 p.2 = m ∧ IsCoprime p.1 p.2}.encard ≤ N

def FixedFormThueBound : Prop := ∀ n, 3 ≤ n → ∀ φ : ℤ[X], IsSquarefreeBinaryForm n (φ.map (Int.castRingHom ℚ)) → ∃ N : ℕ,
  ∀ m : ℤ, {p : ℤ × ℤ | homogeneousEval n φ p.1 p.2 = m ∧ IsCoprime p.1 p.2}.encard ≤ N

def NumberFieldThueBound : Prop := ∀ n, 4 ≤ n → ∀ d, ∃ N : ℕ, ∀ (F : Type) [Field F] [NumberField F], finrank ℚ F = d →
  ∀ (φ : F[X]) (m : F), IsSquarefreeBinaryForm n φ → m ≠ 0 → {p : F × F | homogeneousEval n φ p.1 p.2 = m}.encard ≤ N

def IntegralAndThueCorollaries : Prop :=
  ((LogJacobianHeightBound3 {1} fun C L => C * (1 + L)) → RationalIntegralPointBound ∧ LargeValueThueBound ∧ FixedFormThueBound) ∧
  ((∀ d, LogJacobianHeightBound3 {d} fun C L => C * (1 + L)) → FixedFieldIntegralPointBound) ∧
  ((LogJacobianHeightBound3 Set.univ fun C L => C * (1 + L)) → ManyPointsScalingHeightBound) ∧
  ((∀ d, LogJacobianHeightBound3 {d} fun C L => L + C) → FixedDegreeIntegralPointBound) ∧ (PlaneModelZeroCountBound →
      NumberFieldThueBound)

def SuperellipticModelExistence : Prop := ∀ (k : Type) [Field k] [CharZero k] (n : ℕ) (φ : k[X]) (m : k), 0 < n → m ≠ 0 →
  Squarefree φ → 0 < φ.natDegree → ∃ (K : Type) (_ : Field K) (_ : Algebra k K) (t y : K) (D : Derivation k K K),
    IsCurveFunctionField k K ∧ importedIsModel (C (C m) * X ^ n - C φ) t y ∧ D t = 1

def SuperellipticGenusLowerBound : Prop := ∀ (k K : Type) [Field k] [CharZero k] [Field K] [Algebra k K] (n : ℕ) (φ : k[X]) (m : k)
  (t y : K), 4 ≤ n → m ≠ 0 → IsSquarefreeBinaryForm n φ → IsCurveFunctionField k K → importedIsModel (C (C m) * X ^ n - C φ) t y →
    2 ≤ genus2 k K

def EllipticLocalEstimates : Prop := ∀ (F : Type) [Field F] [CharZero F] (w : AbsoluteValue F ℝ) (a b x y : F),
  y ^ 2 = x ^ 3 + a * x + b → x ≠ 0 → y ≠ 0 → 3 * x ^ 2 + a ≠ 0 →
    (∀ μ : ℝ, w (y / x) ≤ μ → w ((3 * x ^ 2 + a) / 2 / y) ≤ μ → w (3 * x * y / ((3 * x ^ 2 + a) / 2)) ≤ μ →
      IsLocallyBounded w 1 (3 * x) (μ ^ 2) ∧ IsLocallyBounded w 3 (3 * a) (μ ^ 4) ∧ IsLocallyBounded w 13 (27 * b) (μ ^ 6)) ∧
    (IsNonarchimedean w → w 6 = 1 → w a ≤ 1 → w b ≤ 1 → w x ≤ 1 → w (4 * a ^ 3 + 27 * b ^ 2) = 1 →
      (w y = 1 ∧ (w x = 1 ∨ w (x + 1) = 1)) ∨ (w ((3 * x ^ 2 + a) / 2) = 1 ∧ w (y + 1) = 1))

def WeightedMassHeightProperties : Prop := ∃ C : ℝ, 0 ≤ C ∧ ∀ (F : Type) [Field F] [NumberField F] (a b x y : F),
  y ^ 2 = x ^ 3 + a * x + b → 4 * a ^ 3 + 27 * b ^ 2 ≠ 0 →
    0 ≤ weightedPointHeight2 a b x ∧ ht x + ht y ≤ C * (1 + ht a + ht b + weightedPointHeight2 a b x) ∧
    (∀ u : F, u ≠ 0 → weightedPointHeight2 (u ^ 4 * a) (u ^ 6 * b) (u ^ 2 * x) = weightedPointHeight2 a b x) ∧
    ht ((x / y) ^ 4 * a) + ht ((x / y) ^ 6 * b) ≤ C * (1 + weightedPointHeight2 a b x) ∧
    ∀ (E : Type) [Field E] [NumberField E] (f : F →+* E), weightedPointHeight2 (f a) (f b) (f x) = weightedPointHeight2 a b x

def SmallWeightedMassPointBound (𝒟 : Set ℕ) (err : ℝ → ℝ → ℝ) : Prop := ∀ η > (0 : ℝ), ∃ N : ℕ, ∀ d ∈ 𝒟, ∃ C : ℝ,
  ∀ (F : Type) [Field F] [NumberField F] (a b c : F) (T : Set (F × F)), finrank ℚ F = d → c ≠ 0 →
    4 * a ^ 3 + 27 * b ^ 2 ≠ 0 → (∀ p ∈ T, p.2 ^ 2 = p.1 ^ 3 + a * p.1 + b ∧ ∀ w : FinitePlace F, w 6 = 1 →
      w c = 1 → w a ≤ 1 → w b ≤ 1 → w (4 * a ^ 3 + 27 * b ^ 2) = 1 → w p.1 ≤ 1) → N < T.encard →
      ∃ p ∈ T, weightedPointHeight2 a b p.1 ≤ η * (ht a + ht b + ht c + max 0 (err C (Real.log |(discr F : ℝ)|))) + N

def BinaryFormGradientBounds : Prop := ∀ n, 3 ≤ n → ∃ C : ℕ, ∀ (φ : ℤ[X]) (H : ℕ), IsSquarefreeBinaryForm n (φ.map (Int.castRingHom ℚ)) →
  (∀ i, |φ.coeff i| ≤ H) → ∃ R : ℤ, R ≠ 0 ∧ |R| ≤ C * H ^ C ∧ ∀ x y : ℤ,
    (IsCoprime x y → ∀ q : ℤ, q ∣ homogeneousEval (n - 1) φ.derivative x y →
      q ∣ homogeneousEval (n - 1) (n • φ - X * φ.derivative) x y → q ∣ R) ∧
    max |x| |y| ^ (n - 1) ≤ C * H ^ C *
      max |homogeneousEval (n - 1) φ.derivative x y| |homogeneousEval (n - 1) (n • φ - X * φ.derivative) x y|

def SmallPrimitiveThueSolutionBound : Prop := ∀ n, 3 ≤ n → ∀ r : ℕ, ∃ N : ℕ, ∀ (φ : ℤ[X]) (H : ℕ) (m : ℤ) (T : Set (ℤ × ℤ)),
  IsSquarefreeBinaryForm n (φ.map (Int.castRingHom ℚ)) → (∀ i, |φ.coeff i| ≤ H) → m ≠ 0 →
    (∀ p ∈ T, homogeneousEval n φ p.1 p.2 = m ∧ IsCoprime p.1 p.2) → N < T.encard →
      ∃ p ∈ T, max |p.1| |p.2| ^ r ≤ N * H ^ N * |m|

def FormBoundsImplySuperellipticGenus : Prop := RegularDualBasisExistence → DifferentialBasisProperties →
    TraceDualCriterion → SuperellipticGenusLowerBound
def TowerImpliesSmallMassPoint : Prop := HasBoundedFibers → SuperellipticModelExistence →
    IndependentCurveCopiesExistence → SimultaneousPointSpecialization → SmallHeight.GeneratedFieldHeightBound →
    EllipticLocalEstimates →
  WeightedMassHeightProperties → ∀ 𝒟 err, (∀ L, 0 ≤ L → Monotone fun C => err C L) → TowerConstants2 𝒟 err →
      SmallWeightedMassPointBound 𝒟 err
def SmallMassImpliesFixedFieldBound : Prop := WeightedMassHeightProperties → NumberFieldHeightFacts →
    ∀ d, (SmallWeightedMassPointBound {d} fun C L => C * (1 + L)) →
  ∀ (F : Type) [Field F] [NumberField F] (c : F), finrank ℚ F = d → c ≠ 0 → ∃ N : ℕ, ∀ a b : F,
    4 * a ^ 3 + 27 * b ^ 2 ≠ 0 → (integralPointsAwayFrom a b c).encard ≤ N
def RationalAwayBoundImpliesPointBound : Prop :=
  (∃ N : ℕ, ∀ a b : ℚ, 4 * a ^ 3 + 27 * b ^ 2 ≠ 0 → (integralPointsAwayFrom a b 1).encard ≤ N) → RationalIntegralPointBound
def SmallMassImpliesScalingBound : Prop := WeightedMassHeightProperties → (SmallWeightedMassPointBound Set.univ fun C L =>
    C * (1 + L)) → ManyPointsScalingHeightBound
def SmallMassImpliesFixedDegreeBound : Prop := WeightedMassHeightProperties → NumberFieldHeightFacts → (∀ d,
    SmallWeightedMassPointBound {d} fun C L => L + C) → FixedDegreeIntegralPointBound
def TowerImpliesSmallThueSolution : Prop := HasBoundedFibers → SuperellipticModelExistence →
    IndependentCurveCopiesExistence → SimultaneousPointSpecialization → SmallHeight.GeneratedFieldHeightBound →
    BinaryFormGradientBounds →
  (TowerConstants2 {1} fun C L => C * (1 + L)) → SmallPrimitiveThueSolutionBound
def SmallThueBoundImpliesLargeAndFixedBounds : Prop := SmallPrimitiveThueSolutionBound → LargeValueThueBound ∧ FixedFormThueBound
def CurveBoundImpliesNumberFieldThue : Prop := SuperellipticModelExistence → SuperellipticGenusLowerBound →
    PlaneModelZeroCountBound → NumberFieldThueBound

end ArithmeticResults.Integral
