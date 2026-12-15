/- Reading edition
Defines polynomial height inequalities, reductions through rational roots and polynomial
composition, and implications for radicals, powerful values, rational approximation and
Diophantine finiteness.
-/

module
public import P.Consequences.G.GapPrincipleAndRadicalHeightStatements
public import P.AdditionalResults.U.UniformNumberFieldAbcStatements

@[expose] public section

noncomputable section

namespace ArithmeticResults

open NumberField IsDedekindDomain Real Module Polynomial StatementData

def UniformToPolynomialHeight : Prop := Uniform3 → SeparableGapPrincipleUniform

def UniformAbcToPolynomialBound : Prop := UniformNumberFieldAbc → UniformSeparablePolynomialHeightBound

def FieldAbcToPolynomialHeight : Prop := ∀ (F : Type) [Field F] [NumberField F], FieldAbcHeightBound F → FieldGapPrincipleAll F

def PolynomialHeightToBinaryRadical : Prop := SeparableGapPrincipleUniform → RadicalHeightBound

def AbcHeightAt (F : Type) [Field F] [NumberField F] (δ B : ℝ) : Prop :=
  ∀ y : F, y ≠ 0 → y ≠ 1 → ht y ≤ (1 + δ) * (logarithmicRadical2 y + B)

def PolynomialHeightTransfer (f : ℚ[X]) : Prop :=
  ∀ ε > (0 : ℝ), ∃ δ > (0 : ℝ), ∃ C : ℝ,
    ∀ (F : Type) [Field F] [NumberField F] (B : ℝ), AbcHeightAt F δ B → PolynomialHeightBound2 F f ε (B + C)

def SeparablePolynomialHeightTransfer : Prop := ∀ f : ℚ[X], f.Separable → PolynomialHeightTransfer f

def logNumeratorSupport {F : Type} [Field F] [NumberField F] (y : F) : ℝ :=
  (∑ᶠ (v : HeightOneSpectrum (𝓞 F)) (_ : v.valuation F y < 1), log (Ideal.absNorm v.asIdeal)) / finrank ℚ F

def nonrationalRootCount (f : ℚ[X]) : ℕ := {z : ℂ | aeval z f = 0 ∧ ∀ q : ℚ, (q : ℂ) ≠ z}.ncard

def AbcConstantLowerBound : Prop :=
  ∀ (F : Type) [Field F] [NumberField F] (δ B : ℝ), 0 ≤ δ → AbcHeightAt F δ B → -log 2 ≤ B

def NumeratorSupportHeightBound : Prop :=
  ∀ (F : Type) [Field F] [NumberField F] (y : F), y ≠ 0 → logNumeratorSupport y ≤ ht y

def RationalFunctionHeightEstimate : Prop :=
  ∀ p q : ℚ[X], IsCoprime p q → ∃ c : ℝ, ∀ (F : Type) [Field F] [NumberField F] (x : F), aeval x q ≠ 0 →
    |ht (aeval x p / aeval x q) - ((max p.natDegree q.natDegree : ℕ) : ℝ) * ht x| ≤ c

def IntegerSupportLogBound : Prop :=
  ∀ (F : Type) [Field F] [NumberField F] (n : ℕ), n ≠ 0 →
    (∑ᶠ (v : HeightOneSpectrum (𝓞 F)) (_ : (n : 𝓞 F) ∈ v.asIdeal), log (Ideal.absNorm v.asIdeal)) / finrank ℚ F
      ≤ log n

def PolynomialHeightDivisorTransfer : Prop :=
  ∀ f g : ℚ[X], f ≠ 0 → g ∣ f → ∀ ε : ℝ, ∃ C : ℝ, ∀ (F : Type) [Field F] [NumberField F] (B : ℝ),
    -log 2 ≤ B → PolynomialHeightBound2 F f ε B → PolynomialHeightBound2 F g ε (B + C)

def BalancedLinearFactorProducts : Prop :=
  ∀ l : Finset ℚ, 2 ≤ l.card → ∃ a c : ℚ → ℕ, (∀ i ∈ l, a i = 0 ∨ c i = 0) ∧
    (∏ i ∈ l, (X - Polynomial.C i) ^ a i).natDegree = (∏ i ∈ l, (X - Polynomial.C i) ^ c i).natDegree ∧
    (∏ i ∈ l, (X - Polynomial.C i) ^ a i) ≠ ∏ i ∈ l, (X - Polynomial.C i) ^ c i ∧
    ((∏ i ∈ l, (X - Polynomial.C i) ^ a i) - ∏ i ∈ l, (X - Polynomial.C i) ^ c i).natDegree + l.card =
      (∏ i ∈ l, (X - Polynomial.C i) ^ a i).natDegree + 1

def SplitPolynomialHeightTransfer : Prop :=
  ∀ (c : ℚ) (l : Finset ℚ), c ≠ 0 → PolynomialHeightTransfer (Polynomial.C c * ∏ i ∈ l, (X - Polynomial.C i))

def CriticalValueFactorization : Prop :=
  ∀ p g : ℚ[X], 1 ≤ p.natDegree → g.Separable → (∀ z : ℂ, aeval z (derivative p) = 0 → aeval (aeval z p) g = 0) →
    ∃ G : ℚ[X], g.comp p = derivative p * G ∧ G.Separable ∧ ∃ N : ℕ, g.comp p ∣ G ^ N

def CompositionHeightTransfer : Prop :=
  ∀ p g G : ℚ[X], 1 ≤ p.natDegree → g.comp p = derivative p * G → G ≠ 0 → (∃ N : ℕ, g.comp p ∣ G ^ N) →
    PolynomialHeightTransfer g → PolynomialHeightTransfer G

def RationalRootFactorization : Prop :=
  ∀ f : ℚ[X], f.Separable → nonrationalRootCount f = 0 →
    ∃ (c : ℚ) (l : Finset ℚ), c ≠ 0 ∧ f = Polynomial.C c * ∏ i ∈ l, (X - Polynomial.C i)

def NonrationalRootReduction : Prop :=
  ∀ f : ℚ[X], f.Separable → 0 < nonrationalRootCount f → ∃ p g G : ℚ[X], 1 ≤ p.natDegree ∧ g.Separable ∧
    nonrationalRootCount g < nonrationalRootCount f ∧ g.comp p = derivative p * G ∧ G ≠ 0 ∧
    (∃ N : ℕ, g.comp p ∣ G ^ N) ∧ f ∣ G

def SplitTransferOfHeightEstimates : Prop :=
  NumeratorSupportHeightBound → RationalFunctionHeightEstimate → IntegerSupportLogBound → AbcConstantLowerBound → BalancedLinearFactorProducts → SplitPolynomialHeightTransfer

def DivisorTransferOfHeightEstimates : Prop := NumeratorSupportHeightBound → RationalFunctionHeightEstimate → IntegerSupportLogBound → PolynomialHeightDivisorTransfer

def CompositionTransferOfEstimates : Prop :=
  NumeratorSupportHeightBound → RationalFunctionHeightEstimate → IntegerSupportLogBound → AbcConstantLowerBound → CompositionHeightTransfer

def RootReductionOfCriticalFactorization : Prop := CriticalValueFactorization → NonrationalRootReduction

def SeparableTransferOfRootReduction : Prop :=
  AbcConstantLowerBound → PolynomialHeightDivisorTransfer → SplitPolynomialHeightTransfer → CompositionHeightTransfer → RationalRootFactorization → NonrationalRootReduction → SeparablePolynomialHeightTransfer

def UniformReductionOfSeparableTransfer : Prop := SeparablePolynomialHeightTransfer → UniformToPolynomialHeight

def UniformAbcOfSeparableTransfer : Prop := SeparablePolynomialHeightTransfer → UniformAbcToPolynomialBound

def FieldReductionOfSeparableTransfer : Prop := SeparablePolynomialHeightTransfer → FieldAbcToPolynomialHeight

def IsPowerful (m : ℤ) : Prop := ∀ p : ℕ, p.Prime → (p : ℤ) ∣ m → (p : ℤ) ^ 2 ∣ m

def largestPrimeFactor (m : ℕ) : ℕ := m.primeFactors.sup id

def simpleComplexRootCount (f : ℤ[X]) : ℕ :=
  {z : ℂ | (f.map (Int.castRingHom ℂ)).rootMultiplicity z = 1}.ncard

def BinaryFormRadicalLowerBound : Prop :=
  ∀ f : ℤ[X], (f.map (Int.castRingHom ℚ)).Separable → ∀ ε > (0 : ℝ), ∃ c > (0 : ℝ), ∀ a b : ℤ, IsCoprime a b →
    homogenizedEval2 f a b ≠ 0 →
      c * max |(a : ℝ)| |(b : ℝ)| ^ ((f.natDegree : ℝ) - 2 - ε) ≤ (abcRadical (homogenizedEval2 f a b).natAbs : ℝ)

def PolynomialValueRadicalLowerBound : Prop :=
  ∀ f : ℤ[X], (f.map (Int.castRingHom ℚ)).Separable → ∀ ε > (0 : ℝ), ∃ c > (0 : ℝ), ∀ n : ℤ, n ≠ 0 →
    f.eval n ≠ 0 → c * |(n : ℝ)| ^ ((f.natDegree : ℝ) - 1 - ε) ≤ (abcRadical (f.eval n).natAbs : ℝ)

def LargestPrimeFactorLowerBound : Prop :=
  ∀ f : ℤ[X], (f.map (Int.castRingHom ℚ)).Separable → 2 ≤ f.natDegree → ∃ c > (0 : ℝ), ∃ N : ℕ, ∀ n : ℤ,
    (N : ℤ) ≤ |n| → c * log |(n : ℝ)| ≤ (largestPrimeFactor (f.eval n).natAbs : ℝ)

def PowerfulPolynomialValuesFinite : Prop :=
  ∀ f : ℤ[X], 3 ≤ simpleComplexRootCount f → {n : ℤ | f.eval n ≠ 0 ∧ IsPowerful (f.eval n)}.Finite

def PowerfulFiveTermProgressionsFinite : Prop :=
  {q : ℤ × ℤ | q.2 ≠ 0 ∧ IsCoprime q.1 q.2 ∧ ∀ k : ℕ, k < 5 → q.1 + k * q.2 ≠ 0 ∧ IsPowerful (q.1 + k * q.2)}.Finite

def AlgebraicIrrationalApproximation : Prop :=
  ∀ α : ℝ, IsAlgebraic ℚ α → Irrational α → ∀ ε > (0 : ℝ), ∃ c > (0 : ℝ), ∀ (a : ℤ) (b : ℕ), 0 < b →
    c / (b : ℝ) ^ (2 + ε) ≤ |α - a / b|

def WeightedPolynomialPointsFinite (F : Type) [Field F] [NumberField F] : Prop :=
  ∀ (ι : Type) [Fintype ι] (f : ι → ℚ[X]) (m : ι → ℕ) (S : Finset (HeightOneSpectrum (𝓞 F))),
    (∀ i, (f i).Separable) → Pairwise (fun i j => IsCoprime (f i) (f j)) → (∀ i, 1 ≤ m i) →
    2 < ∑ i, ((f i).natDegree : ℝ) * (1 - 1 / (m i : ℝ)) →
    {x : F | ∀ v : HeightOneSpectrum (𝓞 F), v ∉ S → v.valuation F x ≤ 1 → ∀ i,
      v.valuation F (aeval x (f i)) = 1 ∨ v.valuation F (aeval x (f i)) ≤ WithZero.exp (-(m i : ℤ))}.Finite

def IsEqualGeometricSumSolution (x y m n : ℕ) : Prop :=
  2 ≤ x ∧ x < y ∧ 3 ≤ n ∧ n < m ∧ ∑ i ∈ Finset.range m, x ^ i = ∑ i ∈ Finset.range n, y ^ i

def EqualGeometricSumSolutionsFinite : Prop := {t : ℕ × ℕ × ℕ × ℕ | IsEqualGeometricSumSolution t.1 t.2.1 t.2.2.1 t.2.2.2}.Finite

def BinaryRadicalOfAugmentedRadical : Prop := RadicalHeightBound → BinaryFormRadicalLowerBound

def ValueRadicalOfAugmentedRadical : Prop := RadicalHeightBound → PolynomialValueRadicalLowerBound

def LargestPrimeOfValueRadical : Prop := PolynomialValueRadicalLowerBound → LargestPrimeFactorLowerBound

def PowerfulValuesOfAugmentedRadical : Prop := RadicalHeightBound → PowerfulPolynomialValuesFinite

def PowerfulProgressionsOfRadical : Prop := RadicalHeightBound → PowerfulFiveTermProgressionsFinite

def ApproximationOfAugmentedRadical : Prop := RadicalHeightBound → AlgebraicIrrationalApproximation

def WeightedFinitenessOfHeightBound : Prop := ∀ (F : Type) [Field F] [NumberField F], FieldGapPrincipleAll F → WeightedPolynomialPointsFinite F

def GeometricSumsOfAbcAndPowerfulValues : Prop := ExplicitEstimateStatements → PowerfulPolynomialValuesFinite → EqualGeometricSumSolutionsFinite

end ArithmeticResults
