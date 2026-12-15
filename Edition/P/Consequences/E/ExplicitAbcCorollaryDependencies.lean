/- Reading edition
Defines explicit primary and secondary consequences of abc inequalities, computability
requirements for their constants, and implications connecting the required intermediate
estimates.
-/

module
public import P.Consequences.S.SzpiroHallHeightConjectureForms
public import P.AdditionalResults.U.UniformNumberFieldAbcStatements

@[expose] public section

namespace ArithmeticResults

open StatementData IsDedekindDomain NumberField Real Module

def NaturalAbcImpliesFirstPrimary : Prop :=
  ∀ K : ℕ → ℕ, (∀ n : ℕ, AbcInequalityAt (1 / ((n : ℝ) + 1)) (K n)) → HallConjecture (hallConstant K)

def NaturalAbcImpliesSecondPrimary : Prop :=
  ∀ K : ℕ → ℕ, (∀ n : ℕ, AbcInequalityAt (1 / ((n : ℝ) + 1)) (K n)) → PrimitiveCubeSquareAbc (szpiroConstant K)

def NaturalAbcImpliesThirdPrimary : Prop :=
  ∀ K : ℕ → ℕ, (∀ n : ℕ, AbcInequalityAt (1 / ((n : ℝ) + 1)) (K n)) → CurveSizeRadicalBound (sizeConstant2 K)

def NaturalAbcImpliesThirdPrimaryAlt : Prop :=
  ∀ K : ℕ → ℕ, (∀ n : ℕ, AbcInequalityAt (1 / ((n : ℝ) + 1)) (K n)) → DiscriminantSzpiroBound (sizeConstant2 K)

def NaturalAbcImpliesFourthPrimary : Prop :=
  ∀ K : ℕ → ℕ, (∀ n : ℕ, AbcInequalityAt (1 / ((n : ℝ) + 1)) (K n)) →
    BoundedCoefficientsByRadical (coefficientBound K)

def NaturalAbcImpliesFifthPrimary : Prop :=
  ∀ K : ℕ → ℕ, (∀ n : ℕ, AbcInequalityAt (1 / ((n : ℝ) + 1)) (K n)) → FaltingsHeightBound (faltingsConstant K)

def NaturalAbcImpliesSixthPrimary : Prop :=
  ∀ K : ℕ → ℕ, (∀ n : ℕ, AbcInequalityAt (1 / ((n : ℝ) + 1)) (K n)) → PeriodLowerBound (periodConstant K)

def NaturalAbcImpliesSeventhPrimary : Prop :=
  ∀ K : ℕ → ℕ, (∀ n : ℕ, AbcInequalityAt (1 / ((n : ℝ) + 1)) (K n)) →
    DivisorCountBound (divisorCountConstant K)

def PrimaryConstantsComputable : Prop :=
  ∀ K : ℕ → ℕ, Computable K →
    Computable (hallConstant K) ∧ Computable (szpiroConstant K) ∧ Computable (sizeConstant2 K) ∧
      Computable (coefficientBound K) ∧ Computable (faltingsConstant K) ∧
      Computable (periodConstant K) ∧ Computable (divisorCountConstant K)

def UniformAbcImpliesSecondarySharp : Prop :=
  ∀ A : ℕ → ℕ → ℕ, (∀ d t : ℕ, FieldInequalityAt d (1 / ((t : ℝ) + 1)) (A d t)) →
    FieldSzpiroBound (jHeightConstant A) ∧ FieldJHeightBound (jHeightConstant A)

def SharpAbcImpliesFieldSzpiroAndJ : Prop :=
  ∀ C : ℕ → ℕ → ℕ, (∀ d t : ℕ, SharpInequalityAt2 d (1 / ((t : ℝ) + 1)) (C d t)) →
    ImportedSzpiroFieldSharpWith (szpiroFieldSharpConst2 C) ∧ importedJInvariantHeightFieldSharpWith (szpiroFieldSharpConst2 C)

def UniformAbcImpliesSecondaryAlt : Prop :=
  ∀ A : ℕ → ℕ → ℕ, (∀ d t : ℕ, FieldInequalityAt d (1 / ((t : ℝ) + 1)) (A d t)) →
    FieldNaiveHeightBound (jHeightConstant A) ∧ FieldFaltingsHeightBound (faltingsFieldConstant A)

def SharpAbcImpliesGeneralisedSzpiro : Prop :=
  ∀ C : ℕ → ℕ → ℕ, (∀ d t : ℕ, SharpInequalityAt2 d (1 / ((t : ℝ) + 1)) (C d t)) →
    importedGeneralisedSzpiroFieldSharpWith (szpiroFieldSharpConst2 C) ∧
      FieldFaltingsHeightDiscrTermBound (faltingsFieldDiscrConstant C)

def UniformAbcImpliesSecondaryThird : Prop :=
  ∀ A : ℕ → ℕ → ℕ, (∀ d t : ℕ, FieldInequalityAt d (1 / ((t : ℝ) + 1)) (A d t)) →
    GoodReductionJHeightBound (goodReductionConstant A)

def SecondaryConstantsComputable : Prop :=
  ∀ A : ℕ → ℕ → ℕ, Computable₂ A →
    Computable₂ (jHeightConstant A) ∧ Computable₂ (szpiroFieldSharpConst2 A) ∧
      Computable₂ (faltingsFieldConstant A) ∧ Computable₂ (faltingsFieldDiscrConstant A) ∧
      Computable (goodReductionConstant A)

def FirstPrimaryOfHallInputs : Prop := AbcBoundImpliesGcdScaledBound → GcdScaledAbcImpliesHallPowerBound → NaturalAbcImpliesFirstPrimary

def SecondPrimaryOfRadicalInputs : Prop := AbcBoundImpliesGcdScaledBound → GcdScaledAbcImpliesRadicalPowerBound →
    NaturalAbcImpliesSecondPrimary

def ThirdPrimaryOfInvariantInputs : Prop :=
  AbcBoundImpliesGcdScaledBound → GcdScaledAbcImpliesRadicalPowerBound → MinimalModelCommonScaleBound →
      RadicalPowerImpliesInvariantPower → NaturalAbcImpliesThirdPrimary

def ThirdPrimaryImpliesAltAndFourth : Prop := NaturalAbcImpliesThirdPrimary → NaturalAbcImpliesThirdPrimaryAlt ∧
    NaturalAbcImpliesFourthPrimary

def FifthPrimaryOfFaltingsBound : Prop := ExplicitAbcFaltingsBound → NaturalAbcImpliesFifthPrimary

def SixthPrimaryOfPeriodAndPowerBounds : Prop :=
  RealPeriodLowerBound → LatticePeriodLowerBound →
    (∀ ε K : ℝ, 0 < ε → ε < 1 / 5 → 1 ≤ K → AbcInequalityAt ε K → ExplicitInvariantPowerBound ε K) → NaturalAbcImpliesSixthPrimary

def ExplicitDivisorCountBound : Prop :=
  ∀ k n : ℕ, 1 ≤ k → (n.divisors.card : ℝ) ≤ ((2 * k) ^ 2 ^ k : ℕ) * (n : ℝ) ^ (1 / (k : ℝ))

def SeventhPrimaryOfDivisorAndThird : Prop :=
  ExplicitDivisorCountBound → NaturalAbcImpliesThirdPrimary → NaturalAbcImpliesSeventhPrimary

def SecondarySharpOfUniformInputs : Prop :=
  UniformAbcImpliesJointEstimate → LocalRadicalOrderBound → GlobalInvariantHeightComparisons →
      ExceptionalJDiscriminantBound → UniformAbcImpliesSecondarySharp

def FieldSzpiroAndJOfSharpInputs : Prop :=
  SharpAbcImpliesJointEstimate → LocalRadicalOrderBound → GlobalInvariantHeightComparisons →
      ExceptionalJDiscriminantBound → SharpAbcImpliesFieldSzpiroAndJ

def SecondaryAltOfHeightComparisons : Prop := PointwiseAbcCurveHeightBound → FaltingsHeightUpperComparison → UniformAbcImpliesSecondaryAlt

def GeneralisedSzpiroOfHeightComparisons : Prop :=
  PointwiseAbcCurveHeightBound → FaltingsHeightUpperComparison → SharpAbcImpliesGeneralisedSzpiro

def SecondaryThirdOfSharpCompanion : Prop :=
  ∀ A : ℕ → ℕ → ℕ, FieldJHeightBound (jHeightConstant A) → GoodReductionJHeightBound (goodReductionConstant A)

def ExplicitBoundsImplyQualitativeBounds : Prop :=
  (∀ C : ℕ → ℕ, CurveSizeRadicalBound C → SzpiroInvariantBound) ∧ (∀ C : ℕ → ℕ, DiscriminantSzpiroBound C → SzpiroDiscriminantBound) ∧
    (∀ C : ℕ → ℕ, FaltingsHeightBound C → IntegralFaltingsConductorBound) ∧
    (∀ A : ℕ → ℕ → ℕ, FieldSzpiroBound A → UniformFieldSzpiroBound) ∧
    (∀ A : ℕ → ℕ → ℕ, FieldFaltingsHeightBound A → FaltingsConductorBound)

end ArithmeticResults
