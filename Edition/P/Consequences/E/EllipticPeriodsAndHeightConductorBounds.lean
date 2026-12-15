/- Reading edition
Defines elliptic period integrals and heights, then formulates comparisons and
implications connecting abc inequalities with conductor bounds for heights, periods and
discriminant divisor counts.
-/

module
public import P.Consequences.A.AbcHallAndSzpiroCorollaryStatements

@[expose] public section

namespace ArithmeticResults

open StatementData IsDedekindDomain NumberField Real Module MeasureTheory

def importedTwoCubic {R : Type} [CommRing R] (W : WeierstrassCurve R) (x : R) : R :=
  4 * x ^ 3 + W.b₂ * x ^ 2 + 2 * W.b₄ * x + W.b₆

noncomputable def importedCurveArea (W : WeierstrassCurve ℂ) : ℝ := 2 * ∫ x : ℂ, ‖importedTwoCubic W x‖⁻¹

noncomputable def realPeriod (W : WeierstrassCurve ℝ) : ℝ :=
  2 * ∫ x in {x : ℝ | 0 < importedTwoCubic W x}, (√(importedTwoCubic W x))⁻¹

def IsCompatiblePeriodPair (W : WeierstrassCurve ℂ) (L : PeriodPair) : Prop :=
  L.g₂ = W.c₄ / 12 ∧ L.g₃ = W.c₆ / 216

noncomputable def periodCovolume (L : PeriodPair) : ℝ := |(L.ω₁ * (starRingEnd ℂ) L.ω₂).im|

noncomputable def invariantSize (W : WeierstrassCurve ℂ) : ℝ := max (‖W.c₄‖ ^ 3) (‖W.c₆‖ ^ 2)

noncomputable def importedFaltingsHeightInt (W : WeierstrassCurve ℤ) : ℝ :=
  -(1 / 2) * log (importedCurveArea (W.map (Int.castRingHom ℂ)))

section NumberField

variable {F : Type} [Field F] [NumberField F]

noncomputable def faltingsHeight (W : WeierstrassCurve F) : ℝ :=
  (logMinDisc2 W - (∑ σ : F →+* ℂ, log (‖σ W.Δ‖ * importedCurveArea (W.map σ) ^ 6)) / finrank ℚ F) / 12

noncomputable def naiveCurveHeight2 (W : WeierstrassCurve F) : ℝ :=
  logMinDisc2 W + (∑ σ : F →+* ℂ, log (max 1 ‖σ (jInv2 W)‖)) / finrank ℚ F

end NumberField

def IntegralFaltingsConductorBound : Prop :=
  ∀ δ : ℝ, 0 < δ → ∃ C : ℝ, ∀ W : WeierstrassCurve ℤ, W.Δ ≠ 0 → ImportedIsGloballyMinimal W →
    importedFaltingsHeightInt W ≤ (1 / 2 + δ) * log (curveWeightedRadical W) + C

def PeriodConductorLowerBounds : Prop :=
  ∀ δ : ℝ, 0 < δ → ∃ c : ℝ, 0 < c ∧ ∀ W : WeierstrassCurve ℤ, W.Δ ≠ 0 → ImportedIsGloballyMinimal W →
    c * (curveWeightedRadical W : ℝ) ^ (-(1 / 2 + δ)) ≤ realPeriod (W.map (Int.castRingHom ℝ)) ∧
    ∀ L : PeriodPair, IsCompatiblePeriodPair (W.map (Int.castRingHom ℂ)) L → ∀ ω ∈ L.lattice, ω ≠ 0 →
      c * (curveWeightedRadical W : ℝ) ^ (-(1 / 2 + δ)) ≤ ‖ω‖

def DiscriminantDivisorBound : Prop :=
  ∀ δ : ℝ, 0 < δ → ∃ C : ℝ, ∀ W : WeierstrassCurve ℤ, W.Δ ≠ 0 → ImportedIsGloballyMinimal W →
    ((∏ p ∈ W.Δ.natAbs.primeFactors, (W.Δ.natAbs.factorization p + 1) : ℕ) : ℝ) ≤
      C * (curveWeightedRadical W : ℝ) ^ δ

def DiscriminantJConductorBound : Prop :=
  ∀ δ : ℝ, 0 < δ → ∀ d : ℕ, ∃ A : ℝ, ∀ (F : Type) [Field F] [NumberField F], finrank ℚ F = d →
    ∀ W : WeierstrassCurve F, W.Δ ≠ 0 →
      naiveCurveHeight2 W ≤ (6 + δ) * logTameCond2 W + A * (1 + log |(discr F : ℝ)|)

def SharpDiscriminantJConductorBound : Prop :=
  ∀ δ : ℝ, 0 < δ → ∀ d : ℕ, ∃ C : ℝ, ∀ (F : Type) [Field F] [NumberField F], finrank ℚ F = d →
    ∀ W : WeierstrassCurve F, W.Δ ≠ 0 →
      naiveCurveHeight2 W ≤ (6 + δ) * (logTameCond2 W + log |(discr F : ℝ)| / d) + C

def FaltingsConductorBound : Prop :=
  ∀ δ : ℝ, 0 < δ → ∀ d : ℕ, ∃ A : ℝ, ∀ (F : Type) [Field F] [NumberField F], finrank ℚ F = d →
    ∀ W : WeierstrassCurve F, W.Δ ≠ 0 →
      faltingsHeight W ≤ (1 / 2 + δ) * logTameCond2 W + A * (1 + log |(discr F : ℝ)|)

def SharpFaltingsConductorBound : Prop :=
  ∀ δ : ℝ, 0 < δ → ∀ d : ℕ, ∃ C : ℝ, ∀ (F : Type) [Field F] [NumberField F], finrank ℚ F = d →
    ∀ W : WeierstrassCurve F, W.Δ ≠ 0 →
      faltingsHeight W ≤ (1 / 2 + δ) * (logTameCond2 W + log |(discr F : ℝ)| / d) + C

def AbcImpliesIntegralCurveBounds : Prop := ExplicitEstimateStatements → IntegralFaltingsConductorBound ∧ PeriodConductorLowerBounds ∧ DiscriminantDivisorBound

def UniformAbcImpliesCurveBounds : Prop := Uniform3 → DiscriminantJConductorBound ∧ FaltingsConductorBound

def SharpAbcImpliesSharpCurveBounds : Prop := UniformNumberFieldAbc → SharpDiscriminantJConductorBound ∧ SharpFaltingsConductorBound

def ExplicitAbcFaltingsBound : Prop :=
  ∀ ε K : ℝ, 0 < ε → ε < 1 / 5 → 1 ≤ K → AbcInequalityAt ε K →
    ∀ W : WeierstrassCurve ℤ, W.Δ ≠ 0 → ImportedIsGloballyMinimal W →
      importedFaltingsHeightInt W ≤
        log 6 + (log K + (1 + ε) * log (36 * (curveWeightedRadical W : ℝ))) / (2 * (1 - 5 * ε))

def IntegralFaltingsBoundImpliesAbc : Prop := IntegralFaltingsConductorBound → ExplicitEstimateStatements

def ComplexPeriodIntegrability : Prop :=
  ∀ W : WeierstrassCurve ℂ, W.Δ ≠ 0 → Integrable fun x : ℂ => ‖importedTwoCubic W x‖⁻¹

def ComplexPeriodLowerBound : Prop :=
  ∀ W : WeierstrassCurve ℂ, W.Δ ≠ 0 → invariantSize W ^ (-(1 / 6 : ℝ)) ≤ importedCurveArea W

def ComplexLowerBoundOfIntegrability : Prop := ComplexPeriodIntegrability → ComplexPeriodLowerBound

def ComplexPeriodUpperBound : Prop :=
  ∃ C : ℝ, ∀ W : WeierstrassCurve ℂ, W.Δ ≠ 0 →
    importedCurveArea W ≤ C * invariantSize W ^ (-(1 / 6 : ℝ)) * (1 + log (invariantSize W / ‖W.Δ‖))

def RealPeriodIntegrability : Prop :=
  ∀ W : WeierstrassCurve ℝ, W.Δ ≠ 0 →
    IntegrableOn (fun x : ℝ => (√(importedTwoCubic W x))⁻¹) {x : ℝ | 0 < importedTwoCubic W x}

def RealPeriodLowerBound : Prop :=
  ∀ W : WeierstrassCurve ℝ, W.Δ ≠ 0 →
    (1 / 3) * max (|W.c₄| ^ 3) (W.c₆ ^ 2) ^ (-(1 / 12 : ℝ)) ≤ realPeriod W

def RealLowerBoundOfIntegrability : Prop := RealPeriodIntegrability → RealPeriodLowerBound

def EvenEisensteinRecurrence : Prop :=
  ∀ (L : PeriodPair) (n : ℕ), 4 ≤ n →
    ((2 * n + 1) * (n - 3) : ℂ) * ((2 * n - 1) * L.G (2 * n)) =
      3 * ∑ m ∈ Finset.Icc 2 (n - 2),
        ((2 * m - 1) * L.G (2 * m)) * ((2 * ((n - m : ℕ) : ℂ) - 1) * L.G (2 * (n - m)))

def LatticePeriodLowerBound : Prop :=
  ∀ (W : WeierstrassCurve ℂ) (L : PeriodPair), IsCompatiblePeriodPair W L → ∀ ω ∈ L.lattice, ω ≠ 0 →
    invariantSize W ^ (-(1 / 12 : ℝ)) ≤ ‖ω‖

def PeriodBoundOfEisensteinRecurrence : Prop := EvenEisensteinRecurrence → LatticePeriodLowerBound

def PeriodCovolumeLowerBound : Prop :=
  ∀ (W : WeierstrassCurve ℂ) (L : PeriodPair), IsCompatiblePeriodPair W L →
    (1 / 2) * invariantSize W ^ (-(1 / 6 : ℝ)) ≤ periodCovolume L

def CovolumeBoundOfPeriodBound : Prop := LatticePeriodLowerBound → PeriodCovolumeLowerBound

def WeierstrassPFiberDescription : Prop :=
  ∀ L : PeriodPair, (∀ x : ℂ, ∃ z ∉ L.lattice, L.weierstrassP z = x) ∧
    ∀ z ∉ L.lattice, ∀ w ∉ L.lattice, L.weierstrassP z = L.weierstrassP w →
      z - w ∈ L.lattice ∨ z + w ∈ L.lattice

def ComplexPeriodEqualsCovolume : Prop :=
  ∀ (W : WeierstrassCurve ℂ) (L : PeriodPair), IsCompatiblePeriodPair W L → importedCurveArea W = periodCovolume L

def PeriodCovolumeOfPFibers : Prop := WeierstrassPFiberDescription → ComplexPeriodEqualsCovolume

def CompatiblePeriodPairExists : Prop :=
  ∀ W : WeierstrassCurve ℂ, W.Δ ≠ 0 → ∃ L : PeriodPair, IsCompatiblePeriodPair W L

def DiscriminantPeriodInvariance : Prop :=
  ∀ (W : WeierstrassCurve ℂ) (C : WeierstrassCurve.VariableChange ℂ),
    ‖(C • W).Δ‖ * importedCurveArea (C • W) ^ 6 = ‖W.Δ‖ * importedCurveArea W ^ 6

def MinimalModelHeightSpecialization : Prop :=
  ∀ W : WeierstrassCurve ℤ, W.Δ ≠ 0 → ImportedIsGloballyMinimal W →
    logMinDisc2 (W.baseChange ℚ) = log |(W.Δ : ℝ)| ∧
    logTameCond2 (W.baseChange ℚ) = log (curveWeightedRadical W) ∧
    faltingsHeight (W.baseChange ℚ) = importedFaltingsHeightInt W

def FaltingsHeightUpperComparison : Prop :=
  ∀ (F : Type) [Field F] [NumberField F] (W : WeierstrassCurve F), W.Δ ≠ 0 →
    12 * faltingsHeight W ≤ naiveCurveHeight2 W + log 1729

def FaltingsComparisonOfPeriodLower : Prop := ComplexPeriodLowerBound → FaltingsHeightUpperComparison

def DiscriminantJHeightUpperComparison : Prop :=
  ∃ C : ℝ, ∀ (F : Type) [Field F] [NumberField F] (W : WeierstrassCurve F), W.Δ ≠ 0 →
    naiveCurveHeight2 W ≤ 12 * faltingsHeight W + 6 * log (1 + ht (jInv2 W)) + C

def JHeightComparisonOfPeriodBounds : Prop := ComplexPeriodLowerBound → ComplexPeriodUpperBound → DiscriminantJHeightUpperComparison

def DiscriminantJLocalCorrectionBound : Prop :=
  ∀ (F : Type) [Field F] [NumberField F] (W : WeierstrassCurve F), W.Δ ≠ 0 → W.c₄ ≠ 0 → W.c₆ ≠ 0 →
    naiveCurveHeight2 W ≤ ht (jInv2 W / 1728) + (∑ᶠ v : HeightOneSpectrum (𝓞 F),
      (localCommonOrder v W : ℝ) * log (Ideal.absNorm v.asIdeal)) / finrank ℚ F

def PointwiseAbcCurveHeightBound : Prop :=
  ∀ (F : Type) [Field F] [NumberField F] (W : WeierstrassCurve F) (ε B : ℝ), W.Δ ≠ 0 → 0 < ε →
    ε < 1 / 5 → -(1 + ε) * log 2 ≤ B →
    (W.c₄ ≠ 0 → W.c₆ ≠ 0 → ht (jInv2 W / 1728) ≤ (1 + ε) * logarithmicRadical2 (jInv2 W / 1728) + B) →
      (1 - 5 * ε) / 6 * naiveCurveHeight2 W ≤ (1 + ε) * (logTameCond2 W + 9) + B

def CurveHeightBoundOfLocalEstimates : Prop :=
  LocalRadicalOrderBound → GlobalInvariantHeightComparisons → ExceptionalJDiscriminantBound → DiscriminantJLocalCorrectionBound → PointwiseAbcCurveHeightBound

def UniformCurveBoundsOfComparisons : Prop := PointwiseAbcCurveHeightBound → FaltingsHeightUpperComparison → UniformAbcImpliesCurveBounds ∧ SharpAbcImpliesSharpCurveBounds

def DivisorCountPowerBound : Prop :=
  ∀ δ : ℝ, 0 < δ → ∃ C : ℝ, ∀ n : ℕ, (n.divisors.card : ℝ) ≤ C * (n : ℝ) ^ δ

def IntegralBoundsOfInvariantBound : Prop :=
  ComplexPeriodLowerBound → RealPeriodLowerBound → LatticePeriodLowerBound → DivisorCountPowerBound → SzpiroInvariantBound →
    IntegralFaltingsConductorBound ∧ PeriodConductorLowerBounds ∧ DiscriminantDivisorBound

def ExplicitFaltingsOfInvariantEstimate : Prop :=
  ComplexPeriodLowerBound → (∀ ε K : ℝ, 0 < ε → ε < 1 / 5 → 1 ≤ K → AbcInequalityAt ε K → ExplicitInvariantPowerBound ε K) → ExplicitAbcFaltingsBound

def InvariantBoundOfFaltingsBound : Prop := ComplexPeriodLowerBound → ComplexPeriodUpperBound → IntegralFaltingsConductorBound → SzpiroInvariantBound

def AbcTripleMinimalCurveExists : Prop :=
  ∀ a b c : ℕ, 0 < a → 0 < b → a.Coprime b → a + b = c →
    ∃ W : WeierstrassCurve ℤ, W.Δ ≠ 0 ∧ ImportedIsGloballyMinimal W ∧ (c : ℤ) ^ 2 ≤ 2 * |W.c₄| ∧
      curveWeightedRadical W ≤ 4 * abcRadical (a * b * c)

def AbcOfTripleCurveAndInvariantBound : Prop := AbcTripleMinimalCurveExists → SzpiroInvariantBound → ExplicitEstimateStatements

end ArithmeticResults
