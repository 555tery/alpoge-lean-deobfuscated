/- Reading edition
Defines explicit constants and conditional statements relating canonical heights,
regulators, central derivatives, rational period ratios and modular degrees to levels and
weighted radicals.
-/

module
public import P.Consequences.E.ExplicitAnalyticConstantsAndStatements
public import P.Consequences.E.ExplicitLevelOnlyDegreeConstants
public import P.Consequences.E.EffectiveEllipticConstantsCatalog
public import P.Consequences.M.ModularLevelAndPeriodBoundReductions

@[expose] public section

namespace ArithmeticResults

open StatementData Real Filter UpperHalfPlane CongruenceSubgroup
open scoped MatrixGroups ModularForm

def shortModelHeightConstant : ℕ := 128

def regulatorBoundConstant (d s k : ℕ) : ℕ := 2 ^ (k * (k - 1) / 2) * (d * s) ^ k

def levelDerivativeConstant (C : ℕ → ℕ → ℕ) (P R : ℕ → ℕ) (t r k n : ℕ) : ℕ :=
  C r (2 * n + 1) * t ^ 2 * P (2 * n + 1) * R k

def centralNumeratorConstant (m l : ℕ) (C : ℕ → ℕ → ℕ) (P : ℕ → ℕ) (n : ℕ) : ℕ :=
  96 * m * l * (n + 1) ^ 2 * C 0 (4 * n + 3) * P (4 * n + 3)

def levelBasisHeightConstant (S : ℕ → ℕ → ℕ → ℕ) (d k n : ℕ) : ℕ :=
  2 ^ (k * (k - 1) / 2) * S k 0 n * (2 * d) ^ (k - 1)

def regulatorBasisHeightConstant (d k : ℕ) : ℕ := 2 ^ (k * (k - 1) / 2) * (2 * d) ^ (k - 1)

def mixedRadicalLevelConstant (m l : ℕ) (C : ℕ → ℕ → ℕ) (P R : ℕ → ℕ) (t r k n : ℕ) : ℕ :=
  1 + levelDerivativeConstant C P R t r k n + centralNumeratorConstant m l C P n

def radicalDegreeConstant (D : ℕ → ℕ) (n : ℕ) : ℕ := D n * (2 ^ 12 * 3 ^ 3) ^ 3

def radicalDerivativeConstant (S : ℕ → ℕ → ℕ → ℕ) (r k n : ℕ) : ℕ := S r k n * (2 ^ 12 * 3 ^ 3) ^ 2

def explicitRegulatorConstant (K : ℕ → ℕ) : ℕ → ℕ := regulatorBoundConstant (heightDenominator (K 49)) shortModelHeightConstant

def explicitLevelDerivativeConstant (K : ℕ → ℕ) : ℕ → ℕ → ℕ → ℕ :=
  levelDerivativeConstant derivativeConstValue (periodConstant K) (explicitRegulatorConstant K) (torsionCardConstant (K 49))

def explicitCentralNumeratorConstant (K : ℕ → ℕ) : ℕ → ℕ :=
  centralNumeratorConstant explicitPeriodMultiplierConstant smallPrimeConst derivativeConstValue (periodConstant K)

def explicitLevelBasisHeightConstant (K : ℕ → ℕ) : ℕ → ℕ → ℕ :=
  levelBasisHeightConstant (explicitLevelDerivativeConstant K) (heightDenominator (K 49))

def explicitRegulatorBasisConstant (K : ℕ → ℕ) : ℕ → ℕ := regulatorBasisHeightConstant (heightDenominator (K 49))

def explicitMixedRadicalLevelConstant (K : ℕ → ℕ) : ℕ → ℕ → ℕ → ℕ :=
  mixedRadicalLevelConstant explicitPeriodMultiplierConstant smallPrimeConst derivativeConstValue (periodConstant K)
      (explicitRegulatorConstant K)
    (torsionCardConstant (K 49))

def explicitRadicalDegreeConstant (K : ℕ → ℕ) : ℕ → ℕ := radicalDegreeConstant (explicitLevelDegreeConstant K)

def explicitRadicalDerivativeConstant (K : ℕ → ℕ) : ℕ → ℕ → ℕ → ℕ := radicalDerivativeConstant (explicitLevelDerivativeConstant K)

open scoped Classical in
def ShortModelHeightComparison (C : ℕ) : Prop :=
  ∀ W : WeierstrassCurve ℤ, W.Δ ≠ 0 → ImportedIsGloballyMinimal W → ∃ (A B : ℤ)
    (e : (W.baseChange ℚ).toAffine.Point ≃+ ShortCurvePoint A B), shortDiscriminantFactor A B ≠ 0 ∧ IsFourthSixthPrimitive A B ∧
      log (invariantSize (W.map (Int.castRingHom ℂ))) ≤ C * shortCurveHeight A B ∧
      ∀ P, canonicalHeight5 (W.baseChange ℚ) P = canonicalHeight4 (e P)

open scoped Classical in
def InvariantLogPowerRegulatorBound (C : ℕ → ℕ) : Prop :=
  ∀ (k : ℕ) (W : WeierstrassCurve ℤ), W.Δ ≠ 0 → ImportedIsGloballyMinimal W →
    ∀ P : Fin k → (W.baseChange ℚ).toAffine.Point, LinearIndependent ℤ P →
      log (invariantSize (W.map (Int.castRingHom ℂ))) ^ k ≤ C k * heightPairingDet2 (W.baseChange ℚ) P

open scoped Classical in
def LevelDerivativeRegulatorBound (C : ℕ → ℕ → ℕ → ℕ) : Prop :=
  ∀ (r k n : ℕ) (W : WeierstrassCurve ℤ) (L : PeriodPair) (M : ℕ) (f : CuspForm (Gamma0 M) 2)
    (G : ℂ → ℂ) (θ : ℝ), isCompatibleModularCurveData W L f →
    IsEntireLSeriesContinuation (W.baseChange ℚ).LFunction G → AdmissibleLFunctionExponent f G θ →
    ∀ P : Fin k → (W.baseChange ℚ).toAffine.Point, LinearIndependent ℤ P →
      ‖iteratedDeriv r G 1‖ / r.factorial * (rationalTorsionCard (W.baseChange ℚ) : ℝ) ^ 2 ≤
        C r k n * (M : ℝ) ^ (1 / 2 + θ + 1 / ((n : ℝ) + 1)) *
          realPeriod (W.map (Int.castRingHom ℝ)) * heightPairingDet2 (W.baseChange ℚ) P

def CentralPeriodNumeratorBound (C : ℕ → ℕ) : Prop :=
  ∀ (n : ℕ) (W : WeierstrassCurve ℤ) (L : PeriodPair) (M : ℕ) (f : CuspForm (Gamma0 M) 2)
    (G : ℂ → ℂ) (θ : ℝ), isCompatibleModularCurveData W L f →
    IsEntireLSeriesContinuation (W.baseChange ℚ).LFunction G → AdmissibleLFunctionExponent f G θ →
    ∀ Ω : ℝ, (∀ x : ℝ, (x : ℂ) ∈ L.lattice ↔ ∃ m : ℤ, x = m * Ω) → ∀ r : ℚ, G 1 = r * Ω → G 1 ≠ 0 →
      ∀ m : ℕ, (∀ p : ℕ, p.Prime → p ∣ m → (padicValNat p m : ℤ) ≤ padicValRat p r) → m ≠ 0 →
        (m : ℝ) ≤ C n * (M : ℝ) ^ (1 / 2 + θ + 1 / ((n : ℝ) + 1))

open scoped Classical in
def ConditionalLevelBasisHeightBound (C : ℕ → ℕ → ℕ) : Prop :=
  ∀ (k n : ℕ) (W : WeierstrassCurve ℤ) (L : PeriodPair) (M : ℕ) (f : CuspForm (Gamma0 M) 2)
    (G : ℂ → ℂ) (θ : ℝ), isCompatibleModularCurveData W L f →
    IsEntireLSeriesContinuation (W.baseChange ℚ).LFunction G → AdmissibleLFunctionExponent f G θ →
    ∀ P : Fin k → (W.baseChange ℚ).toAffine.Point, LinearIndependent ℤ P →
      realPeriod (W.map (Int.castRingHom ℝ)) * heightPairingDet2 (W.baseChange ℚ) P ≤
        ‖iteratedDeriv k G 1‖ / k.factorial * (rationalTorsionCard (W.baseChange ℚ) : ℝ) ^ 2 →
      ∃ Q : Fin k → (W.baseChange ℚ).toAffine.Point,
        Submodule.span ℤ (Set.range Q) = Submodule.span ℤ (Set.range P) ∧
          ∀ i, canonicalHeight5 (W.baseChange ℚ) (Q i) ≤ C k n * (M : ℝ) ^ (1 / 2 + θ + 1 / ((n : ℝ) + 1))

open scoped Classical in
def RegulatorBasisHeightBound (C : ℕ → ℕ) : Prop :=
  ∀ (k : ℕ) (W : WeierstrassCurve ℤ), W.Δ ≠ 0 → ImportedIsGloballyMinimal W →
    ∀ P : Fin k → (W.baseChange ℚ).toAffine.Point, LinearIndependent ℤ P →
      ∃ Q : Fin k → (W.baseChange ℚ).toAffine.Point,
        Submodule.span ℤ (Set.range Q) = Submodule.span ℤ (Set.range P) ∧
          ∀ i, canonicalHeight5 (W.baseChange ℚ) (Q i) ≤ C k * heightPairingDet2 (W.baseChange ℚ) P

open scoped Classical in
def MixedRadicalLevelBounds (C : ℕ → ℕ → ℕ → ℕ) : Prop :=
  ∀ (r k n : ℕ) (W : WeierstrassCurve ℤ) (L : PeriodPair) (M : ℕ) (f : CuspForm (Gamma0 M) 2)
    (G : ℂ → ℂ) (θ B : ℝ), isCompatibleModularCurveData W L f →
    IsEntireLSeriesContinuation (W.baseChange ℚ).LFunction G → AdmissibleLFunctionExponent f G θ →
    B = C r k n * (curveWeightedRadical W : ℝ) ^ (1 / 2 + 1 / ((n : ℝ) + 1)) *
      (M : ℝ) ^ (θ + 1 / ((n : ℝ) + 1)) →
      (∀ P : Fin k → (W.baseChange ℚ).toAffine.Point, LinearIndependent ℤ P →
        ‖iteratedDeriv r G 1‖ * (rationalTorsionCard (W.baseChange ℚ) : ℝ) ^ 2 ≤
          B * realPeriod (W.map (Int.castRingHom ℝ)) * heightPairingDet2 (W.baseChange ℚ) P) ∧
      (G 1 ≠ 0 → ∃ Ω : ℝ, (∀ x : ℝ, (x : ℂ) ∈ L.lattice ↔ ∃ m : ℤ, x = m * Ω) ∧
        ∀ s : ℚ, G 1 = s * Ω → ∀ m : ℕ, m ≠ 0 →
          (∀ p : ℕ, p.Prime → p ∣ m → (padicValNat p m : ℤ) ≤ padicValRat p s) → (m : ℝ) ≤ B)

def WeightedRadicalDegreeBound (C : ℕ → ℕ) : Prop :=
  ∀ (n : ℕ) (W : WeierstrassCurve ℤ), W.Δ ≠ 0 → ImportedIsGloballyMinimal W →
    ∃ (L : PeriodPair) (M : ℕ) (f : CuspForm (Gamma0 M) 2) (c D : ℕ), isCompatibleModularCurveData W L f ∧
      curveWeightedRadical W ∣ M ∧ M ∣ 2 ^ 12 * 3 ^ 3 * curveWeightedRadical W ∧ 1 ≤ c ∧
      hasScaledLatticePeriods (Gamma0 M) (W.baseChange ℚ).LFunction c L ∧
      eichlerFiberDegree (Gamma0 M) (W.baseChange ℚ).LFunction c L = D ∧
      (D : ℝ) ≤ C n * (curveWeightedRadical W : ℝ) ^ (2 + 1 / ((n : ℝ) + 1))

open scoped Classical in
def RadicalDerivativeRegulatorBound (C : ℕ → ℕ → ℕ → ℕ) : Prop :=
  ∀ (r k n : ℕ) (W : WeierstrassCurve ℤ) (G : ℂ → ℂ) (θ : ℝ), W.Δ ≠ 0 → ImportedIsGloballyMinimal W →
    IsEntireLSeriesContinuation (W.baseChange ℚ).LFunction G →
    (θ = 1 / 4 ∨ θ = 0 ∧ ∀ s : ℂ, 1 < s.re → G s ≠ 0) →
    ∀ P : Fin k → (W.baseChange ℚ).toAffine.Point, LinearIndependent ℤ P →
      ‖iteratedDeriv r G 1‖ / r.factorial * (rationalTorsionCard (W.baseChange ℚ) : ℝ) ^ 2 ≤
        C r k n * (curveWeightedRadical W : ℝ) ^ (1 / 2 + θ + 1 / ((n : ℝ) + 1)) *
          realPeriod (W.map (Int.castRingHom ℝ)) * heightPairingDet2 (W.baseChange ℚ) P

def AbcImpliesLevelAndRegulatorBounds : Prop :=
  ∀ K : ℕ → ℕ, (∀ n : ℕ, AbcInequalityAt (1 / ((n : ℝ) + 1)) (K n)) →
    LevelDerivativeRegulatorBound (explicitLevelDerivativeConstant K) ∧ CentralPeriodNumeratorBound (explicitCentralNumeratorConstant K) ∧
      ConditionalLevelBasisHeightBound (explicitLevelBasisHeightConstant K) ∧ InvariantLogPowerRegulatorBound
          (explicitRegulatorConstant K)

def AbcImpliesMixedAndBasisBounds : Prop :=
  ∀ K : ℕ → ℕ, (∀ n : ℕ, AbcInequalityAt (1 / ((n : ℝ) + 1)) (K n)) →
    MixedRadicalLevelBounds (explicitMixedRadicalLevelConstant K) ∧ RegulatorBasisHeightBound (explicitRegulatorBasisConstant K)

def AbcModularityImpliesRadicalBounds : Prop :=
  ∀ K : ℕ → ℕ, (∀ n : ℕ, AbcInequalityAt (1 / ((n : ℝ) + 1)) (K n)) → WeierstrassFrickeModularity →
    WeightedRadicalDegreeBound (explicitRadicalDegreeConstant K) ∧ RadicalDerivativeRegulatorBound (explicitRadicalDerivativeConstant K)

def ShortModelComparisonFromScaleBound : Prop := MinimalModelCommonScaleBound → CanonicalHeightConvergence →
    ShortModelHeightComparison shortModelHeightConstant

def RegulatorBoundFromHeightInputs : Prop :=
  ∀ d s : ℕ, ShortModelHeightComparison s → CanonicalHeightParallelogram → CanonicalHeightLowerBound (1 / (d : ℝ)) →
      ReducedBasisProductBound →
    InvariantLogPowerRegulatorBound (regulatorBoundConstant d s)

def LevelDerivativeBoundFromInputs : Prop :=
  ∀ (C : ℕ → ℕ → ℕ) (P R : ℕ → ℕ) (s t : ℕ), WeierstrassLFunction → WeierstrassCoefficientBound →
    weightedRadicalDividesLevel → DerivativeAtOneBound C → PeriodLowerBound P → ShortModelHeightComparison s →
    TorsionCardBound t → InvariantLogPowerRegulatorBound R → LevelDerivativeRegulatorBound (levelDerivativeConstant C P R t)

def CentralNumeratorBoundFromInputs : Prop :=
  ∀ (m l : ℕ) (C : ℕ → ℕ → ℕ) (P : ℕ → ℕ), WeierstrassLFunction → WeierstrassCoefficientBound → primeTraceReductionBounds →
    weightedRadicalDividesLevel → GammaZeroPeriodMultiplierBound m → CentralValueEichlerPeriodIdentity → SmallPrimeNonDivisor l →
    DerivativeAtOneBound C → PeriodLowerBound P → CentralPeriodNumeratorBound (centralNumeratorConstant m l C P)

def LevelBasisBoundFromDerivativeBound : Prop :=
  ∀ (S : ℕ → ℕ → ℕ → ℕ) (d s : ℕ), LevelDerivativeRegulatorBound S → RealPeriodLowerBound → ShortModelHeightComparison s →
    CanonicalHeightParallelogram → CanonicalHeightLowerBound (1 / (d : ℝ)) → ReducedBasisProductBound →
    ConditionalLevelBasisHeightBound (levelBasisHeightConstant S d)

def RegulatorBasisBoundFromHeightInputs : Prop :=
  ∀ d s : ℕ, ShortModelHeightComparison s → CanonicalHeightParallelogram → CanonicalHeightLowerBound (1 / (d : ℝ)) →
      ReducedBasisProductBound →
    RegulatorBasisHeightBound (regulatorBasisHeightConstant d)

def MixedRadicalLevelBoundsFromInputs : Prop :=
  ∀ (m l : ℕ) (C : ℕ → ℕ → ℕ) (P R : ℕ → ℕ) (s t : ℕ), WeierstrassLFunction → WeierstrassCoefficientBound →
    primeTraceReductionBounds → weightedRadicalDividesLevel → GammaZeroPeriodMultiplierBound m →
        CentralValueEichlerPeriodIdentity → SmallPrimeNonDivisor l →
    DerivativeAtOneBound C → PeriodLowerBound P → ShortModelHeightComparison s → TorsionCardBound t →
    InvariantLogPowerRegulatorBound R → MixedRadicalLevelBounds (mixedRadicalLevelConstant m l C P R t)

def RadicalBoundsFromLevelAndModularity : Prop :=
  ∀ (D : ℕ → ℕ) (S : ℕ → ℕ → ℕ → ℕ), CompatiblePeriodPairExists → WeierstrassLFunction → MinimalLevelOfFrickeEigenform →
    weightedRadicalDividesLevel → MinimalLevelDividesWeightedRadicalMul → LevelOnlyDegreeBound D → LevelDerivativeRegulatorBound S →
    WeierstrassFrickeModularity → WeightedRadicalDegreeBound (radicalDegreeConstant D) ∧
      RadicalDerivativeRegulatorBound (radicalDerivativeConstant S)

def ExplicitConstantsComputable2 : Prop :=
  ∀ K : ℕ → ℕ, Computable K →
    Computable (fun p : ℕ × ℕ × ℕ => explicitLevelDerivativeConstant K p.1 p.2.1 p.2.2) ∧
    Computable (explicitCentralNumeratorConstant K) ∧ Computable₂ (explicitLevelBasisHeightConstant K) ∧
    Computable (explicitRegulatorConstant K) ∧ Computable (explicitRegulatorBasisConstant K) ∧
    Computable (fun p : ℕ × ℕ × ℕ => explicitMixedRadicalLevelConstant K p.1 p.2.1 p.2.2) ∧
    Computable (explicitRadicalDegreeConstant K) ∧
    Computable (fun p : ℕ × ℕ × ℕ => explicitRadicalDerivativeConstant K p.1 p.2.1 p.2.2)

end ArithmeticResults
