/- Reading edition
Defines bounds linking L-series derivatives of modular elliptic curves to periods,
invariant size, conductor, reduced Mordell–Weil bases and torsion, plus reductions
deriving them from abc and auxiliary inputs.
-/

module
public import P.Consequences.E.EllipticLSeriesAndRegulatorBoundCriteria

@[expose] public section

namespace ArithmeticResults

open StatementData Real Filter UpperHalfPlane CongruenceSubgroup
open scoped MatrixGroups ModularForm

def LSeriesDerivativePeriodBound : Prop :=
  ∀ (r : ℕ) (δ : ℝ), 0 < δ → ∃ C : ℝ, ∀ (W : WeierstrassCurve ℤ) (L : PeriodPair) (M : ℕ)
    (f : CuspForm (Gamma0 M) 2) (G : ℂ → ℂ) (θ : ℝ), isCompatibleModularCurveData W L f →
    IsEntireLSeriesContinuation (W.baseChange ℚ).LFunction G → AdmissibleLFunctionExponent f G θ → ∀ Ω : ℝ,
      (Ω = realPeriod (W.map (Int.castRingHom ℝ)) ∨ ∃ ω ∈ L.lattice, ω ≠ 0 ∧ Ω = ‖ω‖) →
        ‖iteratedDeriv r G 1‖ ≤
          C * (M : ℝ) ^ (θ + δ) * invariantSize (W.map (Int.castRingHom ℂ)) ^ (1 / 12 : ℝ) * Ω

def LSeriesDerivativePeriodReduction : Prop :=
  WeierstrassLFunction → WeierstrassCoefficientBound → LSeriesDerivativeAtOneBound → RealPeriodLowerBound → LatticePeriodLowerBound → LSeriesDerivativePeriodBound

def PeriodDenominatorBound : Prop :=
  ∀ δ : ℝ, 0 < δ → ∃ C : ℝ, ∀ (W : WeierstrassCurve ℤ) (L : PeriodPair) (M : ℕ)
    (f : CuspForm (Gamma0 M) 2), isCompatibleModularCurveData W L f →
      ∃ c D : ℕ, 1 ≤ c ∧ hasScaledLatticePeriods (Gamma0 M) (W.baseChange ℚ).LFunction c L ∧
        eichlerFiberDegree (Gamma0 M) (W.baseChange ℚ).LFunction c L = D ∧
        (D : ℝ) ≤ C * (M : ℝ) ^ (1 + δ) * invariantSize (W.map (Int.castRingHom ℂ)) ^ (1 / 6 : ℝ)

def PeriodDenominatorReduction : Prop :=
  WeierstrassLFunction → WeierstrassCoefficientBound → logarithmicPeriodMultiplierBound → fiberDegreeCovolumeBound → peterssonNormBoundOfCoefficients →
    PeriodCovolumeLowerBound → PeriodDenominatorBound

open scoped Classical in
def ReducedMordellWeilBasisExists : Prop :=
  ∀ k : ℕ, ∃ C : ℝ, ∀ W : WeierstrassCurve ℤ, W.Δ ≠ 0 → ImportedIsGloballyMinimal W →
    ∀ P : Fin k → (W.baseChange ℚ).toAffine.Point, LinearIndependent ℤ P →
      ∃ Q : Fin k → (W.baseChange ℚ).toAffine.Point,
        Submodule.span ℤ (Set.range Q) = Submodule.span ℤ (Set.range P) ∧
          ∀ i, canonicalHeight5 (W.baseChange ℚ) (Q i) ≤ C * heightPairingDet2 (W.baseChange ℚ) P

def ReducedBasisReduction : Prop :=
  HeightPreservingShortModelReduction → CanonicalHeightParallelogram → CanonicalHeightLowerBound2 → ReducedBasisProductBound → ReducedMordellWeilBasisExists

open scoped Classical in
def TorsionAndCanonicalHeightBasics : Prop :=
  ∀ W : WeierstrassCurve ℚ, W.Δ ≠ 0 → 1 ≤ rationalTorsionCard W ∧
    (∀ P : W.toAffine.Point, Tendsto (fun m : ℕ => ((2 ^ m) • P).naiveHeight / 4 ^ m) atTop
      (nhds (canonicalHeight5 W P))) ∧
    ∀ x y h, (WeierstrassCurve.Affine.Point.some x y h : W.toAffine.Point).naiveHeight =
      log (max |(x.num : ℝ)| x.den)

def RealPeriodFromLatticeGenerator : Prop :=
  ∀ (W : WeierstrassCurve ℝ) (L : PeriodPair) (Ω : ℝ), IsCompatiblePeriodPair (W.map Complex.ofRealHom) L →
    (∀ x : ℝ, (x : ℂ) ∈ L.lattice ↔ ∃ n : ℤ, x = n * Ω) →
      realPeriod W = if 0 < W.Δ then 2 * |Ω| else |Ω|

def RealPeriodReduction : Prop := WeierstrassPFiberDescription → EvenEisensteinRecurrence → RealPeriodFromLatticeGenerator

open scoped Classical in
def EllipticLSeriesArithmeticBounds : Prop :=
  ∀ (r k : ℕ) (δ : ℝ), 0 < δ → ∃ C : ℝ, 1 ≤ C ∧ ∀ (W : WeierstrassCurve ℤ) (L : PeriodPair) (M : ℕ)
    (f : CuspForm (Gamma0 M) 2) (G : ℂ → ℂ) (θ B : ℝ), isCompatibleModularCurveData W L f →
    IsEntireLSeriesContinuation (W.baseChange ℚ).LFunction G → AdmissibleLFunctionExponent f G θ →
    B = C * (curveWeightedRadical W : ℝ) ^ (1 / 2 + δ) * (M : ℝ) ^ (θ + δ) →
      (∀ P : Fin k → (W.baseChange ℚ).toAffine.Point, LinearIndependent ℤ P →
        ‖iteratedDeriv r G 1‖ * (rationalTorsionCard (W.baseChange ℚ) : ℝ) ^ 2 ≤
          B * realPeriod (W.map (Int.castRingHom ℝ)) * heightPairingDet2 (W.baseChange ℚ) P) ∧
      (G 1 ≠ 0 → ∃ Ω : ℝ, (∀ x : ℝ, (x : ℂ) ∈ L.lattice ↔ ∃ n : ℤ, x = n * Ω) ∧
        ∀ s : ℚ, G 1 = s * Ω → ∀ n : ℕ, n ≠ 0 →
          (∀ p : ℕ, p.Prime → p ∣ n → (padicValNat p n : ℤ) ≤ padicValRat p s) → (n : ℝ) ≤ B)

def EllipticLSeriesBoundsReduction : Prop :=
  WeierstrassLFunction → WeierstrassCoefficientBound → primeTraceReductionBounds → weightedRadicalDividesLevel → logarithmicPeriodMultiplierBound → CentralValueEichlerPeriodIdentity →
    SmallPrimeNotDividingLevel → LSeriesDerivativeAtOneBound → PeriodConductorLowerBounds → HeightPreservingShortModelReduction → UniformTorsionCardBound → RegulatorInvariantSizeLowerBound →
      EllipticLSeriesArithmeticBounds

def AbcImpliesEllipticBounds : Prop := ExplicitEstimateStatements → EllipticLSeriesArithmeticBounds ∧ ReducedMordellWeilBasisExists

end ArithmeticResults
