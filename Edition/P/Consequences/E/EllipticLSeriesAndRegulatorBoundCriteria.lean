/- Reading edition
Defines analytic continuation, canonical height and torsion cardinality, then formulates
conditional bounds for L-series derivatives, rational period ratios, regulators and
generators of rational point subgroups.
-/

module
public import P.Consequences.C.CuspFormMassAndPeriodBounds
public import P.Consequences.E.EllipticHeightAndTorsionReductions

@[expose] public section

namespace ArithmeticResults

open StatementData Real Filter UpperHalfPlane CongruenceSubgroup
open scoped MatrixGroups ModularForm

def IsEntireLSeriesContinuation (a : ℕ → ℤ) (G : ℂ → ℂ) : Prop :=
  Differentiable ℂ G ∧ ∀ s : ℂ, 2 < s.re → G s = LSeries (fun n => (a n : ℂ)) s

def IsFrickeEigenform {M : ℕ} (f : CuspForm (Gamma0 M) 2) : Prop :=
  ∃ w : ℤˣ, ∀ τ τ' : ℍ, (M : ℂ) * τ * τ' = -1 → f τ' = ((w : ℤ) : ℂ) * M * (τ : ℂ) ^ 2 * f τ

def AdmissibleLFunctionExponent {M : ℕ} (f : CuspForm (Gamma0 M) 2) (G : ℂ → ℂ) (θ : ℝ) : Prop :=
  (θ = 0 ∧ ∀ s : ℂ, 1 < s.re → G s ≠ 0) ∨ (θ = 1 / 4 ∧ IsFrickeEigenform f)

open scoped Classical in
noncomputable def canonicalHeight5 (W : WeierstrassCurve ℚ) (P : W.toAffine.Point) : ℝ :=
  limUnder atTop fun m : ℕ => ((2 ^ m) • P).naiveHeight / 4 ^ m

open scoped Classical in
noncomputable def heightPairingDet2 (W : WeierstrassCurve ℚ) {k : ℕ} (P : Fin k → W.toAffine.Point) : ℝ :=
  (Matrix.of fun i j => (canonicalHeight5 W (P i + P j) - canonicalHeight5 W (P i) - canonicalHeight5 W (P j)) / 2).det

open scoped Classical in
noncomputable def rationalTorsionCard (W : WeierstrassCurve ℚ) : ℕ :=
  Nat.card (AddCommGroup.torsion W.toAffine.Point)

open scoped Classical in
def LDerivativePeriodRegulatorBound : Prop :=
  ∀ (r k : ℕ) (δ : ℝ), 0 < δ → ∃ C : ℝ, ∀ (W : WeierstrassCurve ℤ) (L : PeriodPair) (M : ℕ)
    (f : CuspForm (Gamma0 M) 2) (G : ℂ → ℂ) (θ : ℝ), isCompatibleModularCurveData W L f →
    IsEntireLSeriesContinuation (W.baseChange ℚ).LFunction G → AdmissibleLFunctionExponent f G θ →
    ∀ P : Fin k → (W.baseChange ℚ).toAffine.Point, LinearIndependent ℤ P →
      ‖iteratedDeriv r G 1‖ / r.factorial * (rationalTorsionCard (W.baseChange ℚ) : ℝ) ^ 2 ≤
        C * (M : ℝ) ^ (1 / 2 + θ + δ) * realPeriod (W.map (Int.castRingHom ℝ)) *
          heightPairingDet2 (W.baseChange ℚ) P

def CentralPeriodRatioDivisorBound : Prop :=
  ∀ δ : ℝ, 0 < δ → ∃ C : ℝ, ∀ (W : WeierstrassCurve ℤ) (L : PeriodPair) (M : ℕ)
    (f : CuspForm (Gamma0 M) 2) (G : ℂ → ℂ) (θ : ℝ), isCompatibleModularCurveData W L f →
    IsEntireLSeriesContinuation (W.baseChange ℚ).LFunction G → AdmissibleLFunctionExponent f G θ →
    ∀ Ω : ℝ, (∀ x : ℝ, (x : ℂ) ∈ L.lattice ↔ ∃ n : ℤ, x = n * Ω) → ∀ r : ℚ, G 1 = r * Ω → G 1 ≠ 0 →
      ∀ n : ℕ, (∀ p : ℕ, p.Prime → p ∣ n → (padicValNat p n : ℤ) ≤ padicValRat p r) → n ≠ 0 →
        (n : ℝ) ≤ C * (M : ℝ) ^ (1 / 2 + θ + δ)

open scoped Classical in
def SmallHeightSpanningFamilyBound : Prop :=
  ∀ (k : ℕ) (δ : ℝ), 0 < δ → ∃ C : ℝ, ∀ (W : WeierstrassCurve ℤ) (L : PeriodPair) (M : ℕ)
    (f : CuspForm (Gamma0 M) 2) (G : ℂ → ℂ) (θ : ℝ), isCompatibleModularCurveData W L f →
    IsEntireLSeriesContinuation (W.baseChange ℚ).LFunction G → AdmissibleLFunctionExponent f G θ →
    ∀ P : Fin k → (W.baseChange ℚ).toAffine.Point, LinearIndependent ℤ P →
      realPeriod (W.map (Int.castRingHom ℝ)) * heightPairingDet2 (W.baseChange ℚ) P ≤
        ‖iteratedDeriv k G 1‖ / k.factorial * (rationalTorsionCard (W.baseChange ℚ) : ℝ) ^ 2 →
      ∃ Q : Fin k → (W.baseChange ℚ).toAffine.Point,
        Submodule.span ℤ (Set.range Q) = Submodule.span ℤ (Set.range P) ∧
          ∀ i, canonicalHeight5 (W.baseChange ℚ) (Q i) ≤ C * (M : ℝ) ^ (1 / 2 + θ + δ)

open scoped Classical in
def RegulatorInvariantSizeLowerBound : Prop :=
  ∀ k : ℕ, ∃ c : ℝ, 0 < c ∧ ∀ W : WeierstrassCurve ℤ, W.Δ ≠ 0 → ImportedIsGloballyMinimal W →
    ∀ P : Fin k → (W.baseChange ℚ).toAffine.Point, LinearIndependent ℤ P →
      c * log (invariantSize (W.map (Int.castRingHom ℂ))) ^ k ≤ heightPairingDet2 (W.baseChange ℚ) P

def AbcImpliesEllipticLSeriesBounds : Prop := ExplicitEstimateStatements → LDerivativePeriodRegulatorBound ∧ CentralPeriodRatioDivisorBound ∧ SmallHeightSpanningFamilyBound ∧ RegulatorInvariantSizeLowerBound

def CuspFormMellinContinuation : Prop :=
  ∀ (M : ℕ) (f : CuspForm (Gamma0 M) 2) (a : ℕ → ℤ), 1 ≤ M → hasIntegralQCoefficients f a →
    (∃ G, IsEntireLSeriesContinuation a G) ∧ ∀ G, IsEntireLSeriesContinuation a G → ∀ s : ℂ,
      MellinConvergent (fun t : ℝ => f (ofComplex (Complex.I * t))) s ∧
      G s = (2 * π : ℂ) ^ s / Complex.Gamma s * mellin (fun t : ℝ => f (ofComplex (Complex.I * t))) s

def UniformSlashCuspDecay : Prop :=
  ∃ C : ℝ, ∀ (M : ℕ) (f : CuspForm (Gamma0 M) 2) (a : ℕ → ℤ), 1 ≤ M → hasIntegralQCoefficients f a →
    satisfiesDivisorSqrtBound a → ∀ (σ : SL(2, ℤ)) (τ : ℍ), 2 ≤ τ.im →
      ‖((f : ℍ → ℂ) ∣[(2 : ℤ)] σ) τ‖ ≤ C * (M : ℝ) ^ 3 * exp (-τ.im / M)

def AuxiliaryBoundsImplySlashCuspDecay : Prop := StripParsevalFormula → CuspFormNormCosetDecompositionAndBound → SlashIntegralChangeOfVariables → peterssonNormBoundOfCoefficients → UniformSlashCuspDecay

def ReciprocalGammaStripBound : Prop :=
  ∃ C : ℝ, ∀ s : ℂ, 0 ≤ s.re → s.re ≤ 12 → ‖(Complex.Gamma s)⁻¹‖ ≤ exp (C * (1 + |s.im|))

def LSeriesVerticalStripBound : Prop :=
  ∃ C : ℝ, ∀ (M : ℕ) (f : CuspForm (Gamma0 M) 2) (a : ℕ → ℤ) (G : ℂ → ℂ), 1 ≤ M → hasIntegralQCoefficients f a →
    satisfiesDivisorSqrtBound a → IsEntireLSeriesContinuation a G → ∀ s : ℂ, 0 ≤ s.re → s.re ≤ 12 →
      ‖G s‖ ≤ exp (C * (1 + |s.im| + log M))

def MellinAndDecayImplyStripBound : Prop := CuspFormMellinContinuation → UniformSlashCuspDecay → ReciprocalGammaStripBound → LSeriesVerticalStripBound

def ZeroFreeNearOneGrowthBound : Prop :=
  ∀ A δ : ℝ, 0 < δ → ∃ C ρ : ℝ, 0 < ρ ∧ ∀ (G : ℂ → ℂ) (m : ℝ), 0 ≤ m → Differentiable ℂ G →
    (∀ s : ℂ, 1 < s.re → G s ≠ 0) → (∀ s : ℂ, 4 ≤ s.re → ‖G s - 1‖ ≤ 1 / 2) →
    (∀ s : ℂ, 0 ≤ s.re → s.re ≤ 12 → ‖G s‖ ≤ exp (A * (1 + |s.im| + m))) →
      ∀ s : ℂ, ‖s - 1‖ ≤ ρ → ‖G s‖ ≤ C * exp (δ * m)

def LSeriesDerivativeAtOneBound : Prop :=
  ∀ (r : ℕ) (δ : ℝ), 0 < δ → ∃ C : ℝ, ∀ (M : ℕ) (f : CuspForm (Gamma0 M) 2) (a : ℕ → ℤ) (G : ℂ → ℂ)
    (θ : ℝ), 1 ≤ M → hasIntegralQCoefficients f a → a 1 = 1 → satisfiesDivisorSqrtBound a → IsEntireLSeriesContinuation a G →
    AdmissibleLFunctionExponent f G θ → ‖iteratedDeriv r G 1‖ ≤ C * (M : ℝ) ^ (θ + δ)

def FrickeNearOneGrowthBound : Prop :=
  ∀ δ : ℝ, 0 < δ → ∃ C ρ : ℝ, 0 < ρ ∧ ∀ (M : ℕ) (f : CuspForm (Gamma0 M) 2) (a : ℕ → ℤ) (G : ℂ → ℂ),
    1 ≤ M → hasIntegralQCoefficients f a → satisfiesDivisorSqrtBound a → IsEntireLSeriesContinuation a G → IsFrickeEigenform f →
      ∀ s : ℂ, ‖s - 1‖ ≤ ρ → ‖G s‖ ≤ C * (M : ℝ) ^ (1 / 4 + δ)

def MellinDivisorBoundsImplyFrickeGrowth : Prop := CuspFormMellinContinuation → DivisorCountPowerBound → FrickeNearOneGrowthBound

def GrowthBoundsImplyDerivativeBound : Prop := LSeriesVerticalStripBound → ZeroFreeNearOneGrowthBound → FrickeNearOneGrowthBound → LSeriesDerivativeAtOneBound

def CentralValueEichlerPeriodIdentity : Prop :=
  ∀ (W : WeierstrassCurve ℤ) (M l : ℕ) (f : CuspForm (Gamma0 M) 2) (a : ℕ → ℤ) (G : ℂ → ℂ), 1 ≤ M →
    satisfiesWeierstrassRecurrence W a → hasIntegralQCoefficients f a → IsEntireLSeriesContinuation a G → l.Prime → ¬ l ∣ M → ¬ (l : ℤ) ∣ W.Δ →
      ∃ γ ∈ Gamma0 M, ((l + 1 - primeTrace W l : ℤ) : ℂ) * G 1 = eichlerIntegral a (γ • I) - eichlerIntegral a I

def MellinEichlerImplyCentralIdentity : Prop := CuspFormMellinContinuation → EichlerPeriodStatement → CentralValueEichlerPeriodIdentity

def SmallPrimeNotDividingLevel : Prop :=
  ∃ C : ℝ, ∀ M : ℕ, 1 ≤ M → ∃ l : ℕ, l.Prime ∧ ¬ l ∣ M ∧ (l : ℝ) ≤ C * log (2 * M)

def CentralPeriodRatioBoundAssembly : Prop :=
  WeierstrassLFunction → WeierstrassCoefficientBound → primeTraceReductionBounds → weightedRadicalDividesLevel → logarithmicPeriodMultiplierBound → CentralValueEichlerPeriodIdentity →
    SmallPrimeNotDividingLevel → LSeriesDerivativeAtOneBound → PeriodConductorLowerBounds → CentralPeriodRatioDivisorBound

def ReducedBasisProductBound : Prop :=
  ∀ (k : ℕ) (B : Matrix (Fin k) (Fin k) ℝ) (μ : ℝ), B.IsSymm → 0 < μ →
    (∀ v : Fin k → ℤ, v ≠ 0 → μ ≤ ∑ i, ∑ j, B i j * v i * v j) →
      ∃ U : GL (Fin k) ℤ, ∏ l, ∑ i, ∑ j, B i j * U l i * U l j ≤ (4 / 3) ^ (k * (k - 1) / 2) * B.det

open scoped Classical in
def HeightPreservingShortModelReduction : Prop :=
  ∃ c : ℝ, 0 < c ∧ ∀ W : WeierstrassCurve ℤ, W.Δ ≠ 0 → ImportedIsGloballyMinimal W → ∃ (A B : ℤ)
    (e : (W.baseChange ℚ).toAffine.Point ≃+ ShortCurvePoint A B), shortDiscriminantFactor A B ≠ 0 ∧ IsFourthSixthPrimitive A B ∧
      c * log (invariantSize (W.map (Int.castRingHom ℂ))) ≤ shortCurveHeight A B ∧
      ∀ P, canonicalHeight5 (W.baseChange ℚ) P = canonicalHeight4 (e P)

def ShortModelReductionOfScaleBound : Prop := MinimalModelCommonScaleBound → CanonicalHeightConvergence → HeightPreservingShortModelReduction

def RegulatorLowerBoundOfBasisReduction : Prop :=
  HeightPreservingShortModelReduction → CanonicalHeightParallelogram → CanonicalHeightLowerBound2 → ReducedBasisProductBound → RegulatorInvariantSizeLowerBound

def DerivativeRegulatorBoundAssembly : Prop :=
  WeierstrassLFunction → WeierstrassCoefficientBound → weightedRadicalDividesLevel → LSeriesDerivativeAtOneBound → PeriodConductorLowerBounds →
    HeightPreservingShortModelReduction → UniformTorsionCardBound → RegulatorInvariantSizeLowerBound → LDerivativePeriodRegulatorBound

def SmallGeneratorsOfRegulatorBound : Prop :=
  LDerivativePeriodRegulatorBound → RealPeriodLowerBound → HeightPreservingShortModelReduction → CanonicalHeightParallelogram → CanonicalHeightLowerBound2 → ReducedBasisProductBound →
    SmallHeightSpanningFamilyBound

end ArithmeticResults
