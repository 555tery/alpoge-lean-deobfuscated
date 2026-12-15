/- Reading edition
Defines Eichler integrals, lattice periods and fiber cardinalities, and formulates how
coefficient estimates, period bounds and curve invariant bounds imply a modular degree
estimate.
-/

module
public import P.Consequences.E.EllipticPeriodsAndHeightConductorBounds

@[expose] public section

namespace ArithmeticResults

open StatementData Real MeasureTheory UpperHalfPlane CongruenceSubgroup
open scoped MatrixGroups ModularForm

noncomputable def primeTrace (W : WeierstrassCurve ℤ) (p : ℕ) : ℤ :=
  p - Nat.card {z : ZMod p × ZMod p // (W.map (Int.castRingHom (ZMod p))).toAffine.Equation z.1 z.2}

def goodReductionIndicator (W : WeierstrassCurve ℤ) (p : ℕ) : ℤ := if (p : ℤ) ∣ W.Δ then 0 else 1

def satisfiesWeierstrassRecurrence (W : WeierstrassCurve ℤ) (a : ℕ → ℤ) : Prop :=
  a 0 = 0 ∧ a 1 = 1 ∧ ∀ p n : ℕ, p.Prime →
    a (p * n) = primeTrace W p * a n - if p ∣ n then goodReductionIndicator W p * p * a (n / p) else 0

def hasIntegralQCoefficients {M : ℕ} (f : CuspForm (Gamma0 M) 2) (a : ℕ → ℤ) : Prop :=
  ∀ n : ℕ, (qExpansion 1 f).coeff n = (a n : ℂ)

noncomputable def eichlerQSeries (a : ℕ → ℤ) (q : ℂ) : ℂ := ∑' n : ℕ, (a n : ℂ) / n * q ^ n

noncomputable def eichlerIntegral (a : ℕ → ℤ) (τ : ℍ) : ℂ := eichlerQSeries a (Function.Periodic.qParam 1 τ)

def hasScaledLatticePeriods (Γ : Subgroup SL(2, ℤ)) (a : ℕ → ℤ) (c : ℕ) (L : PeriodPair) : Prop :=
  ∀ γ ∈ Γ, ∀ τ : ℍ, c * (eichlerIntegral a (γ • τ) - eichlerIntegral a τ) ∈ L.lattice

noncomputable def eichlerFiberDegree (Γ : Subgroup SL(2, ℤ)) (a : ℕ → ℤ) (c : ℕ) (L : PeriodPair) : ℕ∞ :=
  ⨆ w : ℂ, {x : MulAction.orbitRel.Quotient Γ ℍ |
    ∃ τ : ℍ, Quotient.mk'' τ = x ∧ c * eichlerIntegral a τ - w ∈ L.lattice}.encard

noncomputable def peterssonNormSquared {M : ℕ} (f : CuspForm (Gamma0 M) 2) : ℝ :=
  ∑ᶠ σ : SL(2, ℤ) ⧸ Gamma0 M, ∫ z in ((↑) : ℍ → ℂ) '' ModularGroup.fd,
    ‖((f : ℍ → ℂ) ∣[(2 : ℤ)] (σ.out)⁻¹) (ofComplex z)‖ ^ 2

def isCompatibleModularCurveData (W : WeierstrassCurve ℤ) (L : PeriodPair) {M : ℕ} (f : CuspForm (Gamma0 M) 2) :
    Prop :=
  W.Δ ≠ 0 ∧ ImportedIsGloballyMinimal W ∧ IsCompatiblePeriodPair (W.map (Int.castRingHom ℂ)) L ∧ 1 ≤ M ∧
    hasIntegralQCoefficients f (W.baseChange ℚ).LFunction

def modularDegreeUpperBound : Prop :=
  ∀ δ : ℝ, 0 < δ → ∃ C : ℝ, ∀ (W : WeierstrassCurve ℤ) (L : PeriodPair) (M : ℕ)
    (f : CuspForm (Gamma0 M) 2), isCompatibleModularCurveData W L f →
      ∃ c D : ℕ, 1 ≤ c ∧ hasScaledLatticePeriods (Gamma0 M) (W.baseChange ℚ).LFunction c L ∧
        eichlerFiberDegree (Gamma0 M) (W.baseChange ℚ).LFunction c L = D ∧ (D : ℝ) ≤ C * (M : ℝ) ^ (2 + δ)

def modularDegreeBoundOfAbc : Prop := ExplicitEstimateStatements → modularDegreeUpperBound

def logarithmicPeriodMultiplierBound : Prop :=
  ∃ C : ℝ, ∀ (W : WeierstrassCurve ℤ) (L : PeriodPair) (M : ℕ) (f : CuspForm (Gamma0 M) 2)
    (a : ℕ → ℤ), W.Δ ≠ 0 → IsCompatiblePeriodPair (W.map (Int.castRingHom ℂ)) L → 1 ≤ M →
    satisfiesWeierstrassRecurrence W a → hasIntegralQCoefficients f a →
      ∃ c : ℕ, 1 ≤ c ∧ (c : ℝ) ≤ C * log (2 * M) ∧ hasScaledLatticePeriods (Gamma0 M) a c L

def fiberDegreeCovolumeBound : Prop :=
  ∀ (M : ℕ) (f : CuspForm (Gamma0 M) 2) (a : ℕ → ℤ) (c : ℕ) (L : PeriodPair), 1 ≤ M → 1 ≤ c →
    a 1 ≠ 0 → hasIntegralQCoefficients f a → hasScaledLatticePeriods (Gamma0 M) a c L →
      ∃ D : ℕ, eichlerFiberDegree (Gamma0 M) a c L = D ∧
        D * periodCovolume L ≤ 4 * π ^ 2 * (c : ℝ) ^ 2 * peterssonNormSquared f

def fiberDegreeCovolumeIdentity : Prop :=
  ∀ (M : ℕ) (f : CuspForm (Gamma0 M) 2) (a : ℕ → ℤ) (c D : ℕ) (L : PeriodPair), 1 ≤ M → 1 ≤ c →
    a 1 ≠ 0 → hasIntegralQCoefficients f a → hasScaledLatticePeriods (Gamma0 M) a c L → eichlerFiberDegree (Gamma0 M) a c L = D →
      D * periodCovolume L = 4 * π ^ 2 * (c : ℝ) ^ 2 * peterssonNormSquared f

def satisfiesDivisorSqrtBound (a : ℕ → ℤ) : Prop := ∀ n : ℕ, |(a n : ℝ)| ≤ n.divisors.card * √n

def peterssonNormBoundOfCoefficients : Prop :=
  ∀ δ : ℝ, 0 < δ → ∃ C : ℝ, ∀ (M : ℕ) (f : CuspForm (Gamma0 M) 2) (a : ℕ → ℤ), 1 ≤ M →
    hasIntegralQCoefficients f a → satisfiesDivisorSqrtBound a → peterssonNormSquared f ≤ C * (M : ℝ) ^ (1 + δ)

def primeTraceReductionBounds : Prop :=
  ∀ (W : WeierstrassCurve ℤ) (p : ℕ), p.Prime →
    (¬ (p : ℤ) ∣ W.Δ → primeTrace W p ^ 2 ≤ 4 * p) ∧
    ((p : ℤ) ∣ W.Δ → primeTrace W p ^ 2 = if (p : ℤ) ∣ W.c₄ then 0 else 1)

def WeierstrassCoefficientBound : Prop :=
  ∀ (W : WeierstrassCurve ℤ) (a : ℕ → ℤ), satisfiesWeierstrassRecurrence W a → satisfiesDivisorSqrtBound a

def coefficientBoundOfPrimeTraceBounds : Prop := primeTraceReductionBounds → WeierstrassCoefficientBound

def WeierstrassLFunction : Prop :=
  ∀ W : WeierstrassCurve ℤ, W.Δ ≠ 0 → ImportedIsGloballyMinimal W →
    satisfiesWeierstrassRecurrence W (W.baseChange ℚ).LFunction

def weightedRadicalDividesLevel : Prop :=
  ∀ (W : WeierstrassCurve ℤ) (M : ℕ) (f : CuspForm (Gamma0 M) 2) (a : ℕ → ℤ), W.Δ ≠ 0 →
    satisfiesWeierstrassRecurrence W a → hasIntegralQCoefficients f a → curveWeightedRadical W ∣ M

def InvariantSizeBoundOfJointEstimates : Prop :=
  WeierstrassLFunction → WeierstrassCoefficientBound → weightedRadicalDividesLevel → logarithmicPeriodMultiplierBound → fiberDegreeCovolumeBound →
    peterssonNormBoundOfCoefficients → PeriodCovolumeLowerBound → SzpiroInvariantBound → modularDegreeUpperBound

def EichlerPeriodStatement : Prop :=
  ∀ (M : ℕ) (f : CuspForm (Gamma0 M) 2) (a : ℕ → ℤ), 1 ≤ M → hasIntegralQCoefficients f a →
    AnalyticOnNhd ℂ (eichlerQSeries a) (Metric.ball 0 1) ∧
    (∀ (σ : SL(2, ℤ)) (τ : ℍ), HasDerivAt (fun z : ℂ => eichlerIntegral a (σ • ofComplex z))
      (2 * π * Complex.I * ((f : ℍ → ℂ) ∣[(2 : ℤ)] σ) τ) τ) ∧
    (∀ γ ∈ Gamma0 M, ∀ τ τ' : ℍ,
      eichlerIntegral a (γ • τ) - eichlerIntegral a τ = eichlerIntegral a (γ • τ') - eichlerIntegral a τ') ∧
    ∀ σ : SL(2, ℤ), ∃ l : ℂ, Filter.Tendsto (fun τ : ℍ => eichlerIntegral a (σ • τ)) atImInfty (nhds l)

open scoped Classical in
noncomputable def uniformizedNegInverseY (W : WeierstrassCurve ℂ) (L : PeriodPair) (z : ℂ) : ℂ :=
  if z ∈ L.lattice then 0
  else -2 / (L.derivWeierstrassP z - W.a₁ * (L.weierstrassP z - W.b₂ / 12) - W.a₃)

def eichlerNegInverseYIntegralExpansion : Prop :=
  ∀ (W : WeierstrassCurve ℤ) (L : PeriodPair) (a : ℕ → ℤ), W.Δ ≠ 0 →
    IsCompatiblePeriodPair (W.map (Int.castRingHom ℂ)) L → satisfiesWeierstrassRecurrence W a →
      ∃ b : ℕ → ℤ, ∀ᶠ q in nhds (0 : ℂ),
        HasSum (fun n : ℕ => (b n : ℂ) * q ^ n) (uniformizedNegInverseY (W.map (Int.castRingHom ℂ)) L (eichlerQSeries a q))

def boundedGammaZeroPeriodTransfer : Prop :=
  ∀ (W : WeierstrassCurve ℤ) (M : ℕ) (f : CuspForm (Gamma0 M) 2) (a : ℕ → ℤ), 1 ≤ M →
    satisfiesWeierstrassRecurrence W a → hasIntegralQCoefficients f a → ∃ m : ℕ, 1 ≤ m ∧ m ≤ 60 ∧
      ∀ γ ∈ Gamma0 M, ∃ γ' ∈ Gamma1 M, ∀ τ : ℍ,
        m * (eichlerIntegral a (γ • τ) - eichlerIntegral a τ) = eichlerIntegral a (γ' • τ) - eichlerIntegral a τ

end ArithmeticResults
