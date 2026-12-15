/- Reading edition
Defines reductions linking minimal modular levels, residue-class projections, shear
eigenvalues, and period estimates to bounds for elliptic curve modular data and L-function
derivatives.
-/

module
public import P.Consequences.M.ModularTranslateAndPeriodClassBounds
public import P.Consequences.E.EllipticLSeriesAndRegulatorBoundCriteria

@[expose] public section

namespace ArithmeticResults

open StatementData Real UpperHalfPlane CongruenceSubgroup
open scoped MatrixGroups ModularForm

def HasWeightTwoCuspForm (a : ℕ → ℤ) (M : ℕ) : Prop := ∃ f : CuspForm (Gamma0 M) 2, hasIntegralQCoefficients f a

def IsMinimalCuspLevel (a : ℕ → ℤ) (M : ℕ) : Prop :=
  1 ≤ M ∧ HasWeightTwoCuspForm a M ∧ ∀ p : ℕ, p.Prime → p ∣ M → ¬ HasWeightTwoCuspForm a (M / p)

def MinimalLevelDividesWeightedRadicalMul : Prop :=
  ∀ (W : WeierstrassCurve ℤ) (a : ℕ → ℤ) (M : ℕ), W.Δ ≠ 0 → satisfiesWeierstrassRecurrence W a → IsMinimalCuspLevel a M →
    M ∣ 2 ^ 12 * 3 ^ 3 * curveWeightedRadical W

def WeierstrassFrickeModularity : Prop :=
  ∀ W : WeierstrassCurve ℚ, W.Δ ≠ 0 → ∃ (M : ℕ) (f : CuspForm (Gamma0 M) 2), 1 ≤ M ∧
    hasIntegralQCoefficients f W.LFunction ∧ IsFrickeEigenform f

def ModularPeriodDegreeBound : Prop :=
  ∀ δ : ℝ, 0 < δ → ∃ C : ℝ, ∀ W : WeierstrassCurve ℤ, W.Δ ≠ 0 → ImportedIsGloballyMinimal W →
    ∃ (L : PeriodPair) (M : ℕ) (f : CuspForm (Gamma0 M) 2) (c D : ℕ), isCompatibleModularCurveData W L f ∧
      curveWeightedRadical W ∣ M ∧ M ∣ 2 ^ 12 * 3 ^ 3 * curveWeightedRadical W ∧ 1 ≤ c ∧
      hasScaledLatticePeriods (Gamma0 M) (W.baseChange ℚ).LFunction c L ∧
      eichlerFiberDegree (Gamma0 M) (W.baseChange ℚ).LFunction c L = D ∧
      (D : ℝ) ≤ C * (curveWeightedRadical W : ℝ) ^ (2 + δ)

open scoped Classical in
def LDerivativeTorsionPeriodBound : Prop :=
  ∀ (r k : ℕ) (δ : ℝ), 0 < δ → ∃ C : ℝ, ∀ (W : WeierstrassCurve ℤ) (G : ℂ → ℂ) (θ : ℝ), W.Δ ≠ 0 →
    ImportedIsGloballyMinimal W → IsEntireLSeriesContinuation (W.baseChange ℚ).LFunction G →
    (θ = 1 / 4 ∨ θ = 0 ∧ ∀ s : ℂ, 1 < s.re → G s ≠ 0) →
    ∀ P : Fin k → (W.baseChange ℚ).toAffine.Point, LinearIndependent ℤ P →
      ‖iteratedDeriv r G 1‖ / r.factorial * (rationalTorsionCard (W.baseChange ℚ) : ℝ) ^ 2 ≤
        C * (curveWeightedRadical W : ℝ) ^ (1 / 2 + θ + δ) * realPeriod (W.map (Int.castRingHom ℝ)) *
          heightPairingDet2 (W.baseChange ℚ) P

def AbcModularityToPeriodBounds : Prop := ExplicitEstimateStatements → WeierstrassFrickeModularity → ModularPeriodDegreeBound ∧ LDerivativeTorsionPeriodBound

def LevelDescentOfGammaZeroInvariance : Prop :=
  ∀ (M N : ℕ) (f : CuspForm (Gamma0 M) 2) (a : ℕ → ℤ), 1 ≤ M → 1 ≤ N → hasIntegralQCoefficients f a →
    (∀ γ ∈ Gamma0 N, (f : ℍ → ℂ) ∣[(2 : ℤ)] γ = f) → HasWeightTwoCuspForm a N

def MinimalLevelOfFrickeEigenform : Prop :=
  ∀ (M : ℕ) (f : CuspForm (Gamma0 M) 2) (a : ℕ → ℤ), 1 ≤ M → hasIntegralQCoefficients f a → a 1 ≠ 0 →
    IsFrickeEigenform f → IsMinimalCuspLevel a M

def GammaZeroShearGeneration : Prop :=
  ∀ N p : ℕ, p.Prime → Gamma0 (p * N) ⊔ Subgroup.zpowers (lowerUnipotent3 N) = Gamma0 N

def PrimeExclusionOfHeckeRecurrence : Prop :=
  ∀ (a : ℕ → ℤ) (M p : ℕ) (e : ℤ), p.Prime → IsMinimalCuspLevel a M →
    (∀ n, a (p * n) = e * a n - if p ∣ n then p * a (n / p) else 0) → ¬ p ∣ M

def HeckePrimeExclusionReduction : Prop := LevelDescentOfGammaZeroInvariance → GammaZeroShearGeneration → PrimePowerCosetPermutation → PrimeExclusionOfHeckeRecurrence

def PrimeSquareExclusionOfNonzeroUp : Prop :=
  ∀ (a : ℕ → ℤ) (M p : ℕ) (e : ℤ), p.Prime → IsMinimalCuspLevel a M → e ≠ 0 → (∀ n, a (p * n) = e * a n) →
    ¬ p ^ 2 ∣ M

def UpPrimeSquareExclusionReduction : Prop := LevelDescentOfGammaZeroInvariance → GammaZeroShearGeneration → PrimeSquareExclusionOfNonzeroUp

noncomputable def residueClassSeries (a : ℕ → ℤ) (h : ℕ) (x : ZMod h) (τ : ℍ) : ℂ :=
  ∑' n : ℕ, if (n : ZMod h) = x then (a n : ℂ) * Function.Periodic.qParam 1 τ ^ n else 0

def ResidueClassCuspFormExistence : Prop :=
  ∀ (a : ℕ → ℤ) (M h : ℕ) (x : ZMod h), 1 ≤ M → h ^ 2 ∣ M → HasWeightTwoCuspForm a M →
    ∃ g : CuspForm (Gamma1 M) 2, (g : ℍ → ℂ) = residueClassSeries a h x

noncomputable def shearFourierProjection (a : ℕ → ℤ) (M h : ℕ) [NeZero h] (t : ZMod h) : ℍ → ℂ :=
  ∑ x : (ZMod h)ˣ, ∑ k : ZMod h, ((h : ℂ)⁻¹ * ZMod.stdAddChar (-(t * ((x⁻¹ : (ZMod h)ˣ) : ZMod h) * k))) •
    residueClassSeries a h x ∣[(2 : ℤ)] (lowerUnipotent3 (M / h) ^ k.val)

def ShearSupportAndProjectionModularity : Prop :=
  ∀ (a : ℕ → ℤ) (M h : ℕ) [NeZero h], 1 ≤ M → h ^ 3 ∣ M → HasWeightTwoCuspForm a M →
    (∀ (x : ZMod h) (k n : ℕ), (n : ZMod h) ≠ x →
      (qExpansion 1 (residueClassSeries a h x ∣[(2 : ℤ)] (lowerUnipotent3 (M / h) ^ k))).coeff n = 0) ∧
    ∀ t : ZMod h, ∃ g : CuspForm (Gamma0 M) 2, (g : ℍ → ℂ) = shearFourierProjection a M h t

def ShearProjectionModularityReduction : Prop := ResidueClassCuspFormExistence → ShearSupportAndProjectionModularity

def ShearProjectionHeckeRecurrence : Prop :=
  ∀ (a : ℕ → ℤ) (M h l : ℕ) [NeZero h] (e : ℤ) (t : ZMod h), 1 ≤ M → h ^ 3 ∣ M → HasWeightTwoCuspForm a M →
    l.Prime → ¬ l ∣ h → (∀ n, a (l * n) = e * a n - if l ∣ n ∧ ¬ l ∣ M then l * a (n / l) else 0) →
      ∀ n, (qExpansion 1 (shearFourierProjection a M h t)).coeff (l * n) =
        e * (qExpansion 1 (shearFourierProjection a M h t)).coeff n -
          if l ∣ n ∧ ¬ l ∣ M then l * (qExpansion 1 (shearFourierProjection a M h t)).coeff (n / l) else 0

def ProjectionHeckeRecurrenceReduction : Prop := ShearSupportAndProjectionModularity → ShearProjectionHeckeRecurrence

def PrimitiveShearEigenvalueExistence : Prop :=
  ∀ (W : WeierstrassCurve ℤ) (a : ℕ → ℤ) (M p α : ℕ) [NeZero (p ^ α)], W.Δ ≠ 0 → satisfiesWeierstrassRecurrence W a →
    IsMinimalCuspLevel a M → p.Prime → 1 ≤ α → (p ^ α) ^ 3 ∣ M → ∃ t : (ZMod (p ^ α))ˣ,
      residueClassSeries a (p ^ α) 1 ∣[(2 : ℤ)] lowerUnipotent3 (M / p ^ α) =
        ZMod.stdAddChar (t : ZMod (p ^ α)) • residueClassSeries a (p ^ α) 1

def PrimitiveShearEigenvalueReduction : Prop :=
  ShearSupportAndProjectionModularity → ShearProjectionHeckeRecurrence → PrimeExclusionOfHeckeRecurrence → PrimeSquareExclusionOfNonzeroUp → PrimeDividesLevelOfRecurrence → LevelDescentOfGammaZeroInvariance →
    GammaZeroShearGeneration → PrimitiveShearEigenvalueExistence

def WeightFourEisensteinRepresentation : Prop :=
  ∀ (M : ℕ) (g : ModularForm (Gamma1 M) 4), 5 ≤ M → ∃ (A B : MvPolynomial (Fin 3) ℂ) (k : ℕ),
    A.IsWeightedHomogeneous ![4, 6, 4] k ∧ B.IsWeightedHomogeneous ![4, 6, 4] (k + 4) ∧
    (∃ τ : ℍ, MvPolynomial.eval ![ModularForm.E₄ τ, ModularForm.E₆ τ, restrictedEisensteinSeries M τ] A ≠ 0) ∧
    ∀ τ : ℍ, MvPolynomial.eval ![ModularForm.E₄ τ, ModularForm.E₆ τ, restrictedEisensteinSeries M τ] A * g τ =
      MvPolynomial.eval ![ModularForm.E₄ τ, ModularForm.E₆ τ, restrictedEisensteinSeries M τ] B

def EisensteinRepresentationReduction : Prop := GammaOneEisensteinCharacterization → WeightFourEisensteinRepresentation

def ScaledEisensteinShearExpansions : Prop :=
  ∃ κ : ℂ, κ ≠ 0 ∧ ∀ (M h : ℕ) [NeZero h], h ∣ M → 2 < M / h → ∃ (b : ℕ → ℤ) (r : ℕ → ZMod h → ℚ),
    (∀ τ : ℍ, HasSum (fun n : ℕ => (b n : ℂ) * Function.Periodic.qParam 1 τ ^ n)
      (κ * restrictedEisensteinSeries M τ)) ∧
    ∀ i : ℕ, i.Coprime h → ∀ τ : ℍ, HasSum (fun n : ℕ => (∑ d : ZMod h, (r n (i * d) : ℂ) *
      ZMod.stdAddChar d) * Function.Periodic.qParam h τ ^ n)
        (κ * (restrictedEisensteinSeries M ∣[(4 : ℤ)] (lowerUnipotent3 (M / h) ^ i)) τ)

def ShearEigenvalueUnitSquareConstraint : Prop :=
  ∀ (M h : ℕ) [NeZero h] (g : CuspForm (Gamma1 M) 2) (b : ℕ → ℤ) (t : ZMod h), h ∣ M → 4 < M / h →
    g ≠ 0 → (∀ n, (qExpansion 1 g).coeff n = b n) →
    (g : ℍ → ℂ) ∣[(2 : ℤ)] lowerUnipotent3 (M / h) = ZMod.stdAddChar t • (g : ℍ → ℂ) →
      ∀ u : (ZMod h)ˣ, 2 * t * ((u : ZMod h) ^ 2 - 1) = 0

def ShearEigenvalueConstraintReduction : Prop := WeightFourEisensteinRepresentation → ScaledEisensteinShearExpansions → ShearEigenvalueUnitSquareConstraint

def LevelBoundFromShearEigenvalues : Prop :=
  primeTraceReductionBounds → PrimeExclusionOfHeckeRecurrence → PrimeSquareExclusionOfNonzeroUp → ResidueClassCuspFormExistence → PrimitiveShearEigenvalueExistence → ShearEigenvalueUnitSquareConstraint →
    MinimalLevelDividesWeightedRadicalMul

def UniqueUnitShearProjection : Prop :=
  ∀ (W : WeierstrassCurve ℤ) (a : ℕ → ℤ) (M p α : ℕ) [NeZero (p ^ α)] (f : CuspForm (Gamma0 M) 2),
    W.Δ ≠ 0 → satisfiesWeierstrassRecurrence W a → IsMinimalCuspLevel a M → hasIntegralQCoefficients f a → p.Prime → 1 ≤ α →
    (p ^ α) ^ 3 ∣ M → ∃ t : (ZMod (p ^ α))ˣ, shearFourierProjection a M (p ^ α) t = f ∧
      ∀ t' : ZMod (p ^ α), t' ≠ t → shearFourierProjection a M (p ^ α) t' = 0

def UniqueShearProjectionReduction : Prop :=
  ShearSupportAndProjectionModularity → ShearProjectionHeckeRecurrence → PrimeExclusionOfHeckeRecurrence → PrimeSquareExclusionOfNonzeroUp → PrimeDividesLevelOfRecurrence → LevelDescentOfGammaZeroInvariance →
    GammaZeroShearGeneration → UniqueUnitShearProjection

def UnitSquareProjectionNonvanishing : Prop :=
  ∀ (a : ℕ → ℤ) (M h c : ℕ) [NeZero h] (f : CuspForm (Gamma0 M) 2) (L : PeriodPair) (t : ZMod h),
    1 ≤ M → h ^ 3 ∣ M → 1 ≤ c → hasIntegralQCoefficients f a → a 1 ≠ 0 → hasScaledLatticePeriods (Gamma0 M) a c L →
    shearFourierProjection a M h t = f → ∀ u : (ZMod h)ˣ, shearFourierProjection a M h ((u : ZMod h) ^ 2 * t) ≠ 0

def EichlerToProjectionNonvanishing : Prop := EichlerPeriodStatement → UnitSquareProjectionNonvanishing

def LevelBoundFromShearProjections : Prop :=
  primeTraceReductionBounds → PrimeExclusionOfHeckeRecurrence → PrimeSquareExclusionOfNonzeroUp → CompatiblePeriodPairExists → logarithmicPeriodMultiplierBound → UniqueUnitShearProjection → UnitSquareProjectionNonvanishing →
    MinimalLevelDividesWeightedRadicalMul

def ModularityToPeriodBoundsReduction : Prop :=
  CompatiblePeriodPairExists → WeierstrassLFunction → MinimalLevelOfFrickeEigenform → weightedRadicalDividesLevel → MinimalLevelDividesWeightedRadicalMul →
    RealPeriodLowerBound → RegulatorInvariantSizeLowerBound → modularDegreeUpperBound → LDerivativePeriodRegulatorBound → WeierstrassFrickeModularity →
      ModularPeriodDegreeBound ∧ LDerivativeTorsionPeriodBound

end ArithmeticResults
