/- Reading edition
Declares the intermediate propositions of a canonical height lower bound argument, such as
duplication bounds, bad prime sums, torsion order bounds and model transfers, with the
implications chaining them.
-/

module
public import P.Consequences.E.EffectiveEllipticConstantsCatalog
public import P.Consequences.D.DuplicationDeterminantHeightReduction

@[expose] public section

namespace ArithmeticResults

open Real

def DuplicationMapLogBound (C : ℝ) : Prop :=
  ∀ A B : ℤ, shortDiscriminantFactor A B ≠ 0 → ∀ v : Fin 2 → ℝ, v ≠ 0 →
    |Real.log ‖duplicationForms A B v‖ - 4 * Real.log ‖v‖| ≤ C * shortCurveHeight A B

def IteratedDeterminantBound (C : ℝ) : Prop :=
  ∀ A B : ℤ, shortDiscriminantFactor A B ≠ 0 → ∀ (j m : ℕ) (v : (Fin j → Fin 4) → Fin 2 → ℤ),
    j ≤ m → (∀ b, v b ≠ 0) →
      Real.log |((duplicationEvaluationMatrix A B j v).det : ℝ)| ≤ Real.log ((4 ^ j).factorial : ℝ) +
        ∑ b, (((4 : ℝ) ^ j - 1) / 4 ^ m * Real.log ‖(duplicationForms A B)^[m] (v b)‖ +
          3 * j * C * shortCurveHeight A B)

def BadPrimeSumBound (C : ℝ) : Prop :=
  ∀ A B : ℤ, shortDiscriminantFactor A B ≠ 0 → ∀ j : ℕ, 1 ≤ j →
    ∀ P : (Fin j → Fin 4) → ShortCurvePoint A B, (∀ b, P b ≠ 0) →
      Function.Injective (fun b ↦ (P b).xRep) →
      ∀ T : Finset ℕ, (∀ p ∈ T, p.Prime ∧ 5 ≤ p ∧ (p : ℤ) ∣ shortDiscriminantFactor A B ∧
          ∀ b (i : ℕ), ¬ hasSingularReduction p ((2 ^ i) • P b)) →
        ((4 ^ (j - 1) : ℝ) * (4 ^ (j - 1) - 1) / 2) * ∑ p ∈ T, Real.log p ≤
          ((4 ^ j : ℝ) - 1) * ∑ b, canonicalHeight4 (P b) + C * 4 ^ j * j * shortCurveHeight A B

def BadPrimeLogLowerBound (C : ℝ) : Prop :=
  ∀ A B : ℤ, shortDiscriminantFactor A B ≠ 0 → IsFourthSixthPrimitive A B →
    shortCurveHeight A B / 20 - C ≤ ∑ p ∈ boundedValuationBadPrimes A B, Real.log p

def LargeHeightLowerBound (c J₀ : ℝ) : Prop :=
  0 < c ∧ ∀ A B : ℤ, shortDiscriminantFactor A B ≠ 0 → IsFourthSixthPrimitive A B → J₀ ≤ shortCurveHeight A B →
    ∀ P : ShortCurvePoint A B, ¬ IsOfFinAddOrder P → c * shortCurveHeight A B ≤ canonicalHeight4 P

def heightReciprocalConst (H : ℕ) : ℕ := (sevenNinePow (1 + heightDiffConstant * H) + 1) ^ 2

def UniformHeightLowerBound (g : ℕ → ℕ) : Prop :=
  ∀ A B : ℤ, shortDiscriminantFactor A B ≠ 0 → ∀ H : ℕ, shortCurveHeight A B ≤ H →
    ∀ P : ShortCurvePoint A B, ¬ IsOfFinAddOrder P → 1 / (g H : ℝ) ≤ canonicalHeight4 P

def TorsionOrderBound2 (N : ℕ) : Prop :=
  ∀ A B : ℤ, shortDiscriminantFactor A B ≠ 0 → IsFourthSixthPrimitive A B →
    ∀ P : ShortCurvePoint A B, IsOfFinAddOrder P → addOrderOf P ≤ N

def MinimalModelShortFormTransfer (C : ℝ) : Prop :=
  ∀ W : WeierstrassCurve ℤ, W.Δ ≠ 0 → ImportedIsGloballyMinimal W →
    ∃ A B : ℤ, shortDiscriminantFactor A B ≠ 0 ∧ IsFourthSixthPrimitive A B ∧
      Real.log |(W.Δ : ℝ)| ≤ Real.log |(shortDiscriminantFactor A B : ℝ)| + C ∧
      ∃ e : (W.baseChange ℚ).toAffine.Point ≃+ ShortCurvePoint A B, ∃ a b : ℚ, a ≠ 0 ∧
        ∀ (x y : ℚ) (h : (W.baseChange ℚ).toAffine.Nonsingular x y), ∃ (y' : ℚ)
          (h' : (shortWeierstrassCurve A B).toAffine.Nonsingular (a * x + b) y'),
          e (.some x y h) = .some (a * x + b) y' h'

def DuplicationBoundHolds : Prop := DuplicationMapLogBound duplicationConstant

def CanonicalNaiveComparisonStep : Prop :=
  CanonicalHeightConvergence → DuplicationXRepFormula → DuplicationGcdDivisibility → DuplicationMapLogBound duplicationConstant →
    HeightDifferenceBound heightDiffConstant

def DeterminantBoundStep : Prop :=
  DuplicationMapLogBound duplicationConstant → DuplicationGcdDivisibility → IteratedDeterminantBound duplicationConstant

def BadPrimeSumStep : Prop :=
  CanonicalHeightConvergence → DuplicationXRepFormula → DuplicationGcdDivisibility → IteratedDeterminantBound duplicationConstant →
    DuplicationDetValuationLowerBound → DuplicationDeterminantNonzero → BadPrimeDeterminantDivisibility → NonsingularDuplicationGcdUnit →
      BadPrimeSumBound baseExponent2

def BadPrimeLogStep : Prop :=
  ∀ K : ℕ, PrimitiveRadicalPowerBound (1 / 50) K → BadPrimeLogLowerBound (radicalScaledConstant K)

def LargeHeightStep : Prop :=
  ∀ K : ℕ, CanonicalHeightQuadraticity → BadPrimeSumBound baseExponent2 → FactorialMultipleNonsingular → TwelveMultipleNonsingular →
    BadPrimeLogLowerBound (radicalScaledConstant K) →
      LargeHeightLowerBound (1 / (sumBound : ℝ)) (scaledPairBound K)

def BoundedHeightPointCount : Prop :=
  ∀ A B : ℤ, shortDiscriminantFactor A B ≠ 0 → ∀ H : ℕ, ∀ s : Finset (ShortCurvePoint A B),
    (∀ P ∈ s, P.naiveHeight ≤ H) → s.card ≤ sevenNinePow H

def UniformLowerBoundStep : Prop :=
  HeightDifferenceBound heightDiffConstant → CanonicalHeightQuadraticity → BoundedHeightPointCount →
    UniformHeightLowerBound heightReciprocalConst

def CombinedLowerBoundStep : Prop :=
  ∀ K : ℕ, LargeHeightLowerBound (1 / (sumBound : ℝ)) (scaledPairBound K) →
    UniformHeightLowerBound heightReciprocalConst → CanonicalHeightLowerBound (heightConstant K)

def TorsionOrderStep : Prop :=
  ∀ K : ℕ, CanonicalHeightZeroIffTorsion → HeightDifferenceBound heightDiffConstant → BadPrimeSumBound baseExponent2 →
    NonsingularReductionClosedUnderSub → FactorialMultipleNonsingular → TwelveMultipleNonsingular →
      BadPrimeLogLowerBound (radicalScaledConstant K) → BoundedHeightPointCount →
        TorsionOrderBound2 (torsionOrderConstant K)

def TorsionCountStep : Prop :=
  ∀ N : ℕ, ScalingPointEquivalence → PrimitiveScalingDecomposition2 → TorsionOrderBound2 N →
    TorsionOrderBound N

def TorsionCardStep : Prop :=
  ∀ N : ℕ, DuplicationXRepFormula → TorsionOrderBound N →
    TorsionCardBound (2 * ((N + 1) * (N + 1) * (2 * 4 ^ N)) + 1)

def PointCountStep : Prop :=
  ∀ c D τ : ℕ, IntegralPointHeightBound c → CanonicalHeightLowerBound (1 / (D : ℝ)) →
    HeightDifferenceBound heightDiffConstant → CanonicalHeightParallelogram → CanonicalHeightQuadraticity →
      TorsionCardBound τ →
        GroupPointCountBound (max (4 * (c + heightDiffConstant) * D + 1) (τ ^ 2))

def ScaledLowerBoundStep : Prop :=
  ∀ c : ℝ, CanonicalHeightLowerBound c → DiscriminantHeightLowerBound (c / 6)

def ShortFormTransferStep : Prop :=
  MinimalModelCommonScaleBound → VariableChangeAffinePointEquivalence → MinimalModelShortFormTransfer (12 * Real.log 36)

def MinimalModelLowerBoundStep : Prop :=
  ∀ c : ℝ, CanonicalHeightLowerBound c → MinimalModelShortFormTransfer (12 * Real.log 36) → CanonicalHeightProperties3 →
    AffineLogHeightDifferenceBound → MinimalModelHeightLowerBound (c / 78)

end ArithmeticResults
