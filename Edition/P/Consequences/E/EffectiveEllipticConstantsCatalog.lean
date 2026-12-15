/- Reading edition
Defines explicit computable constants and statements for canonical height lower bounds,
torsion order and count bounds, and point counts on elliptic curves, conditional on a
radical power bound hypothesis.
-/

module
public import P.Consequences.C.CanonicalHeightBoundViaShortModels
public import Mathlib.Computability.Partrec

@[expose] public section

namespace ArithmeticResults

open Real

def IntegralPointHeightBound (c : ℕ) : Prop :=
  ∀ A B x y : ℤ, 4 * A ^ 3 + 27 * B ^ 2 ≠ 0 → y ^ 2 = x ^ 3 + A * x + B →
    ∀ H : ℝ, |(A : ℝ)| ≤ H → |(B : ℝ)| ≤ H →
      Real.log (max |(x : ℝ)| 1) ≤ c * Real.log (max H 2)

def CanonicalHeightLowerBound (c : ℝ) : Prop :=
  0 < c ∧ ∀ A B : ℤ, shortDiscriminantFactor A B ≠ 0 → IsFourthSixthPrimitive A B →
    ∀ P : ShortCurvePoint A B, ¬ IsOfFinAddOrder P → c * shortCurveHeight A B ≤ canonicalHeight4 P

def TorsionCardBound (N : ℕ) : Prop :=
  ∀ A B : ℤ, shortDiscriminantFactor A B ≠ 0 → ∀ s : Finset (ShortCurvePoint A B),
    (∀ P ∈ s, IsOfFinAddOrder P) → s.card ≤ N

def HeightDifferenceBound (C₀ : ℝ) : Prop :=
  ∀ A B : ℤ, shortDiscriminantFactor A B ≠ 0 → ∀ P : ShortCurvePoint A B,
    |canonicalHeight4 P - P.naiveHeight| ≤ C₀ * shortCurveHeight A B

def GroupPointCountBound (C₀ : ℕ) : Prop :=
  ∀ A B : ℤ, shortDiscriminantFactor A B ≠ 0 → IsFourthSixthPrimitive A B →
    ∀ G : AddSubgroup (ShortCurvePoint A B), G.FG → ∀ s : Finset (ShortCurvePoint A B),
      (∀ P ∈ s, P ∈ G ∧ hasIntegralX P) → s.card ≤ C₀ ^ (1 + Module.finrank ℤ G)

def DiscriminantHeightLowerBound (c : ℝ) : Prop :=
  0 < c ∧ ∀ A B : ℤ, shortDiscriminantFactor A B ≠ 0 → IsFourthSixthPrimitive A B →
    ∀ P : ShortCurvePoint A B, ¬ IsOfFinAddOrder P →
      c * Real.log |(shortDiscriminantFactor A B : ℝ)| ≤ canonicalHeight4 P

def TorsionOrderBound (N : ℕ) : Prop :=
  ∀ A B : ℤ, shortDiscriminantFactor A B ≠ 0 → ∀ P : ShortCurvePoint A B, IsOfFinAddOrder P → addOrderOf P ≤ N

def MinimalModelHeightLowerBound (c : ℝ) : Prop :=
  0 < c ∧ ∀ W : WeierstrassCurve ℤ, W.Δ ≠ 0 → ImportedIsGloballyMinimal W →
    ∀ P : (W.baseChange ℚ).toAffine.Point, ¬ IsOfFinAddOrder P →
      c * Real.log |(W.Δ : ℝ)| ≤ canonicalHeight6 P

def duplicationConstant : ℕ := 15

def heightDiffConstant : ℕ := 8

def baseExponent2 : ℕ := 26 + 3 * duplicationConstant

def radicalScaledConstant (K : ℕ) : ℕ := 7 * K + 160

def iterationDepth : ℕ := 41 + 160 * baseExponent2

def pairCount : ℕ := 4 ^ iterationDepth * (4 ^ iterationDepth - 1) / 2

def factorialSquareSum : ℕ :=
  ∑ i ∈ Finset.range (4 ^ (iterationDepth + 1)), ((i + 1) * (58).factorial) ^ 2

def sumBound : ℕ := 2 * (4 ^ (iterationDepth + 1) - 1) * factorialSquareSum

def scaledPairBound (K : ℕ) : ℕ := 2 * pairCount * radicalScaledConstant K

def sevenNinePow (H : ℕ) : ℕ := 7 * 9 ^ H

def countingBound (K : ℕ) : ℕ :=
  (sevenNinePow (1 + heightDiffConstant * scaledPairBound K) + 1) ^ 2 * (scaledPairBound K + 1)

def heightDenominator (K : ℕ) : ℕ := max sumBound (countingBound K)

noncomputable def heightConstant (K : ℕ) : ℝ := 1 / (heightDenominator K : ℝ)

noncomputable def discHeightConstant (K : ℕ) : ℝ := heightConstant K / 6

noncomputable def minimalModelConstant (K : ℕ) : ℝ := heightConstant K / 78

def torsionDepth : ℕ := 160 * baseExponent2 + 2

def torsionScale (K : ℕ) : ℕ := 20 * 4 ^ (torsionDepth - 1) * radicalScaledConstant K

def torsionOrderConstant (K : ℕ) : ℕ :=
  max ((58).factorial * (2 * 4 ^ torsionDepth))
    (sevenNinePow (heightDiffConstant * torsionScale K))

def torsionCardConstant (K : ℕ) : ℕ :=
  2 * ((torsionOrderConstant K + 1) * (torsionOrderConstant K + 1) * (2 * 4 ^ torsionOrderConstant K)) + 1

def pointCountConstant (K c : ℕ) : ℕ :=
  max (4 * (c + heightDiffConstant) * heightDenominator K + 1) (torsionCardConstant K ^ 2)

def HeightLowerBoundStatement : Prop :=
  ∀ K : ℕ, PrimitiveRadicalPowerBound (1 / 50) K → CanonicalHeightLowerBound (heightConstant K)

def DiscHeightLowerStatement : Prop :=
  ∀ K : ℕ, PrimitiveRadicalPowerBound (1 / 50) K → DiscriminantHeightLowerBound (discHeightConstant K)

def TorsionOrderStatement : Prop :=
  ∀ K : ℕ, PrimitiveRadicalPowerBound (1 / 50) K → TorsionOrderBound (torsionOrderConstant K)

def TorsionCardStatement : Prop :=
  ∀ K : ℕ, PrimitiveRadicalPowerBound (1 / 50) K → TorsionCardBound (torsionCardConstant K)

def PointCountStatement : Prop :=
  ∀ K c : ℕ, PrimitiveRadicalPowerBound (1 / 50) K → IntegralPointHeightBound c →
    GroupPointCountBound (pointCountConstant K c)

def MinimalModelStatement : Prop :=
  ∀ K : ℕ, PrimitiveRadicalPowerBound (1 / 50) K → MinimalModelHeightLowerBound (minimalModelConstant K)

def HeightDifferenceStatement : Prop := HeightDifferenceBound heightDiffConstant

def ConstantsComputable2 : Prop :=
  Computable heightDenominator ∧ Computable torsionOrderConstant ∧ Computable torsionCardConstant ∧
    Computable₂ pointCountConstant

end ArithmeticResults
