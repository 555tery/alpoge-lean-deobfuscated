/- Reading edition
Defines a denominator radical bound for j-invariants with small Galois image and an
implication combining it with subgroup, inertia, torsion, and height hypotheses.
-/

module
public import P.Consequences.T.TorsionLineStabilityAndImageThresholds
public import P.Consequences.E.ExceptionalPrimeHeightRadicalReductions

@[expose] public section

namespace ArithmeticResults

open StatementData IsDedekindDomain NumberField Real Module
open scoped MatrixGroups Classical

def DenominatorRadicalBoundOfSmallImage : Prop :=
  ∀ (F : Type) [Field F] [NumberField F] (W : WeierstrassCurve F) (p : ℕ), W.Δ ≠ 0 → p.Prime →
    hugePrimeThreshold ≤ p → 720 * finrank ℚ F < p → ¬ GaloisImageContainsSL W p →
      logDenominatorRadical (jInv2 W) ≤ 2 / (p + 1) * ht (jInv2 W) + log p ^ 2

def SmallImageHeightOrRadicalReduction : Prop :=
  GeometricTorsionProductIdentity → GLTwoSubgroupDichotomy → PrimeToPSubgroupClassification →
      TorsionLineInertiaOrderBound → InertiaActionOfDiscriminantOrder →
    NumberFieldHeights → StableLinePairHeightOrAuxiliary → PrimeBoundOfStableTorsionLines → heightOrRadicalBound →
        DenominatorRadicalBoundOfSmallImage →
      SmallJHeightOrRadicalOfSmallImage

end ArithmeticResults
