/- Reading edition
Defines bounds on inertia-weighted orders of j(j − 1728) and the denominator radical of j,
then states how these and other hypotheses imply an exceptional-prime alternative.
-/

module
public import P.Consequences.E.ExceptionalPrimesAndSpecialJEstimates

@[expose] public section

namespace ArithmeticResults

open StatementData IsDedekindDomain NumberField Real Module UpperHalfPlane Matrix PowerSeries WeierstrassCurve
open scoped MatrixGroups ModularForm Classical

def TorsionLineInertiaOrderBound : Prop :=
  ∀ (F L : Type) [Field F] [NumberField F] [Field L] [NumberField L] [Algebra F L]
    (W : WeierstrassCurve F) (p : ℕ) (T : (W.baseChange L).toAffine.Point)
    (S : Finset (HeightOneSpectrum (𝓞 L))) (ξ : L), W.Δ ≠ 0 → p.Prime → hugePrimeThreshold ≤ p →
    IsPrimitiveRoot ξ 12 → addOrderOf T = p → (∀ w ∈ S, hasTorsionLineInertia W p T w) →
      ht (jInv2 W) ≤ log p ^ 3 ∨
        (∑ w ∈ S, (projectiveVanishingOrder w (algebraMap F L (jInv2 W * (jInv2 W - 1728))) : ℝ) *
          log (Ideal.absNorm w.asIdeal)) / finrank ℚ L ≤ ht (jInv2 W) / 5000 + log p ^ 3

def ExceptionalPrimeDenominatorRadical : Prop :=
  ∀ (F : Type) [Field F] [NumberField F] (W : WeierstrassCurve F) (p : ℕ), W.Δ ≠ 0 → p.Prime →
    exceptionalPrimeThreshold ≤ p → 120 * finrank ℚ F + 1 < p → ¬ GaloisImageContainsSL W p →
      logDenominatorRadical (jInv2 W) ≤ 2 / (p + 1) * ht (jInv2 W) + log p ^ 2

def ExceptionalPrimeHeightRadicalReduction : Prop :=
  GeometricTorsionProductIdentity → GLTwoSubgroupDichotomy → PrimeToPSubgroupClassification →
      TorsionLineInertiaOrderBound → InertiaActionOfDiscriminantOrder →
    NumberFieldHeights → StableLinePairHeightOrAuxiliary → ExceptionalGroupHeightOrAuxiliary → heightOrRadicalBound →
        ExceptionalPrimeDenominatorRadical →
      ExceptionalPrimeHeightOrRadical

end ArithmeticResults
