/- Reading edition
Defines propositions about valuation orders, integral Weierstrass invariants, good
reduction and j-invariant heights over number fields, plus implications assembling them
into abc-style height bounds for elliptic curves.
-/

module
public import P.Arithmetic.V.ValuationHeightAndWeightedAbcReductions

@[expose] public section

noncomputable section

namespace ArithmeticCore.ProjectiveVanishingOrders

open NumberField IsDedekindDomain Real Module StatementData Height

open scoped Classical

def orderValuationCompat : Prop :=
  ∀ (F : Type) [Field F] [NumberField F] (v : HeightOneSpectrum (𝓞 F)) (x : F), x ≠ 0 →
    (v.valuation F x ≤ 1 ↔ 0 ≤ projectiveVanishingOrder v x) ∧ (v.valuation F x = 1 ↔ projectiveVanishingOrder v x = 0) ∧
      (v.valuation F x < 1 ↔ 0 < projectiveVanishingOrder v x)

def orderMulAdditive : Prop :=
  ∀ (F : Type) [Field F] [NumberField F] (v : HeightOneSpectrum (𝓞 F)) (x y : F), x ≠ 0 → y ≠ 0 →
    projectiveVanishingOrder v (x * y) = projectiveVanishingOrder v x + projectiveVanishingOrder v y

def orderSubUltrametric : Prop :=
  ∀ (F : Type) [Field F] [NumberField F] (v : HeightOneSpectrum (𝓞 F)) (x y : F), x ≠ 0 → y ≠ 0 →
    x ≠ y → min (projectiveVanishingOrder v x) (projectiveVanishingOrder v y) ≤ projectiveVanishingOrder v (x - y) ∧
      (projectiveVanishingOrder v x ≠ projectiveVanishingOrder v y → projectiveVanishingOrder v (x - y) =
          min (projectiveVanishingOrder v x) (projectiveVanishingOrder v y))

def integralInvariantsBounded : Prop :=
  ∀ (F : Type) [Field F] [NumberField F] (v : HeightOneSpectrum (𝓞 F)) (W : WeierstrassCurve F),
    HasIntegralCoeffs2 v W → v.valuation F W.c₄ ≤ 1 ∧ v.valuation F W.c₆ ≤ 1 ∧ v.valuation F W.Δ ≤ 1

def jInvariantIdentities : Prop :=
  ∀ (F : Type) [Field F] [NumberField F] (W : WeierstrassCurve F) [W.IsElliptic],
    W.j / 1728 = W.c₄ ^ 3 / (1728 * W.Δ) ∧ W.j / 1728 - 1 = W.c₆ ^ 2 / (1728 * W.Δ)

def goodReductionLocalTermZero : Prop :=
  ∀ (F : Type) [Field F] [NumberField F] (v : HeightOneSpectrum (𝓞 F)) (W : WeierstrassCurve F)
    [W.IsElliptic], GoodReduction3 v W → v.valuation F (6 : F) = 1 → W.j ≠ 0 → W.j ≠ 1728 →
      localWeightedRadical (1 / 3) (1 / 2) 0 v (W.j / 1728) = 0

def primesAboveSixNormBound : Prop :=
  ∀ (F : Type) [Field F] [NumberField F],
    (∑ᶠ v : HeightOneSpectrum (𝓞 F), (if v.valuation F (6 : F) < 1 then 1 else 0) * logNorm2 v) ≤
      finrank ℚ F * log 6

def badReductionFinite : Prop :=
  ∀ (F : Type) [Field F] [NumberField F] (W : WeierstrassCurve F) [W.IsElliptic],
    {v : HeightOneSpectrum (𝓞 F) | ¬ GoodReduction3 v W}.Finite

def jInvariantLocalSumBound : Prop :=
  ∀ (F : Type) [Field F] [NumberField F] (W : WeierstrassCurve F) [W.IsElliptic],
    W.j ≠ 0 → W.j ≠ 1728 → weightedLogRadical (1 / 3) (1 / 2) 0 (W.j / 1728) ≤ conductorHeight2 W + log 6

def heightScaleBy1728Bound : Prop :=
  ∀ (F : Type) [Field F] [NumberField F] (y : F), ht y ≤ ht (y / 1728) + log 1728

def localTermZeroReduction : Prop :=
  orderValuationCompat → orderMulAdditive → integralInvariantsBounded → jInvariantIdentities → goodReductionLocalTermZero

def primesAboveSixReduction : Prop := orderValuationCompat → ZeroSumHeightBound → NatCastLogHeightFormula → primesAboveSixNormBound

def badReductionFiniteReduction : Prop :=
  orderValuationCompat → FiniteVanishingOrderSupport → badReductionFinite

def jLocalSumReduction : Prop :=
  orderValuationCompat → FiniteVanishingOrderSupport → goodReductionLocalTermZero → primesAboveSixNormBound →
      badReductionFinite → jInvariantLocalSumBound

def heightScaleReduction : Prop := NatCastLogHeightFormula → heightScaleBy1728Bound

def jHeightFromAbcReduction : Prop :=
  jInvariantLocalSumBound → heightScaleBy1728Bound → NatCastLogHeightFormula → UniformWeightedAbc → UniformJHeightBound

def jHeightAltReduction : Prop :=
  jInvariantLocalSumBound → heightScaleBy1728Bound → NatCastLogHeightFormula → WeightedAbcWithDiscriminantError →
      JHeightBoundWithDiscriminantError

end ArithmeticCore.ProjectiveVanishingOrders
