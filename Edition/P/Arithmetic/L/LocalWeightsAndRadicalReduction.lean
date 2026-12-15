/- Reading edition
Defines local weights from the orders of j and j − 1728 and formulates height and
ramification estimates sufficient for a logarithmic radical bound.
-/

module
public import P.Consequences.T.ThetaSeriesAndCyclotomicHeightEstimates

@[expose] public section

namespace ArithmeticCore.ExtendedVars.RationalPlaces

open StatementData ArithmeticResults IsDedekindDomain NumberField Real Module
open scoped Classical

def orderWeight (k : ℕ) (a b : ℤ) : ℕ :=
  if b = 1 then 12 else if k = 2 ∧ a = 1 then 16 else if k = 2 ∧ a = 2 then 8 else 0

noncomputable def localOrderWeight {F : Type} [Field F] [NumberField F] (m k : ℕ) (x : F)
    (v : HeightOneSpectrum (𝓞 F)) : ℕ :=
  if v.valuation F (m : F) = 1 ∧ 0 ≤ projectiveVanishingOrder v x then orderWeight k (projectiveVanishingOrder v x)
      (projectiveVanishingOrder v (x - 1728)) else 0

def WeightedOrderHeightBound : Prop :=
  ∀ (L : Type) [Field L] [NumberField L] (φ j : L) (p : ℕ) (g : HeightOneSpectrum (𝓞 L) → ℕ),
    φ ≠ 0 → 1 ≤ p → (∀ w, 3 * min 0 (projectiveVanishingOrder w j) - 144 * projectiveVanishingOrder w (p :
        L) + g w ≤ projectiveVanishingOrder w φ) →
    (∀ σ : L →+* ℂ, ‖σ φ‖ ≤ (p : ℝ) ^ 300 * max 1 ‖σ j‖ ^ 3) →
      (∑ᶠ w, (g w : ℝ) * log (Ideal.absNorm w.asIdeal)) / finrank ℚ L ≤ 3 * ht j + 444 * log p

def OrderWeightBoundAwayFromSix : Prop :=
  ∀ (L : Type) [Field L] [NumberField L] (w : HeightOneSpectrum (𝓞 L)) (c₄ c₆ Δ y : L) (k : ℕ),
    1728 * Δ = c₄ ^ 3 - c₆ ^ 2 → Δ ≠ 0 → y ≠ 0 → w.valuation L 6 = 1 → 0 ≤ projectiveVanishingOrder w (c₄ ^ 3 / Δ) →
    (k = 2 ∨ k = 10 ∧ (3 : ℤ) ∣ projectiveVanishingOrder w Δ) → 0 ≤ projectiveVanishingOrder w (y ^ 24 / Δ ^ (2 * k)) →
      (orderWeight k (projectiveVanishingOrder w (c₄ ^ 3 / Δ)) (projectiveVanishingOrder w (c₄ ^ 3 / Δ - 1728)) :
          ℤ) ≤ projectiveVanishingOrder w (y ^ 24 / Δ ^ (2 * k))

def CyclotomicUnramifiedAwayFromPrime : Prop :=
  ∀ (F L : Type) [Field F] [NumberField F] [Field L] [NumberField L] [Algebra F L] (p : ℕ) [Fact p.Prime],
    IsCyclotomicExtension {p} F L → ∀ (v : HeightOneSpectrum (𝓞 F)) (w : HeightOneSpectrum (𝓞 L)),
      w.asIdeal.under (𝓞 F) = v.asIdeal → v.valuation F (p : F) = 1 → w.asIdeal.ramificationIdx (𝓞 F) = 1

def OrderRamificationCompatibility : Prop :=
  ∀ (F L : Type) [Field F] [NumberField F] [Field L] [NumberField L] [Algebra F L],
    (∀ w : HeightOneSpectrum (𝓞 L), ∃ v : HeightOneSpectrum (𝓞 F), w.asIdeal.under (𝓞 F) = v.asIdeal) ∧
    ∀ (v : HeightOneSpectrum (𝓞 F)) (w : HeightOneSpectrum (𝓞 L)) (x : F), w.asIdeal.under (𝓞 F) = v.asIdeal →
      projectiveVanishingOrder w (algebraMap F L x) = w.asIdeal.ramificationIdx (𝓞 F) * projectiveVanishingOrder v x

def WeightedSumBaseChangeBound : Prop :=
  ∀ (F L : Type) [Field F] [NumberField F] [Field L] [NumberField L] [Algebra F L] (x : F) (m k : ℕ),
    (∀ (v : HeightOneSpectrum (𝓞 F)) (w : HeightOneSpectrum (𝓞 L)), w.asIdeal.under (𝓞 F) = v.asIdeal →
      v.valuation F (m : F) = 1 → w.asIdeal.ramificationIdx (𝓞 F) = 1) →
    (∑ᶠ v, (localOrderWeight m k x v : ℝ) * log (Ideal.absNorm v.asIdeal)) / finrank ℚ F ≤
      (∑ᶠ w, (localOrderWeight m k (algebraMap F L x) w : ℝ) * log (Ideal.absNorm w.asIdeal)) / finrank ℚ L

def ElementaryHeightAndPrimeBounds : Prop :=
  ∀ (F : Type) [Field F] [NumberField F] (x : F) (m : ℕ), 1 ≤ m →
    (∑ᶠ v : HeightOneSpectrum (𝓞 F), ((max 0 (projectiveVanishingOrder v x) : ℤ) : ℝ) * log (Ideal.absNorm v.asIdeal)) /
        finrank ℚ F ≤ ht x ∧
      ht (x - 1728) ≤ ht x + log 3456 ∧
      (∑ᶠ (v : HeightOneSpectrum (𝓞 F)) (_ : v.valuation F (m : F) ≠ 1), log (Ideal.absNorm v.asIdeal)) /
        finrank ℚ F ≤ log m

def RadicalBoundFromWeightedSum : Prop :=
  ∀ (F : Type) [Field F] [NumberField F] (W : WeierstrassCurve F) (p k : ℕ), W.Δ ≠ 0 → 3 ≤ p →
    (k = 2 ∨ k = 10 ∧ ∀ v : HeightOneSpectrum (𝓞 F), v.valuation F ((6 * p : ℕ) : F) = 1 →
      0 ≤ projectiveVanishingOrder v (jInv2 W) → (3 : ℤ) ∣ projectiveVanishingOrder v W.Δ) →
    logDenominatorRadical (jInv2 W) ≤ 1 / p * ht (jInv2 W) + log p →
    (∑ᶠ v, (localOrderWeight (6 * p) k (jInv2 W) v : ℝ) * log (Ideal.absNorm v.asIdeal)) / finrank ℚ F ≤
      3 * ht (jInv2 W) + 444 * log p →
      logarithmicRadical2 (jInv2 W / 1728) ≤ (23 / 24 + 1 / p) * ht (jInv2 W) + 50 * log p

def ScaledJRadicalBound : Prop := ElementaryHeightAndPrimeBounds → RadicalBoundFromWeightedSum

def LargePrimeLocalBound : Prop :=
  WeightedOrderHeightBound → OrderWeightBoundAwayFromSix → CyclotomicUnramifiedAwayFromPrime →
      OrderRamificationCompatibility → WeightedSumBaseChangeBound → RadicalBoundFromWeightedSum →
    RadicalAlternativeOfLocalBounds

end ArithmeticCore.ExtendedVars.RationalPlaces
