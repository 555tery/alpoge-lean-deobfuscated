/- Reading edition
Shows derivations kill the constants two and three, and differentiates the curve relation
for the shifted abscissa to derive second order and parameter variation identities.
-/

import Mathlib

set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace CyclicIsogenyBounds.V.RatFuncDerivations

variable {SampleDomain : Type} [Field SampleDomain] (d e : Derivation ℤ (RatFunc SampleDomain) (RatFunc SampleDomain))

theorem derivation_two_eq_zero (D : Derivation ℤ (RatFunc SampleDomain) (RatFunc SampleDomain)) : D (2 : RatFunc SampleDomain) = 0 := by
  have h := D.map_natCast 2
  rwa [Nat.cast_ofNat] at h

theorem derivation_three_eq_zero (D : Derivation ℤ (RatFunc SampleDomain) (RatFunc SampleDomain)) : D (3 : RatFunc SampleDomain) = 0 := by
  have h := D.map_natCast 3
  rwa [Nat.cast_ofNat] at h

theorem derivative_cubic_identity (paired_bounds_of_height_and_growth formLeft beta2 X F pairedRowProduct : RatFunc SampleDomain) (hdF : d F = pairedRowProduct) (hDerivDom : d paired_bounds_of_height_and_growth = 0) (hdr : d formLeft = 0)
    (hdn : d beta2 = 0) (hV2 : F * d X ^ 2 = beta2 * (X ^ 3 - 3 * paired_bounds_of_height_and_growth * X + 2 * formLeft)) (hX1 : d X ≠ 0) :
    pairedRowProduct * d X + 2 * F * d (d X) = 3 * beta2 * (X ^ 2 - paired_bounds_of_height_and_growth) := by
  have h := congrArg d hV2
  simp only [Derivation.leibniz, Derivation.leibniz_pow, map_add, map_sub, derivation_two_eq_zero, derivation_three_eq_zero, smul_eq_mul,
    nsmul_eq_mul, hdF, hDerivDom, hdr, hdn] at h
  apply mul_left_cancel₀ hX1
  linear_combination h

theorem exists_bounded_family2 (x ad_intertwine twistedBlock paired_bounds_of_height_and_growth formLeft beta2 boundedNormalizedHeight k1_2 k2 logBalancedWordCount X F pairedRowProduct : RatFunc SampleDomain)
    (hdx : d x = 1) (hex : e x = 0) (hdl : d ad_intertwine = 0) (heLog : e ad_intertwine = 1)
    (hDerivDom : d paired_bounds_of_height_and_growth = 0) (heq : e paired_bounds_of_height_and_growth = 2 * paired_bounds_of_height_and_growth * k1_2 - 2 * formLeft * k2)
    (hdr : d formLeft = 0) (preliminary_input_proof : e formLeft = 3 * formLeft * k1_2 - 3 * paired_bounds_of_height_and_growth ^ 2 * k2)
    (hdn : d beta2 = 0) (hElim2 : e beta2 = 0) (hda : d boundedNormalizedHeight = 0) (hdExponentZero : d k1_2 = 0) (hdShiftZero : d k2 = 0)
    (hcomm : ∀ z, d (e z) = e (d z))
    (hF : F = x * (x - 1) * (x - ad_intertwine)) (hInput28 : pairedRowProduct = 3 * x ^ 2 - 2 * (1 + ad_intertwine) * x + ad_intertwine)
    (hV1 : X = x + twistedBlock - (pairedRowProduct * logBalancedWordCount + 2 * F * d logBalancedWordCount))
    (hV2 : F * d X ^ 2 = beta2 * (X ^ 3 - 3 * paired_bounds_of_height_and_growth * X + 2 * formLeft))
    (hX1 : d X ≠ 0) (hF0 : F ≠ 0) (ha : 2 * boundedNormalizedHeight * ad_intertwine * (ad_intertwine - 1) = 1) :
    pairedRowProduct * ((e X - (k2 * X ^ 2 + k1_2 * X - 2 * paired_bounds_of_height_and_growth * k2) + 2 * boundedNormalizedHeight * x * (x - 1) * d X -
               k2 * F * logBalancedWordCount * d X) / (d X * F)) +
      2 * F * d ((e X - (k2 * X ^ 2 + k1_2 * X - 2 * paired_bounds_of_height_and_growth * k2) + 2 * boundedNormalizedHeight * x * (x - 1) * d X -
          k2 * F * logBalancedWordCount * d X) / (d X * F)) =
      (k1_2 - k2 * twistedBlock - 2 * boundedNormalizedHeight * ad_intertwine) + (2 * boundedNormalizedHeight - k2) * x := by
  have hdF : d F = pairedRowProduct := by
    rw [hF, hInput28]
    simp only [Derivation.leibniz, map_sub, Derivation.map_one_eq_zero, smul_eq_mul, hdx, hdl]
    ring
  have heF : e F = -(x * (x - 1)) := by
    rw [hF]
    simp only [Derivation.leibniz, map_sub, Derivation.map_one_eq_zero, smul_eq_mul, hex, heLog]
    ring
  have hDerivRel := derivative_cubic_identity d paired_bounds_of_height_and_growth formLeft beta2 X F pairedRowProduct hdF hDerivDom hdr hdn hV2 hX1
  have hApplyE := congrArg e hV2
  simp only [Derivation.leibniz, Derivation.leibniz_pow, map_add, map_sub, derivation_two_eq_zero, derivation_three_eq_zero, smul_eq_mul,
    nsmul_eq_mul, heF, heq, preliminary_input_proof, hElim2, ← hcomm X] at hApplyE
  obtain ⟨z, hZDef⟩ : ∃ z, z = (e X - (k2 * X ^ 2 + k1_2 * X - 2 * paired_bounds_of_height_and_growth * k2) + 2 * boundedNormalizedHeight * x * (x - 1) * d X -
      k2 * F * logBalancedWordCount * d X) / (d X * F) := ⟨_, rfl⟩
  rw [← hZDef]
  have hz : z * (d X * F) = e X - (k2 * X ^ 2 + k1_2 * X - 2 * paired_bounds_of_height_and_growth * k2) + 2 * boundedNormalizedHeight * x * (x - 1) * d X -
      k2 * F * logBalancedWordCount * d X := by
    rw [hZDef]; exact div_mul_cancel₀ _ (mul_ne_zero hX1 hF0)
  have hApplyD := congrArg d hz
  simp only [Derivation.leibniz, Derivation.leibniz_pow, map_add, map_sub, derivation_two_eq_zero, derivation_three_eq_zero, smul_eq_mul,
    nsmul_eq_mul, Derivation.map_one_eq_zero, hdF, hdx, hDerivDom, hda, hdExponentZero, hdShiftZero] at hApplyD
  apply mul_right_cancel₀ (mul_ne_zero (pow_ne_zero 2 hX1) hF0)
  linear_combination (norm := skip) (2 * F * d X) * hApplyD +
    (-z * F * d X + 2 * boundedNormalizedHeight * x * (x - 1) * d X - k2 * F * logBalancedWordCount * d X) * hDerivRel -
    3 * beta2 * (X ^ 2 - paired_bounds_of_height_and_growth) * hz + hApplyE - (3 * k2 * X + 3 * k1_2) * hV2 - k2 * F * d X ^ 2 * hV1 -
    x * (x - 1) * d X ^ 2 * ha
  subst hF hInput28
  ring1

theorem extend_bounded_family (x ad_intertwine twistedBlock paired_bounds_of_height_and_growth beta2 boundedNormalizedHeight logBalancedWordCount X F pairedRowProduct : RatFunc SampleDomain)
    (hdx : d x = 1) (hex : e x = 0) (hdl : d ad_intertwine = 0) (heLog : e ad_intertwine = 1)
    (hdn : d beta2 = 0) (hdTwisted : d twistedBlock = 0) (hda : d boundedNormalizedHeight = 0)
    (hcomm : ∀ z, d (e z) = e (d z))
    (hF : F = x * (x - 1) * (x - ad_intertwine)) (hInput28 : pairedRowProduct = 3 * x ^ 2 - 2 * (1 + ad_intertwine) * x + ad_intertwine)
    (hV1 : X = x + twistedBlock - (pairedRowProduct * logBalancedWordCount + 2 * F * d logBalancedWordCount))
    (hDerivRel : pairedRowProduct * d X + 2 * F * d (d X) = 3 * beta2 * (X ^ 2 - paired_bounds_of_height_and_growth))
    (hη : e X = (2 * boundedNormalizedHeight * X ^ 2 + 2 * boundedNormalizedHeight * (twistedBlock + ad_intertwine) * X - 2 * paired_bounds_of_height_and_growth * (2 * boundedNormalizedHeight)) -
      2 * boundedNormalizedHeight * x * (x - 1) * d X + 2 * boundedNormalizedHeight * F * logBalancedWordCount * d X)
    (hn : beta2 ≠ 0) (ha : 2 * boundedNormalizedHeight * ad_intertwine * (ad_intertwine - 1) = 1) :
    pairedRowProduct * (e logBalancedWordCount + boundedNormalizedHeight * (d X / beta2 + (X + 3 * x - 2 - twistedBlock) * logBalancedWordCount + 2 * x * (x - 1) * d logBalancedWordCount - 1)) +
      2 * F * d (e logBalancedWordCount + boundedNormalizedHeight * (d X / beta2 + (X + 3 * x - 2 - twistedBlock) * logBalancedWordCount + 2 * x * (x - 1) * d logBalancedWordCount - 1)) =
      (e twistedBlock - boundedNormalizedHeight * (twistedBlock ^ 2 + 2 * ad_intertwine * twistedBlock + ad_intertwine - paired_bounds_of_height_and_growth)) + 0 * x := by
  have hdF : d F = pairedRowProduct := by
    rw [hF, hInput28]
    simp only [Derivation.leibniz, map_sub, Derivation.map_one_eq_zero, smul_eq_mul, hdx, hdl]
    ring
  have heF : e F = -(x * (x - 1)) := by
    rw [hF]
    simp only [Derivation.leibniz, map_sub, Derivation.map_one_eq_zero, smul_eq_mul, hex, heLog]
    ring
  have hdProduct : d pairedRowProduct = 6 * x - 2 * (1 + ad_intertwine) := by
    rw [hInput28]
    simp only [Derivation.leibniz, Derivation.leibniz_pow, map_add, map_sub, derivation_two_eq_zero, derivation_three_eq_zero,
      Derivation.map_one_eq_zero, smul_eq_mul, nsmul_eq_mul, hdx, hdl]
    ring
  have heProduct : e pairedRowProduct = -(2 * x - 1) := by
    rw [hInput28]
    simp only [Derivation.leibniz, Derivation.leibniz_pow, map_add, map_sub, derivation_two_eq_zero, derivation_three_eq_zero,
      Derivation.map_one_eq_zero, smul_eq_mul, nsmul_eq_mul, hex, heLog]
    ring
  have heRelation := congrArg e hV1
  simp only [Derivation.leibniz, map_add, map_sub, derivation_two_eq_zero, smul_eq_mul, hex, heF, heProduct,
    ← hcomm logBalancedWordCount] at heRelation
  have hdRelation := congrArg d hV1
  simp only [Derivation.leibniz, map_add, map_sub, derivation_two_eq_zero, smul_eq_mul, hdx, hdTwisted, hdF, hdProduct] at hdRelation
  have hinv : beta2 * beta2⁻¹ = 1 := mul_inv_cancel₀ hn
  have hSecondDerivEq : pairedRowProduct * (d X * beta2⁻¹) + 2 * F * (d (d X) * beta2⁻¹) = 3 * (X ^ 2 - paired_bounds_of_height_and_growth) := by
    linear_combination beta2⁻¹ * hDerivRel + 3 * (X ^ 2 - paired_bounds_of_height_and_growth) * hinv
  simp only [div_eq_mul_inv, Derivation.leibniz, Derivation.leibniz_inv, map_add, map_sub, derivation_two_eq_zero,
    derivation_three_eq_zero, Derivation.map_one_eq_zero, smul_eq_mul, hdx, hda, hdTwisted, hdn, mul_zero,
    zero_mul, add_zero]
  generalize hY : d X = Y at hdRelation hSecondDerivEq hη ⊢
  subst hdRelation
  subst hV1
  subst hF hInput28
  linear_combination heRelation - hη + boundedNormalizedHeight * hSecondDerivEq - ((2 * x - 1) * logBalancedWordCount + 2 * x * (x - 1) * d logBalancedWordCount) * ha

end CyclicIsogenyBounds.V.RatFuncDerivations
