/- Reading edition
Proves the period encoding enumeration is sound and complete for abelian varieties with
good reduction away from δ, assuming bounded coordinates, and deduces general correctness.
-/

import P.Periods.L.LocalCriteriaForPeriodEnumeration
import P.Periods.E.EncodingCertificateSoundnessVariant
import P.Periods.S.SplitPresentationCodeSizeVariant
import P.Periods.P.PeriodEnumerationCorrectnessDef

open ArithBounds.IsArithmeticSubgroup
namespace Reduction24.PeriodEncodingEnumeration

open Presentation3

theorem heightEncodings_sound_complete {n : ℕ} {K : AlgebraicIntermediateField2} [NumberField K]
    {β : Module.Basis (Fin n) ℚ K}
    {T : Fin n → Matrix (Fin n) (Fin n) ℤ} (table : ∀ i j, β i * β j = ∑ k,
      T i k j • β k) {δ : Fin n → ℚ} (δ₀ : δ ≠ 0)
    (int : IsIntegral ℤ (encodingCode β δ)) (E b : ℕ) :
    (∀ x ∈ encodingsOfHeightBound T E δ b, ∃ A : AbelianVariety5 K, HasGoodReductionAwayFrom b (encodingCode β δ) A ∧
      EncodesVariety (x.toVarietyEncoding2 β) A) ∧
      (Bounded2 (b + n) (discriminantBound3 T δ b) (heightSupportEncodingBound (b + n) (discriminantBound3 T δ b) E) →
        ∀ A : AbelianVariety5 K, HasGoodReductionAwayFrom b (encodingCode β δ) A → ∃ x ∈ encodingsOfHeightBound T E δ b,
          EncodesVariety (x.toVarietyEncoding2 β) A) := by
  unfold encodingsOfHeightBound
  generalize heightSupportEncodingBound (b + n) (discriminantBound3 T δ b) E = S
  exact (boundedEncodings_sound_complete table δ₀ int (Nat.factorial_ne_zero _) (nine_dvd_adjusted_factorial _ S)
    (inertia_fixes_above_modulus table)
    (fun p _ ι l => (norm_padic_eq_one_of_large_prime table δ₀ int p ι l).2) b (exists_presentation_at_bound table _)).imp
      (goodReduction_of_certificates int (nine_dvd_adjusted_factorial _ S)) fun q bound =>
        exists_encoding_of_goodReduction table δ₀ int bound rfl rfl q

theorem period_enumeration_correct : EncodingsSoundComplete := fun e C h _ _ _ _ _ table _ b δ₀ int =>
  (heightEncodings_sound_complete table δ₀ int _ b).imp_right fun q => q (uniform_bounds_of_weighted_tangent e C h _ _ _ le_rfl)

end Reduction24.PeriodEncodingEnumeration
