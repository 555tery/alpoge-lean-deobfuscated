/- Reading edition
Defines the property that enumerated period encodings are sound, complete, and identify
isomorphic abelian varieties with good reduction with a single listed encoding.
-/

import P.Periods.P.PadicEmbeddingEqualityAndInertiaDetection
import P.AdditionalResults.Z.ZilberPinkMathlibWrapperPart2
import P.Periods.P.PartialPeriodSearchAndDecoding
import P.Periods.B.BoundedPeriodEncodingEnumeration

open ArithBounds.IsArithmeticSubgroup ArithBounds.EffectiveBounds ArithBounds.CoordinateBoundParameters
namespace Reduction24.PeriodEncodingEnumeration

open Finset Presentation3

variable {n : ℕ} (T : Fin n → Matrix (Fin n) (Fin n) ℤ) (δ : Fin n → ℚ)

def EncodingsCompleteUnique : Prop :=
  ∀ e C, HeightFunctions.EliminationBound e C → ∀ (K : AlgebraicIntermediateField2) [NumberField K] (n : ℕ)
  (β : Module.Basis (Fin n) ℚ K) (T : Fin n → Matrix (Fin n) (Fin n) ℤ), (∀ i j, β i * β j = ∑ k,
    T i k j • β k) →
    ∀ δ b, δ ≠ 0 → IsIntegral ℤ (encodingCode β δ) →
      (∀ x ∈ enumeratePeriodEncodings T δ e C b, ∃ A : AbelianVariety5 K, HasGoodReductionAwayFrom b (encodingCode β δ) A ∧
        EncodesVariety (x.toVarietyEncoding2 β) A) ∧
        (∀ A : AbelianVariety5 K, HasGoodReductionAwayFrom b (encodingCode β δ) A → ∃ x ∈ enumeratePeriodEncodings T δ e C b,
          EncodesVariety (x.toVarietyEncoding2 β) A) ∧
          ∀ x ∈ enumeratePeriodEncodings T δ e C b, ∀ y ∈ enumeratePeriodEncodings T δ e C b, ∀ A B : AbelianVariety5 K,
            EncodesVariety (x.toVarietyEncoding2 β) A → EncodesVariety (y.toVarietyEncoding2 β) B → AreIsomorphic A B → x = y

end Reduction24.PeriodEncodingEnumeration
