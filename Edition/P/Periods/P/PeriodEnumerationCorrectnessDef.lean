/- Reading edition
Defines correctness of a period encoding enumeration as soundness and completeness for
abelian varieties with good reduction away from δ over number fields.
-/

import P.Periods.P.PadicEmbeddingEqualityAndInertiaDetection
import P.AdditionalResults.Z.ZilberPinkMathlibWrapperPart2
import P.Periods.P.PartialPeriodSearchAndDecoding

open ArithBounds.IsArithmeticSubgroup
namespace Reduction24.PeriodEncodingEnumeration

open Presentation3

variable {n : ℕ} (T : Fin n → Matrix (Fin n) (Fin n) ℤ)

def EncodingsSoundComplete : Prop :=
  ∀ e C, HeightFunctions.EliminationBound e C → ∀ (K : AlgebraicIntermediateField2) [NumberField K] (n : ℕ)
  (β : Module.Basis (Fin n) ℚ K) (T : Fin n → Matrix (Fin n) (Fin n) ℤ), (∀ i j, β i * β j = ∑ k,
    T i k j • β k) →
    ∀ δ b, δ ≠ 0 → IsIntegral ℤ (encodingCode β δ) →
      (∀ x ∈ periodEncodings T e C δ b, ∃ A : AbelianVariety5 K, HasGoodReductionAwayFrom b (encodingCode β δ) A ∧
        EncodesVariety (x.toVarietyEncoding2 β) A) ∧
        ∀ A : AbelianVariety5 K, HasGoodReductionAwayFrom b (encodingCode β δ) A → ∃ x ∈ periodEncodings T e C δ b,
          EncodesVariety (x.toVarietyEncoding2 β) A

end Reduction24.PeriodEncodingEnumeration
