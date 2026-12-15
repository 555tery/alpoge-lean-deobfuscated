/- Reading edition
Proves that relevant coordinate values are quotients of integer polynomials of bounded
degree in the given weights, under the stated regularity hypotheses.
-/

import P.Arithmetic.S.ScaledLevelEstimateComponents
import P.Arithmetic.L.LogDerivativeQuotientSizeBounds

noncomputable section
namespace ArithmeticCore.ExtendedVars.PointBounds2.ScaledPointBound
open MvPolynomial ArithmeticCore.V.Vojta ArithmeticCore.V.FourPointHypotheses ArithmeticCore.ExtendedVars.PrimeDefects.MatchedGenerated.AuxiliaryOrTangentAlternative.QuotientSizeBounds2
open Fintype (card)

theorem quot_of_size_bound : ScaledDerivativeQuotientSize := by
  intro K γ σ τ _ _ _ _ _ s r 𝒮 c t ϑ z l w g₀ φ hφ ζ hζ i hW hB hA hSpec hreg
  have hz : ∀ k, QuotOfSize2 1 w (Sum.elim z (0 : Fin s → K) k) := by
    rintro (k | k)
    · simpa [← congrFun hζ k] using quot_of_size_coord (w := w) (ζ k)
    · exact quot_of_size_zero 1
  have hRegL := hreg.2.2 l
  unfold ScaledEmbedding.coord2 at hRegL
  have hNeZero : ArithmeticCore.V.evalCoeffPoly c t ϑ (𝒮.A l) ≠ 0 := by
    intro h; rw [h, zero_div] at hRegL; exact hRegL rfl
  have hB0 : ArithmeticCore.V.evalCoeffPoly c t ϑ 𝒮.B ≠ 0 := by
    intro h; rw [h, div_zero] at hRegL; exact hRegL rfl
  have hPowLe := quot_of_size_mono (Nat.pow_le_pow_left (by omega : g₀ + 1 ≤ 2 * g₀ + 1) 3)
    (quot_of_size_eval_coeff_poly c t φ hφ hSpec hA)
  have hPowLe2 := quot_of_size_mono (Nat.pow_le_pow_left (by omega : g₀ + 1 ≤ 2 * g₀ + 1) 3)
    (quot_of_size_eval_coeff_poly c t φ hφ hSpec hB)
  have hsA := quot_of_size_residue_ratio 𝒮 c t ϑ _ φ hφ hz hSpec hA hW hreg.2.1
  have hsB := quot_of_size_residue_ratio 𝒮 c t ϑ _ φ hφ hz hSpec hB hW hreg.2.1
  have key := quot_of_size_mul (quot_of_size_coord (w := w) i)
    (quot_of_size_sub (quot_of_size_div hsA hPowLe hNeZero) (quot_of_size_div hsB hPowLe2 hB0))
  refine quot_of_size_mono ?_ key
  have h1 : (2 * g₀ + 1) ^ 3 ≤ (2 * g₀ + 2) ^ 3 := Nat.pow_le_pow_left (by omega) 3
  have h2 : 8 ≤ (2 * g₀ + 2) ^ 3 := by
    calc 8 = 2 ^ 3 := by norm_num
      _ ≤ (2 * g₀ + 2) ^ 3 := Nat.pow_le_pow_left (by omega) 3
  nlinarith

end ArithmeticCore.ExtendedVars.PointBounds2.ScaledPointBound
