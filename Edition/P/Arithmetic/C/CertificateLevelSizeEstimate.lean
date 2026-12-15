/- Reading edition
Proves the certificate bound is at least 1 and an elementary product inequality, then
combines them into a size estimate at a given level.
-/

import P.Arithmetic.S.ScaledLevelEstimateComponents

noncomputable section
namespace ArithmeticCore.ExtendedVars.PointBounds2.ScaledPointBound
open ArithmeticCore.V.FourPointHypotheses
open ArithmeticCore.ExtendedVars.PrimeDefects.MatchedGenerated.AuxiliaryOrTangentAlternative (certificate_bound_le_two_pow_forward_growth thousand_le_iterate)

namespace LevelSizeEstimate

theorem one_le_certificateBound (M g : ℕ) : 1 ≤ HeightGrowth.certificateBound M g := by
  unfold HeightGrowth.certificateBound
  exact Nat.one_le_pow _ _ (by omega)

theorem scaled_product_bounds (P E GroundRelation H e₀ S : ℝ) (hP : 1 ≤ P) (hE : 1 ≤ E) (hH : 1 ≤ H) (he₀ : 0 ≤ e₀)
    (hS : 0 ≤ S) (hSLe14 : S ≤ GroundRelation * (GroundRelation * H)) :
    0 ≤ P * (E * (1 + S) + e₀) ∧ P * (E * (1 + S) + e₀) ≤ P * E * (1 + GroundRelation ^ 2) * (H + e₀) := by
  have hOneLePE : 1 ≤ P * E := one_le_mul_of_one_le_of_one_le hP hE
  have hS' : 1 + S ≤ (1 + GroundRelation ^ 2) * H := by nlinarith
  have hOneLeSq : 1 ≤ 1 + GroundRelation ^ 2 := by nlinarith
  refine ⟨by positivity, ?_⟩
  have h1 : P * E * (1 + S) ≤ P * E * ((1 + GroundRelation ^ 2) * H) :=
    mul_le_mul_of_nonneg_left hS' (by linarith)
  have h2 : P * e₀ ≤ P * E * (1 + GroundRelation ^ 2) * e₀ := by
    have : P ≤ P * E * (1 + GroundRelation ^ 2) := by nlinarith
    exact mul_le_mul_of_nonneg_right this he₀
  nlinarith

end LevelSizeEstimate

open LevelSizeEstimate in
theorem level_size_estimate : LevelSizeEstimate := by
  intro a G G' h g m r s H e₀ S hs ha hH he₀ hS hSLe14
  have hK : G g * (1 + (scaledLevelDegreeBound G g m r s + 2) ^ 6 *
      HeightGrowth.certificateBound (G (G (G g))) (G (G (G g))) ^ 3 * (1 + G g ^ 2)) ≤ 2 ^ G' g :=
    certificate_bound_le_two_pow_forward_growth h g m r s hs ha
  have hTripleG := one_le_certificateBound (G (G (G g))) (G (G (G g)))
  have hThousandLeG : (1000 : ℝ) ≤ G g := by exact_mod_cast thousand_le_iterate h.1 g
  set N := scaledLevelDegreeBound G g m r s
  set tripleConst := HeightGrowth.certificateBound (G (G (G g))) (G (G (G g)))
  set K : ℕ := (N + 2) ^ 6 * tripleConst ^ 3 * (1 + G g ^ 2) with hKDef7
  have hKr : (G g : ℝ) * (1 + K) ≤ ((2 ^ G' g : ℕ) : ℝ) := by exact_mod_cast hK
  have hT : scaledLevelHeightBound G g m r s S e₀ = ((N : ℝ) + 2) ^ 6 * ((tripleConst : ℝ) ^ 3 * (1 + S) + e₀) := rfl
  obtain ⟨threshold, hTK⟩ := scaled_product_bounds (((N : ℝ) + 2) ^ 6) ((tripleConst : ℝ) ^ 3) (G g) H e₀ S
    (one_le_pow₀ (by linarith [(Nat.cast_nonneg N : (0 : ℝ) ≤ N)]))
    (one_le_pow₀ (by exact_mod_cast hTripleG)) hH he₀ hS hSLe14
  have hKEq : ((N : ℝ) + 2) ^ 6 * (tripleConst : ℝ) ^ 3 * (1 + (G g : ℝ) ^ 2) = K := by rw [hKDef7]; push_cast; ring
  rw [hKEq, ← hT] at hTK
  rw [← hT] at threshold
  have hK0 : (0 : ℝ) ≤ K := Nat.cast_nonneg _
  have hHENonneg : 0 ≤ H + e₀ := by linarith
  have hB : (G g : ℝ) * (1 + K) * (H + e₀) ≤ ((2 ^ G' g : ℕ) : ℝ) * (H + e₀) :=
    mul_le_mul_of_nonneg_right hKr hHENonneg
  refine ⟨?_, ?_, ?_⟩
  · have : (K : ℝ) * (H + e₀) ≤ G g * (1 + K) * (H + e₀) :=
      mul_le_mul_of_nonneg_right (by nlinarith) hHENonneg
    linarith
  · rw [abs_of_nonneg threshold]
    calc (G g : ℝ) * (H + scaledLevelHeightBound G g m r s S e₀) ≤ G g * (H + K * (H + e₀)) := by gcongr
      _ ≤ G g * (1 + K) * (H + e₀) := by nlinarith
      _ ≤ _ := hB
  · have : (G g : ℝ) * H ≤ G g * (1 + K) * (H + e₀) := by nlinarith
    linarith

end ArithmeticCore.ExtendedVars.PointBounds2.ScaledPointBound
