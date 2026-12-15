/- Reading edition
Combines Gram constraints with a distance hypothesis to identify h with c • z ⊞2 V and
bound its distance from (c + 2) • z by √(2κ).
-/

import P.NumberFields.T.TwoRowInterpolationBoundAssemblyPart2

open scoped NNReal
noncomputable section
namespace ArithmeticCore.NumberFields.AuxiliaryEstimates.SaturatedFiltration
open AuxiliaryTheory MetricCone

namespace ScaledDistanceBoundOfGram

variable {X : Type*} [MetricSpace X] [MetricCone X] [CompleteCATZeroSpace X]

theorem dist_box_le_zero_of_gram_bounds {h z V : X} {c : ℝ≥0} {κ : ℝ} (hGramLower8 : (c + 2) * norm2 z ^ 2 - κ ≤ pairing2 h z)
    (hDistHV : dist h V ≤ c * norm2 z) (hzV : pairing2 z V = 2 * norm2 z ^ 2 - κ) : dist h (c • z ⊞₂ V) ≤ 0 := by
  have hy := inner_box_left_of_compatible h (c • z) V
  rw [inner_smul_right2] at hy
  have hn := normOf_box_sq (c • z) V
  rw [normOf_smul, inner_smul_left2] at hn
  have hsq : dist h V ^ 2 ≤ (c * norm2 z) ^ 2 :=
    pow_le_pow_left₀ dist_nonneg hDistHV 2
  rw [dist_sq_eq_norm_sq_sub_inner] at hsq
  have hd := dist_sq_eq_norm_sq_sub_inner h (c • z ⊞₂ V)
  have hc : (0 : ℝ) ≤ c := c.2
  have hle : dist h (c • z ⊞₂ V) ^ 2 ≤ 0 := by
    rw [hd, hn]; nlinarith
  nlinarith [dist_nonneg (x := h) (y := c • z ⊞₂ V)]

theorem dist_double_eq_sqrt_of_gram {z V : X} {κ : ℝ} (hGramEq11 : pairing2 V V + 4 * norm2 z ^ 2 - 4 * pairing2 z V = 2 * κ) :
    dist V ((2 : ℝ≥0) • z) = √(2 * κ) := by
  have hd := dist_sq_eq_norm_sq_sub_inner V ((2 : ℝ≥0) • z)
  rw [normOf_smul, inner_smul_right2, ← inner_self, inner_comm V z] at hd
  push_cast at hd
  rw [← Real.sqrt_sq dist_nonneg, hd, ← hGramEq11]
  ring_nf

theorem dist_box_scaled_le_dist_double (z V : X) (c : ℝ≥0) : dist (c • z ⊞₂ V) ((c + 2) • z) ≤ dist V ((2 : ℝ≥0) • z) := by
  rw [← smul_box_smul_same c 2 z]
  simpa using dist_box_eq_of_compatible (c • z) V (c • z) ((2 : ℝ≥0) • z)

end ScaledDistanceBoundOfGram

theorem scaled_distance_bound_of_gram : ScaledDistanceBoundOfGram := by
  intro p _ _ W h z V c κ hGramLower8 hDistHV hzV hGramEq11
  calc dist h ((c + 2) • z) ≤ dist h (c • z ⊞₂ V) + dist (c • z ⊞₂ V) ((c + 2) • z) := dist_triangle _ _ _
    _ ≤ 0 + dist V ((2 : ℝ≥0) • z) :=
        add_le_add (ScaledDistanceBoundOfGram.dist_box_le_zero_of_gram_bounds hGramLower8 hDistHV hzV) (ScaledDistanceBoundOfGram.dist_box_scaled_le_dist_double z V c)
    _ = √(2 * κ) := by rw [zero_add, ScaledDistanceBoundOfGram.dist_double_eq_sqrt_of_gram hGramEq11]

end ArithmeticCore.NumberFields.AuxiliaryEstimates.SaturatedFiltration
