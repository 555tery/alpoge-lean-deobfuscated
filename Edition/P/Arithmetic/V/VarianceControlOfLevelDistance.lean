/- Reading edition
Uses a Gram lower bound to control squared distance between an equivariant level function
and a scaled comparison level by variance and approximation errors.
-/

import P.Arithmetic.P.PreliminaryComparisonPrinciples
import P.PrimeCoordinates.W.WeightedDigitSumLinearity

open scoped NNReal
noncomputable section
namespace ArithmeticCore.E.PreliminaryApproximation
open AuxiliaryTheory AuxiliaryTheory.PrimeCoordinates AuxiliaryTheory.PrimeCoordinates.EquivariantPartitions MetricCone

namespace VarianceDistanceBound

theorem reduction_dist_sq_le_step_error_sum {K : Type} [Field K] {W : EquivariantModel K} {u v : W.M.F} {d : ℝ}
    (h : norm2 v ^ 2 - d * norm2 v ≤ pairing2 v u) : dist u v ^ 2 ≤ norm2 u ^ 2 - norm2 v ^ 2 + 2 * d * norm2 v := by
  rw [pairing2, dist_comm] at h
  linarith

end VarianceDistanceBound

open VarianceDistanceBound in
theorem compare_scales : VarianceDistanceBound := by
  intro p _ _ W _ j l d η η' ν D L L' y h h' hw hw' hy hlo hUpper hν E hE
  set a := norm2 (L.G j E)
  set b := norm2 (L'.G j E)
  have ha : a ^ 2 = j * dyadicScale η := (L.good j).norm_sq_eq_weighted_step_sum h hE
  have hb : b ^ 2 = j * dyadicScale η' := (L'.good j).norm_sq_eq_weighted_step_sum h' hE
  have ha0 : 0 ≤ a := dist_nonneg
  have hBNonneg : 0 ≤ b := dist_nonneg
  have hALeOne : a ≤ 1 := by nlinarith
  have hb1 : b ≤ 1 := by nlinarith
  have hl : (0 : ℝ) ≤ l := l.2
  have hn := norm_le_of_approx_le hy (DigitPartitions.symmetric_smul (L.good j).symmetric2 l) hUpper hE
  rw [normOf_smul] at hn
  have hp0 : norm2 (fixedProj (y E)) ≤ ν := hν E hE
  have hNormYNonneg : 0 ≤ norm2 (y E) := dist_nonneg
  have hp1 : 0 ≤ norm2 (fixedProj (y E)) := dist_nonneg
  have hip := gram_lower_of_approx_shift (DigitPartitions.symmetric_smul (L'.good j).symmetric2 l)
      (((L'.good j).le_partition h').smul l) hE.1
    (f := id) hE (hy.perm_apply_eq_of_fixes_torsion hE) (approx_le_iff_shift_invariant.1 hlo E hE)
  have hd : dist (y E) (l • L'.G j E) ^ 2 ≤ norm2 (y E) ^ 2 - (l * b) ^ 2 + 2 * d * (l * b) := by
    simpa only [Function.id_comp, normOf_smul] using reduction_dist_sq_le_step_error_sum hip
  obtain ⟨E', hOtherNondeg, ind⟩ := exists_nondegenerate_indep (ZMod (p ^ j)) hE.1
  have hDNonneg : 0 ≤ d := dist_nonneg.trans (hlo E' E (nondegenerate_pair_iff.2 ⟨hOtherNondeg, hE, ind⟩))
  have hsq : norm2 (y E) ^ 2 ≤ (l * a + ν + d) ^ 2 := pow_le_pow_left₀ hNormYNonneg (by linarith) 2
  have hScaledGapANonneg : 0 ≤ l * (d + ν) * (1 - a) := mul_nonneg (mul_nonneg hl (by linarith)) (by linarith)
  have hScaledGapBNonneg : 0 ≤ l * d * (1 - b) := mul_nonneg (mul_nonneg hl hDNonneg) (by linarith)
  have hLNuNonneg : 0 ≤ l * ν := mul_nonneg hl (by linarith)
  rw [mul_sub, ← ha, ← hb]
  nlinarith

end ArithmeticCore.E.PreliminaryApproximation
