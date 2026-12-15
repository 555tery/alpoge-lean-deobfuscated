/- Reading edition
Combines a small multiple bound with an auxiliary estimate to give a uniform lower bound
for canonical heights of non-torsion points proportional to the logarithmic size of the
coefficients.
-/

module
public import P.Consequences.H.HeightLowerBoundRoadmap

namespace ArithmeticResults

private lemma logCoeffHeight_nonneg (A B : ℤ) : 0 ≤ shortCurveHeight A B :=
  Real.log_nonneg ((by norm_num : (1 : ℝ) ≤ 2).trans (le_max_right _ _))

private lemma inv_mul_le_inv_of_bound {J j₀ g d : ℝ} (hIndexJ : 0 ≤ J) (hJ₀ : J < j₀) (hg : 0 < g)
    (hd : g * (j₀ + 1) ≤ d) : 1 / d * J ≤ 1 / g := by
  have hd₀ : 0 < d := lt_of_lt_of_le (mul_pos hg (by linarith)) hd
  rw [one_div_mul_eq_div, div_le_div_iff₀ hd₀ hg, one_mul]
  calc J * g ≤ (j₀ + 1) * g := mul_le_mul_of_nonneg_right (by linarith) hg.le
    _ = g * (j₀ + 1) := mul_comm _ _
    _ ≤ d := hd

private lemma multipleBound_pos (H : ℕ) : 0 < heightReciprocalConst H := by
  unfold heightReciprocalConst
  positivity

public theorem canonical_height_lower_bound_assembly : CombinedLowerBoundStep := by
  intro K hPrimeBound8 hLAux3
  obtain ⟨hc, hEstimate4⟩ := hPrimeBound8
  have hL : (0 : ℝ) < (sumBound : ℝ) := one_div_pos.mp hc
  have hLocalAux2 : sumBound ≤ heightDenominator K := le_max_left _ _
  have hSumHeight : heightReciprocalConst (scaledPairBound K) * (scaledPairBound K + 1) ≤ heightDenominator K :=
    le_max_right sumBound (countingBound K)
  have hSumLeDenominator : (sumBound : ℝ) ≤ (heightDenominator K : ℝ) := by exact_mod_cast hLocalAux2
  have hSumAux6 : (heightReciprocalConst (scaledPairBound K) : ℝ) * ((scaledPairBound K : ℝ) + 1) ≤
      (heightDenominator K : ℝ) := by exact_mod_cast hSumHeight
  have hD : (0 : ℝ) < (heightDenominator K : ℝ) := hL.trans_le hSumLeDenominator
  have hg : (0 : ℝ) < (heightReciprocalConst (scaledPairBound K) : ℝ) := by
    exact_mod_cast multipleBound_pos (scaledPairBound K)
  unfold heightConstant
  refine ⟨one_div_pos.mpr hD, fun A B hΔ hReductionBound P hP ↦ ?_⟩
  have hIndexJ := logCoeffHeight_nonneg A B
  by_cases hPowLe : (scaledPairBound K : ℝ) ≤ shortCurveHeight A B
  · calc 1 / (heightDenominator K : ℝ) * shortCurveHeight A B ≤ 1 / (sumBound : ℝ) * shortCurveHeight A B :=
          mul_le_mul_of_nonneg_right (one_div_le_one_div_of_le hL hSumLeDenominator) hIndexJ
      _ ≤ canonicalHeight4 P := hEstimate4 A B hΔ hReductionBound hPowLe P hP
  · rw [not_le] at hPowLe
    exact (inv_mul_le_inv_of_bound hIndexJ hPowLe hg hSumAux6).trans
      (hLAux3 A B hΔ (scaledPairBound K) hPowLe.le P hP)

end ArithmeticResults
