/- Reading edition
Bounds the Busemann Gram gap after common scaling using a local defect evaluated at an
integer multiple of one filtration and the squared centered norm of the other.
-/

import P.NumberFields.L.LiftedConvolutionEstimateConditionsPart3
import P.Arithmetic.S.ScaledBusemannDiscrepancyBoundPart2

open scoped NNReal
noncomputable section
namespace ArithmeticCore.NumberFields.BoxEstimates
open AuxiliaryTheory AuxiliaryTheory.EffectiveMixedShimuraModelForm MetricCone NumberField HeightElimination ArithmeticCore.NumberFields ArithmeticCore.NumberFields.SlopeEstimates ArithmeticCore.E.IsAdmissibleZeta

theorem scaled_gram_gap_le_of_busemann_bound (hVolumeBound3 : LiftedConvolution.ZeroVolumeConvolutionBound) : ScaledBusemannGramGapBound := by
  intro A q w Θ R N m hAdmissible hAuxiliary hw hΘ hN
  have hN' : (0 : ℝ) < N := by exact_mod_cast hN
  have hvol : (A.bracket2 q).volume3 ((A.bracket2 q).nu2 (m • w)) = 0 := ((A.bracket2 q).center_properties (m • w) (m • w)).2.1
  have hScaledBound : GridBounded ((N : ℝ≥0) • w) 1 ((N * R : ℕ) : ℝ) := grid_bounded_one_iff_integer_step.2 (by simpa using hw.smul N)
  have mΘ : GridBounded Θ 1 ((N * R : ℕ) : ℝ) :=
    (grid_bounded_one_iff_integer_step.2 hΘ).mono_radius (by exact_mod_cast Nat.le_mul_of_pos_left R hN)
  have hcol := hVolumeBound3 A one_pos (hAdmissible.smul _) hAuxiliary hScaledBound mΘ q _ hvol
  have h1 := ((A.bracket2 q).inner_le_busemann ((N : ℝ≥0) • w) (m • w)).1
  rw [Filtration2.truncation_smul, Filtration2.truncation_smul, inner_smul_smul, inner_self] at h1
  have h2 := (abs_le.1 ((A.bracket2 q).abs_busemann_le ((N : ℝ≥0) • w ⊞₂ Θ) ((A.bracket2 q).nu2 (m • w)))).2
  rw [(A.bracket2 q).dist_center_origin, Filtration2.truncation_smul, normOf_smul] at h2
  have h3 := (A.bracket2 q).busemann_smul_shift m 0 Θ ((A.bracket2 q).nu2 (m • w))
  rw [Filtration2.translate_zero] at h3
  have hsq := normOf_box_sq ((N : ℝ≥0) • w.center2) Θ.center2
  rw [← Filtration2.truncation_smul, centered_add_centered3, Filtration2.truncation_smul, normOf_smul, inner_smul_left2] at hsq
  simp only [NNReal.coe_natCast] at h1 hsq
  have hCenteredApp := mul_le_of_sq_eq_add (W := norm2 w.center2) (B := norm2 ((N : ℝ≥0) • w ⊞₂ Θ).center2) (I := pairing2 w.center2 Θ.center2)
    (T := norm2 Θ.center2) hN' hsq
  unfold ArithmeticModel2.localPairingDefect
  rw [h3, Filtration2.truncation_smul, Filtration2.truncation_smul, inner_smul_smul]
  have hm : (0 : ℝ) ≤ m := m.2
  have hb : (A.bracket2 q).b Θ ((A.bracket2 q).nu2 (m • w)) ≤ A.B.mapVector q ((N : ℝ≥0) • w) Θ
      + m * norm2 w.center2 * norm2 ((N : ℝ≥0) • w ⊞₂ Θ).center2 - N * m * norm2 w.center2 ^ 2 := by
    nlinarith
  have hMulLe := mul_le_mul_of_nonneg_left hCenteredApp (mul_nonneg hm hm)
  have := mul_le_mul_of_nonneg_left hb hm
  have e : (m : ℝ) * (m * norm2 Θ.center2 ^ 2 / (2 * N)) = m * m * (norm2 Θ.center2 ^ 2 / (2 * N)) := by ring
  rw [mul_add, e]
  linarith

end ArithmeticCore.NumberFields.BoxEstimates
