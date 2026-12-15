/- Reading edition
Packages the maps and estimates of an interval dimension model into tower constants using
the parameter hypotheses and shared interval bounds.
-/

module

public import P.PrimeCoordinates.T.TowerInterpolationConstants
import P.PrimeCoordinates.P.PrimeFieldClosureThirdElement
import P.PrimeCoordinates.G.GaussianRowMixingAndInterpolationError

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace AuxiliaryTheory.PrimeCoordinates
open MetricCone

private def towerConstantsOfData {p : ℕ} [Fact p.Prime] [NeZero p] {W : ResidueClosureModel p} [W.IsDense] {D :
    WeightedSupportSystem W} {n : ℕ} {η l : ℝ}
    (T : IntervalDimensionModel D n η l) (h : Orthogonal2 p η l) : TowerConstants2 W n l η where
  G := T.G
  q := T.q
  f := T.f
  generator_zero_level E _ := T.generator_zero_level E
  up_symmetric := T.up_symmetric
  G_le_self j hj := T.generator_mono j j le_rfl hj
  G_neg_eq j hj E hE := by simpa using T.generator_unit_invariant j hj (-1) E hE
  G_eq_of_congr j hj E E' _ _ := T.G_eq_of_congr j hj E E'
  generator_mono := T.generator_le_smul_partition
  G_norm_sq_and_gaussian_moments j hj E hE := ⟨(T.gram_partition_generator j hj E hE).2,
      WeightedStepFiberCompatibility.hasGaussianMoments_growth_level T (by linarith [h.hScaledBound8]) hj hE⟩
  equivariant_polar_family_of_weights j hj α hα := by
    simpa only [WeightedStepFiberCompatibility.geodesicPoint_eq_mixRows _ _
        hα.1] using (T.equivariant_polar_family_of_weights j hj _ (Real.toNNReal_le_one.2 hα.2)).1
  weighted_family_le_of_le j hj α hα := by
    simpa only [WeightedStepFiberCompatibility.geodesicPoint_eq_mixRows _ _
        hα.1] using (T.equivariant_polar_family_of_weights j hj _ (Real.toNNReal_le_one.2 hα.2)).2.1
  growth_geodesic_moments_and_bounds _ hj _ hα _ hE := WeightedStepFiberCompatibility.growth_geodesic_moments_and_bounds T hj h hα hE
  q_equivariant := T.q_equivariant
  q_le_integrated_column_dimension := T.q_le_integrated_column_dimension
  q_norm_le := T.q_norm_le
  prepend_digit_symmetric := T.prepend_digit_symmetric
  stage_identity := T.prepend_digit_le_partition
  f_norm_sq_eq := T.f_norm_sq_eq
  q_join_G_gaussian_moments j hj E₁ E₂ hE := (T.gaussian_moments_and_box j hj 1 le_rfl E₁ E₂ hE).2.2.2
  box_line_eq_of_sub_dvd_by_prime2 j hj _ _ _ _ hE hs :=
      WeightedStepFiberCompatibility.PrimeShiftInvariant.box_line_eq_of_sub_dvd_by_prime (y :=
      LevelFunction.mul (upperThreshold η l) (T.G j)) (T.prime_shift_invariant j hj) hE hs
  three_sample_row_interpolation _ hj _ hr _ _ hE := WeightedStepFiberCompatibility.three_sample_row_interpolation
      T hj hE h.hScaledBound8 hr
  scaled_q_bounds j hj ρ hρ E hE := ⟨(T.scaled_q_approximation j hj ρ hρ).1.outputNode E hE, (T.scaled_q_approximation j hj ρ hρ).2 E hE⟩
  stabilizerProj_eq_smul_f j hj ϱ hGammaLe10 E E' hE := by
    have line : linearCombo E E' p = fun ω => E ω + p * E' ω := funext fun ω => by rw [linearCombo, Int.cast_natCast]
    exact line ▸ T.stabilizerProj_eq_smul_prepend_up2 j hj _ ϱ (Real.toNNReal_le_iff_le_coe.2 hGammaLe10) E E' hE
  row_interpolation_of_alpha_lower _ hj _ _ s _ _ _ hk hc hα hα₁ hE :=
      WeightedStepFiberCompatibility.row_interpolation_of_alpha_lower T hj hE hk hc h hα hα₁ s
  q_row_interpolation_dist_le _ hj _ _ s _ _ hk hc hE := WeightedStepFiberCompatibility.q_row_interpolation_dist_le T hj hE hk hc s

end AuxiliaryTheory.PrimeCoordinates
