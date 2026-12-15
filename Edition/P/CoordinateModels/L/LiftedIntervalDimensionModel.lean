/- Reading edition
Constructs an interval dimension model at any level in a dense ambient space by lifting
each function of the given interval family.
-/

module
public import P.PrimeCoordinates.I.IntervalDimensionRowInterpolation
import all P.PrimeCoordinates.I.IntervalDimensionRowInterpolation
import P.PrimeCoordinates.P.PrimePowerReductionAndLevelLifts
import P.PrimeCoordinates.W.WindowLiftMixingAndThreeNodeCut

@[expose] public section
open scoped NNReal BigOperators
noncomputable section
namespace AuxiliaryTheory.CoordinateModels.WeightedStepFiberCompatibility
open MetricCone CompleteCATZeroSpace PrimeCoordinates
variable {p : ℕ} [Fact p.Prime] {W : ResidueClosureModel p}

open RowInterpolation in
theorem nonempty_interval_dimension_model [W.IsDense] {D : WeightedSupportSystem W} {η l : ℝ} (h :
    PrimeCoordinates.Orthogonal2 p η l) (T : OrderedLevels D η l) (n : ℕ) :
    ∃ T' : IntervalDimensionModel D n η l, ∀ j, T'.G j = (T.G j).up n := by
  choose O hG' hq controlled_approx_of_same_point using T.step
  have hG := T.good
  have hf := fun j => (O j).lift_successor_one h (hG j)
  exact ⟨{
    G j := (T.G j).up n
    f j := (prependDigit (T.G j)).up n
    q j := (T.q j).up n
    generator_zero_level E := by rw [T.zero]
    up_symmetric j hj := symmetric_up2 hj (hG j).symmetric2
    G_eq_of_congr j hj E E' := up_eq_of_pow_dvd_sub hj _
    generator_unit_invariant j hj β E := up_unit_invariant hj (hG j).unit β
    generator_mono j j' := T.le_up_of_le h
    generator_le_smul_partition j hj := up_le_partition hj (hG j).symmetric2.eqv ((hG j).le_partition h)
    gram_partition_generator j hj E hE := ⟨((hG j).up_properties h hj).2.2.2.2.1 E hE,
        (hG j).norm_sq_eq_weighted_step_sum h (nondegenerate_reduce hj hE)⟩
    generator_controlled_by_digit_sum j hj := ((hG j).up_properties h hj).2.2.2.2.2
    shiftAdd j hj L L' hL := by simpa only [one_smul] using lift_up_shift_add h (hG j) hj (hG' j) hL
    prepend_digit_symmetric j hj := symmetric_up2 hj (hf j).symmetric2
    prepend_digit_le_partition j hj := up_le_partition hj (hf j).symmetric2.eqv ((hG j).prepend_digit_le_partition h)
    f_norm_sq_eq j hj E hE := ((hG j).prepend_digit_mass_and_norm_sq h (nondegenerate_reduce hj hE)).2
    fCongr j hj E E' := up_eq_of_pow_dvd_sub hj _
    prepend_digit_flat j hj := RowInterpolation.le_up_of_le hj ((hG j).prepend_digit_flat h)
    prepend_box_up_shear_invariant j hj L L' hL := by simpa only [one_smul] using lift_up_shift_add h (hG j) hj (hf j) hL
    stepLe j hj := RowInterpolation.le_up_of_le hj ((hG' j).mono h (hG j) (hf j) le_rfl fun μ _ =>
      Set.indicator_le_self' (fun _ _ => zero_le_one) μ)
    q_equivariant j hj := symmetric_up2 hj (hq j).symmetric2
    qCongr j hj E E' := up_eq_of_pow_dvd_sub hj _
    unitInvariant j hj β E := up_unit_invariant hj (fun β _ => (hq j).scaleParameter h (hG j) β) β
    qLe j hj := RowInterpolation.le_up_of_le hj ((hq j).mono h (hG j) (hq j) le_rfl fun _ _ => le_rfl)
    q_le_integrated_column_dimension j hj := up_le_smul_partition hj (hq j).symmetric2.eqv (hq j).le
    q_norm_le j hj E hE := norm_lift_le h (hG j) (hq j) hj.le (nondegenerate_reduce hj hE)
    prime_shift_invariant j hj L L' := lift_up_shift_add h (hG j) hj (hq j)
    equivariant_polar_family_of_weights j hj α := equivariant_polar_family_of_weights h (hG j) hj (hG' j)
    gram_mix_rows j hj α hα α' hα' E := gram_mix_rows h (hG j) hj (hG' j) hα hα'
    mix_rows_shift_add j hj α hα L L' := mix_rows_shift_add h (hG j) hj (hG' j) hα
    gaussian_moments_and_box j hj α hα E E' := gaussian_moments_and_box h (hG j) hj (hG' j) (hq j) hα
    endpoint_row_pair_estimate j hj x hx E₁ E₂ := endpoint_row_pair_estimate h (hG j) hj (hG' j) (hq j) hx
    scaled_q_approximation j hj ρ hρ := scaled_q_approximation h (hG j) hj (hq j) hρ (controlled_approx_of_same_point j ρ hρ)
    stabilizerProj_eq_smul_prepend_up2 j hj c ϱ hGammaLe10 E E' := stabilizerProj_eq_smul_prepend_up h (hG j) hj hGammaLe10
    mix_rows_large_set_estimate j hj α hα C E₁ E₂ s := mix_rows_large_set_estimate h (hG j) hj (hG' j) hα C s
    three_point_set_estimate j hj C E₁ E₂ s := three_point_set_estimate h (hG j) hj (hq j) C s }, fun _ => rfl⟩

end AuxiliaryTheory.CoordinateModels.WeightedStepFiberCompatibility
