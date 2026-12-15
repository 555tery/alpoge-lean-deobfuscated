/- Reading edition
Shows that scaled energy lifts remain lifts and produces a window lift approximating every
scaled lift within l²/ρ, then deduces that such a window lift satisfies the growth
condition at the next level.
-/

module

public import P.PrimeCoordinates.G.GrowthLiftFibreInterpolation
import P.PrimeCoordinates.T.TransitionWeightClippingAndLift

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace AuxiliaryTheory.PrimeCoordinates
open MetricCone CompleteCATZeroSpace
variable {p : ℕ} [Fact p.Prime] {W : ResidueClosureModel p} {j : ℕ} {D : WeightedSupportSystem W} {η l : ℝ} {G :
    LevelFunction W j} [W.IsDense]

theorem GrowthActionCompatibility.lift_scaled_energy (O : GrowthActionCompatibility D η l G) (h :
    Orthogonal2 p η l) (hG : Good D η l j G) {q : LevelFunction W (j + 1)}
    (hq : O.Lift (upperThreshold η l) (energy η l) q) {ρ : ℝ≥0} (hρ : 1 ≤ ρ) :
    O.Lift l.toNNReal ((fun _ => l.toNNReal) ⊓ ρ • energy η l) (meet2 W l.toNNReal fun E => ρ • q E) := by
  have hl : 0 < l := by linarith [h.routing_lower_bound]
  have le : l ≤ upperWindow η l := by rw [upperWindow]; nlinarith [h.hEtaNonneg3]
  refine WeightedDigitApproximation.lift_inf_const_of_supported h hG (hq.smul h hG ρ) (Real.toNNReal_pos.2 hl).ne'
    ((Real.toNNReal_le_toNNReal le).trans (le_mul_of_one_le_left' hρ)) (fun μ => mul_le_mul_right ?_ ρ) fun μ hμ => ?_
  · exact (Real.le_toNNReal_iff_coe_le (hl.le.trans le)).2 (by nlinarith [(h.energy_bound_and_pos_iff μ).1, h.eta_lt_quarter])
  · rw [Pi.smul_apply, nonpos_iff_eq_zero.1 (not_lt.1 fun e => hμ ((h.energy_bound_and_pos_iff μ).2.1 e)), smul_eq_mul, mul_zero]
theorem GrowthActionCompatibility.exists_window_lift_approx (O : GrowthActionCompatibility D η l G) (h :
    Orthogonal2 p η l) (hG : Good D η l j G) {q : LevelFunction W (j + 1)}
    (hq : O.Lift (upperThreshold η l) (energy η l) q) : ∃ G', O.Lift 1 (windowIndicator η l) G' ∧ ∀ ρ : ℝ≥0, 1 ≤ ρ → ∀ L, Uniform2 L →
      dist (meet2 W l.toNNReal (fun E => ρ • q E) L) (l.toNNReal • G' L) ^ 2 ≤ l ^ 2 / ρ := by
  have hl : l.toNNReal ≠ 0 := (Real.toNNReal_pos.2 (by linarith [h.routing_lower_bound])).ne'
  have one_le : ∀ n : ℕ, (1 : ℝ≥0) ≤ n + 1 := fun n => le_add_self
  obtain ⟨q', hq'⟩ := GrowthActionCompatibility.exists_lift_of_l2_tendsto h hG (fun n =>
      O.lift_scaled_energy h hG hq (one_le n)) ((window_indicator_admissible η l).smul l.toNNReal)
    (squeeze_zero (fun n => integral_nonneg fun μ => sq_nonneg _) (fun n =>
        WeightedDigitApproximation.integral_sq_clipped_energy_error_le h (one_le n))
      (by simpa [div_eq_mul_inv] using tendsto_one_div_add_atTop_nhds_zero_nat.const_mul (l ^ 2)))
  have lift := hq'.smul h hG l.toNNReal⁻¹
  rw [inv_mul_cancel₀ hl, inv_smul_smul₀ hl] at lift
  refine ⟨_, lift, fun ρ hρ L hL => ?_⟩
  rw [smul_smul, mul_inv_cancel₀ hl, one_smul, WeightedDigitApproximation.dist_sq_lifts_eq_integral h hG
      (O.lift_scaled_energy h hG hq hρ) hq' hL]
  exact WeightedDigitApproximation.integral_sq_clipped_energy_error_le h hρ
theorem GrowthActionCompatibility.Lift.curve_point_gives_solution {O : GrowthActionCompatibility D η l G} (h :
    Orthogonal2 p η l) (hG : Good D η l j G) {G' : LevelFunction W (j + 1)}
    (hG' : O.Lift 1 (windowIndicator η l) G') : Good D η l (j + 1) G' := by
  refine ⟨hG'.symmetric2, fun β E hE => hG'.scaleParameter h hG β hE, hG'.mono h hG hG' le_rfl fun _ _ => le_rfl, fun E hE => ?_,
    fun E hE => ?_, hG.up_le_prepend_of_bounds h hG'.symmetric2 (by simpa using hG'.le)
      ((O.lift_up_zero h hG).mono h hG hG' le_rfl fun _ _ => zero_le)
      (hG'.mono h hG (O.lift_successor_one h hG) le_rfl fun μ _ => Set.indicator_le_self' (fun _ _ => zero_le_one) μ)⟩
  · convert hG'.controlled_approx_of_same_point E hE using 1
    refine WeightedDigitApproximation.finsetBoxSum_congr fun i hi => congrArg (D.fibre_interp_indicator_eq_box_add · _)
        (funext fun μ => ?_)
    rw [WeightedDigitApproximation.transitionWeights_apply_of_supported (γ := windowIndicator η l) fun μ hμ =>
        Set.indicator_of_notMem hμ _, one_mul]
    split_ifs with h₁ h₂
    exacts [rfl, rfl, absurd (Finset.mem_range.1 hi) (by omega)]
  · rw [hG'.mass2 h hG hE, h.window_indicator_moments.1]
    push_cast
    ring

end AuxiliaryTheory.PrimeCoordinates
