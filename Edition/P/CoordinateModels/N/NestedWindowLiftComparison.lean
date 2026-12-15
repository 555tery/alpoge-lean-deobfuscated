/- Reading edition
Combines constant lifts and energy bounds for nested windows to compare the resulting
growth functions after a lift step.
-/

module

public import P.PrimeCoordinates.I.IteratedGrowthFunctionLifts
import P.CoordinateModels.S.ShiftedPairOrderAndInterpolation
import P.CoordinateModels.M.MonotonicityOfProjectedComplements
import P.CoordinateModels.E.EnergyLiftAtProjectivePointSix
import P.PrimeCoordinates.W.WindowLiftMixingAndThreeNodeCut
import P.PrimeCoordinates.P.PrimePowerReductionAndLevelLifts
import P.PrimeCoordinates.T.ThresholdBranchWeights
import all P.PrimeCoordinates.D.DigitFiltrationsAndGrowthFunctions

@[expose] public section

open Filter Topology
open scoped NNReal
noncomputable section
namespace AuxiliaryTheory.CoordinateModels.LevelFunctionOrder
open MetricCone PrimeCoordinates
variable {p : ℕ} [Fact p.Prime] {W : ResidueClosureModel p} {D : WeightedSupportSystem W} {η l η' l' : ℝ} {j : ℕ} [W.IsDense]
  {G G' : LevelFunction W j} {O : GrowthActionCompatibility D η l G} {O' : GrowthActionCompatibility D η' l' G'}

private theorem lift_constant_prependDigit (O : GrowthActionCompatibility D η l G) (h :
    PrimeCoordinates.Orthogonal2 p η l) (hG : Good D η l j G) (c : ℝ≥0) :
    O.Lift c (Set.univ.indicator fun _ => c) fun E => c • prependDigit G E := by
  convert (O.lift_successor_one h hG).smul h hG c using 1
  · simp
  · funext μ
    simp

private theorem energy_bound_and_pos_iff (h' : PrimeCoordinates.Orthogonal2 p η' l') (sub :
    joinShiftedUnit η' l' ⊆ joinShiftedUnit η l) {μ : ℝ} (hμ : 1 ≤ μ) :
    energy η' l' μ ≤ (upperThreshold η' l' • windowIndicator η l) μ := by
  by_cases mem : μ ∈ joinShiftedUnit η l
  · have low : energy η' l' μ ≤ upperThreshold η' l' := Real.toNNReal_mono ((min_le_left _ _).trans (by linarith))
    simpa [windowIndicator, mem] using low
  · exact (not_lt.1 fun pos => mem (sub ((h'.energy_bound_and_pos_iff μ).2.1 pos))).trans zero_le

omit [Fact p.Prime] in
private theorem level_le_upperThreshold (h : PrimeCoordinates.Orthogonal2 p η l) : l.toNNReal ≤ upperThreshold η l :=
  Real.toNNReal_le_toNNReal (by rw [upperWindow]; nlinarith [h.hEtaNonneg3, h.routing_lower_bound])

variable (h : PrimeCoordinates.Orthogonal2 p η l) (h' : PrimeCoordinates.Orthogonal2 p η' l') (hG :
    Good D η l j G) (hG' : Good D η' l' j G') (le : Le G' G)
include h h' hG hG' le

private theorem exists_lift_ge (O : GrowthActionCompatibility D η l G) {q' : LevelFunction W (j + 1)} (hq' :
    O'.Lift (upperThreshold η' l') (energy η' l') q') :
    ∃ q, O.Lift (upperThreshold η' l') (energy η' l') q ∧ Le q' q := by
  have hf := lift_constant_prependDigit O h hG l'.toNNReal
  have hf' := lift_constant_prependDigit O' h' hG' l'.toNNReal
  have hy := fun c => (O.lift_smul_up_zero h hG c).symmetric2
  have hy' := fun c => (O'.lift_smul_up_zero h' hG' c).symmetric2
  obtain ⟨q, hq, hQSpec⟩ := exists_energy_lift_at_six O h hG h' MeasurableSet.univ (Set.subset_univ _) hf
  have hPrependDigitLe : Le (prependDigit G') (prependDigit G) := prepend_digit_mono hG'.symmetric2.eqv
      (hG'.le_partition h') hG.symmetric2.eqv le
  have generator_mono : Le (G'.up (j + 1)) (G.up (j + 1)) := RowInterpolation.le_up_of_le j.le_succ le
  have eqv := eqv_shiftedPair hf.symmetric2.eqv (hy l'.toNNReal).eqv
  refine ⟨q, hq, le_left_of_shiftedPair_le (s := (6 : ZMod p)) hq'.symmetric2 (hy' (upperThreshold η' l'))
      hq.symmetric2.eqv (hy (upperThreshold η' l')) ?_⟩
  exact fibre_interp_mono (θ := doubleLowerThreshold η' l') (C := zeroTwoThreePoints p) (s :=
      (6 : ZMod p)) (eqv_shiftedPair hf'.symmetric2.eqv (hy' l'.toNNReal).eqv) eqv
    (fun E E' hE => hf'.fibreInterp_add_fixed h' hG' hE.toPaired _ hE.linear_independent_of_cover _ (fun v _ =>
        (eqv v).perm_apply_eq_of_fixes_torsion hE.snd) _)
    (fun E => inFixedPolar_shiftedPair hq'.symmetric2 (hy' _) _) (fun E => inFixedPolar_shiftedPair hq.symmetric2 (hy _) _)
    (fun E hE => RowInterpolation.three_node_interp_polar_and_cut h' hG' hq' MeasurableSet.univ
        (Set.subset_univ _) hf' hE) (fun E hE => hQSpec _ _ hE)
    (shiftedPair_mono hf'.symmetric2 (hy' _) hf.symmetric2.eqv (hy _).eqv (hPrependDigitLe.smul _) (generator_mono.smul _))

theorem le_pointInsertion (sub : joinShiftedUnit η' l' ⊆ joinShiftedUnit η l) {G₁ nextLift q q' :
    LevelFunction W (j + 1)} (hG₁ : Good D η l (j + 1) G₁)
    (step : IsLiftStep D η l G G₁ q) (opposite_step_neg_eq : IsLiftStep D η' l' G' nextLift q') : Le nextLift G₁ := by
  obtain ⟨O, lift, -⟩ := step
  obtain ⟨O', -, hq', hOpenAux⟩ := opposite_step_neg_eq
  obtain ⟨q'', hq'', le₁⟩ := exists_lift_ge h h' hG hG' le O hq'
  have hLiftSmul := lift.smul h hG (upperThreshold η' l')
  have le₂ : Le q' fun E => upperThreshold η' l' • G₁ E := le₁.trans hq'.symmetric2.eqv hq''.symmetric2 hLiftSmul.symmetric2.eqv
    (hq''.mono h hG hLiftSmul (mul_one _).ge fun μ hμ => energy_bound_and_pos_iff h' sub hμ.1)
  have hScaledLiftLe : ∀ ρ : ℝ≥0, 1 ≤ ρ → Le (meet2 W l'.toNNReal fun E => ρ • q' E) fun E => l'.toNNReal • G₁ E :=
    fun ρ hρ => by
      have top : ∀ E, Uniform2 E → meet2 W l'.toNNReal (fun E => (ρ * upperThreshold η' l') • G₁ E) E = l'.toNNReal • G₁ E :=
        fun E hE => hG₁.scaled_growth_restrict_eq h ((level_le_upperThreshold h').trans (le_mul_of_one_le_left' hρ)) hE
      have symmetric2 := symmetric_smul hG₁.symmetric2 (ρ * upperThreshold η' l')
      refine le_congr_right (projectedComplement_mono (symmetric_smul hq'.symmetric2 ρ) symmetric2 _
          (O'.lift_scaled_energy h' hG' hq' hρ).symmetric2
        ⟨projected_shift_equivariant symmetric2.eqv _, fun E hE => top E hE ▸ (hG₁.symmetric2.outputNode E hE).smul _⟩ ?_) top
      simpa only [mul_smul] using le₂.smul ρ
  have one_le : ∀ n : ℕ, (1 : ℝ≥0) ≤ n + 1 := fun n => le_add_self
  refine le_of_smul_le_smul (Real.toNNReal_pos.2 (by linarith [h'.routing_lower_bound] : 0 < l')).ne'
    (le_of_tendsto2 (fun n => hScaledLiftLe _ (one_le n)) fun E hE => ?_)
  have lim : Tendsto (fun n : ℕ => l' ^ 2 / ((n + 1 : ℝ≥0) : ℝ)) atTop (𝓝 0) := by
    simpa [div_eq_mul_inv] using tendsto_one_div_add_atTop_nhds_zero_nat.const_mul (l' ^ 2)
  refine tendsto_iff_dist_tendsto_zero.2 (squeeze_zero (fun _ => dist_nonneg)
    (fun n => Real.le_sqrt_of_sq_le (hOpenAux _ (one_le n) E hE)) ?_)
  simpa using lim.sqrt

end AuxiliaryTheory.CoordinateModels.LevelFunctionOrder
