/- Reading edition
Combines rational approximation and local projection estimates to obtain box law lifts for
interpolated levels with explicit error and degree allowances.
-/

import P.PrimeCoordinates.R.RationalLiftsOfSplitLevelSteps
import P.PrimeCoordinates.T.TowerBudgetsAndStabilizerApproximation
import P.Arithmetic.S.ScaleFilterAndPowerEstimates
import P.PrimeCoordinates.S.StabilizerApproximationForLinearCombinations
import P.PrimeCoordinates.S.ScaleRegimeBranchLiftingData
import P.PrimeCoordinates.L.LevelStepApproximationDescent

section
open Filter Topology MeasureTheory
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace AuxiliaryTheory.PrimeCoordinates.LevelStepLifting
variable [ArithmeticCore.Scales.logT]
open MetricCone
variable {A : ArithmeticModel} {d : DegreeTheory A} {C : ℝ} {n C₀ : ℕ}
theorem _root_.ArithmeticCore.Scales.approximable_mono {s : Sc} {𝒮 : ArithmeticCore.Scales.StructuralData A n C₀ s} {x} {z ε ε' D D' : ℝ}
    (h : ArithmeticCore.Scales.HasBoxLawLifts d 𝒮 x z ε D) (hε : ε ≤ ε')
    (hD : D ≤ D') : ArithmeticCore.Scales.HasBoxLawLifts d 𝒮 x z ε' D' := fun L hL =>
  let ⟨y, hy, hl⟩ := h L hL
  ⟨y, hy.mono le_rfl hD, hl.mono hε hε⟩
variable (hA : DegreeEstimates d C) (h₀ : 10 ≤ C₀)
include hA h₀
theorem _root_.ArithmeticCore.Scales.approximable_of_good_approx
    [ArithmeticCore.Scales.Control (n : ℝ)] [ArithmeticCore.Scales.Control (C₀ : ℝ)] : ∀ᶠ s : Sc in ArithmeticCore.Scales.scaleFilter,
        ∀ (𝒮 : ArithmeticCore.Scales.StructuralData A n C₀ s) x (y : A.M.F) (L : SampleDomain → ℤ) (z ς e ε D : ℝ),
    (∀ p, Eqv (x p) ∧ Le (x p) (partitionValue (𝒮 p).W)) → s.logSizeBound n C₀ ≤ z → BoxLaw s.J z L →
        IsRat d y ((ArithmeticCore.Scales.encoding_of_combined_input s) + 1) D →
    ArithmeticCore.Scales.GoodApprox 𝒮 ς e y x L → ς ≤ ε → e + s.invLambdaPow 1 ≤ ε →
        ArithmeticCore.Scales.HasBoxLawLifts d 𝒮 x z ε D := by
  filter_upwards [ArithmeticCore.Scales.eventually_approx_of_small_change (A := A) (n := n) h₀ 1
      (ArithmeticCore.Scales.affineLineGrading (by intro _ _; omega)),
    ArithmeticCore.Scales.eventually_box_law_size_params n (C₀ := C₀) (by omega)]
    with s controlled_approx_of_same_point eventually_sizeParams_of_large_radius 𝒮 x y L z ς e ε D hx hz hL hy hl hSigmaLe he L' hL'
  obtain ⟨g, hg⟩ := hL.conj hL'
  exact ⟨g • y, hy.g hA g,
    (controlled_approx_of_same_point 𝒮 ς e _ x _ L' hx (eventually_sizeParams_of_large_radius z L' hz hL') hg
        (hl.g (fun p => (hx p).1) hL.compare_of_coordinate_dependence g)).mono hSigmaLe he⟩
theorem _root_.ArithmeticCore.Scales.level_step_approximable_of_local_bounds (C₁ : ℕ)
    [ArithmeticCore.Scales.Control (n : ℝ)] [ArithmeticCore.Scales.Control (C₀ : ℝ)] [ArithmeticCore.Scales.Control (C : ℝ)]
        (hOffNe : 30 * C₁ + 79 ≤ ArithmeticCore.Scales.logT.be) : ∃ C' : ℕ, C' = 30 * C₁ + 77 ∧ (∀ᶠ s : Sc in
            ArithmeticCore.Scales.scaleFilter, ∀ (𝒮 : ArithmeticCore.Scales.StructuralData A n C₀ s) (j :
                ℕ) (α z ς e ε D : ℝ) (L : SampleDomain → ℤ)
    (w : A.M.F) (u : ∀ p, (𝒮 p).W.M.F), j < n → α ∈ Set.Icc (0 : ℝ) 1 → s.logSizeBound n C₀ ≤ z →
        BoxLaw s.J z L →
    IsRat d w (s.lam ^ C₁) D → D ≤ 2 * s.J ^ 2 →
        (ForMostGoodPrimes ς fun p => dist (A.restrictValue p.1 w) ((𝒮 p).shiftIncrement (u p)) ≤ e) →
    (∀ p E, PrimePowerApproximation s E L → dist (stabilizerProj L (u p)) ((𝒮 p).T.interpolated j α E) ≤ s.invLambdaPow 1) →
    ς + s.invLambdaPow 1 ≤ ε → e + 4 * s.invLambdaPow 1 ≤ ε → ε ≤ 1 / 2 →
    ArithmeticCore.Scales.HasBoxLawLifts d 𝒮 (fun p => (𝒮 p).T.interpolated j α) z ε (D + s.lam ^ C')) := by
  obtain ⟨C', hConstPos, hProj⟩ := ArithmeticCore.Scales.exists_rational_projection_approx (n := n) hA h₀ (C₁ + 1)
      (ArithmeticCore.Scales.affineLineGrading (by intro _ _; omega))
  refine ⟨C', by omega, ?_⟩
  filter_upwards [hProj,
    ArithmeticCore.Scales.eventually_approx_bounded_radius (n := n) hA h₀ 1 (ArithmeticCore.Scales.affineLineGrading
        (by intro _ _; omega)),
    ArithmeticCore.Scales.approximable_of_good_approx (n := n) hA h₀,
    ArithmeticCore.Scales.eventually_box_law_size_params n (C₀ := C₀) (by omega),
    ArithmeticCore.Scales.eventually_invPowers_pos_antitone,
    ArithmeticCore.Scales.eventually_unitIntervalModel,
    ArithmeticCore.Scales.eventually_log_power_absorption n 0 1 (ArithmeticCore.Scales.le_T (n : ℝ)),
    ArithmeticCore.Scales.eventually_le_lambda 1 (ArithmeticCore.Scales.le_T_of_le_million (by norm_num))]
    with s hProj hDistBound2 hLim3 eventually_sizeParams_of_large_radius ⟨_, invLogPow, pos,
        anti⟩ hw hn hl 𝒮 j α z ς e ε D L w u hj hα hz hL hParam6 hD
        controlled_approx_of_same_point hu hSigmaLe he hε
  clear hOffNe hConstPos
  have invLambdaPow : s.invLambdaPow (C₁ + 1) ≤ s.invLambdaPow 1 := anti (by omega)
  have hw₀ : 0 ≤ dyadicScale (ArithmeticCore.Scales.etaOfScale s) := by linarith [hw.hLowerLe, hw.pos]
  obtain ⟨w', hProjectedBound, -, hProjEstimate⟩ := hProj 𝒮 L w _ D u hL.compare_of_coordinate_dependence hParam6
      (pow_le_pow_right₀ hl (by omega)) hD
  have lift : ArithmeticCore.Scales.GoodApprox 𝒮 (ς + s.invLambdaPow 1) (e + 2 * s.invLambdaPow 1) w' (fun p =>
      (𝒮 p).T.interpolated j α) L :=
    (controlled_approx_of_same_point.conj2 hProjEstimate).mono (by linarith) fun p ⟨h₁, h₂⟩ E hE => by
      have h₃ := hu p E hE
      rw [← (𝒮 p).dist_pushforward] at h₃
      linarith [dist_triangle (A.restrictValue p.1 w') ((𝒮 p).shiftIncrement (stabilizerProj L (u p)))
          ((𝒮 p).shiftIncrement ((𝒮 p).T.interpolated j α E))]
  have unit : √(n * dyadicScale (ArithmeticCore.Scales.etaOfScale s)) ≤ 1 := by
    have h₁ : (ArithmeticCore.Scales.invLogPow s) 1 ≤ 1 := by simpa [ArithmeticCore.Scales.invLogPow] using invLogPow (Nat.zero_le 1)
    have h₂ : n * dyadicScale (ArithmeticCore.Scales.etaOfScale s) ≤ n * (ArithmeticCore.Scales.invLogPow s)
        2 := by gcongr; exact hw.variance_le_two
    rw [pow_zero, mul_one] at hn
    exact Real.sqrt_le_one.2 (by linarith)
  obtain ⟨y, hy, hlift⟩ := hDistBound2 𝒮 _ _ _ _ w' _ L
      (fun p E hE => ⟨((𝒮 p).T.growth_geodesic_moments_and_bounds j hj α hα E hE).1,
    (norm_levelStep_le _ hj hα hw₀ hE).trans unit,
        ((levelStep_symmetric _ hj hα).outputNode E hE).mean2⟩) (eventually_sizeParams_of_large_radius z L hz hL) (by linarith)
    (by linarith [pos 1]) hProjectedBound lift
  exact hLim3 𝒮 _ y L z _ _ ε _ (fun p => ⟨(levelStep_symmetric _ hj hα).eqv,
      levelStep_le_partitionElement _ hj hα⟩) hz hL hy hlift hSigmaLe
      (by linarith)
end AuxiliaryTheory.PrimeCoordinates.LevelStepLifting
