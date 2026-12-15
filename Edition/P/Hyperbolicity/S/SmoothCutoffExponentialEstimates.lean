/- Reading edition
Constructs a smooth cutoff times a complex exponential and combines derivative and
approximation estimates to bound its weighted squared norm and antiholomorphic
derivatives.
-/

import P.Hyperbolicity.R.RegularizedWeightedApproximation

noncomputable section

open MeasureTheory Metric Set Filter Topology Complex
open scoped ContDiff

namespace ArithmeticCore.Hyperbolic2.Subharmonic.CombinedIntermediateConditionStep.CutoffExponential

open ArithmeticCore.Hyperbolic2 ArithmeticCore.Hyperbolic2.Subharmonic.CombinedIntermediateConditionStep.RegularizedMassEstimates
  ArithmeticCore.Hyperbolic2.Subharmonic.CombinedIntermediateConditionStep.WeightedHolomorphicNorms

variable {n : ℕ}

def smoothCutoff (y : ComplexVec n) : ℝ := Real.smoothTransition (16 / 3 * (1 / 4 - normSq2 y))

theorem cont_diff_cutoff : ContDiff ℝ ∞ (smoothCutoff : ComplexVec n → ℝ) :=
  Real.smoothTransition.contDiff.comp (contDiff_const.mul (contDiff_const.sub cont_diff_sum_norm_sq3))

theorem cutoff_eq_one_of_sum_norm_sq_lt {y : ComplexVec n} (hy : normSq2 y < 1 / 16) : smoothCutoff y = 1 :=
  Real.smoothTransition.one_of_one_le (by linarith)

theorem cutoff_eq_zero_of_le_sum_norm_sq {y : ComplexVec n} (hy : 1 / 4 ≤ normSq2 y) : smoothCutoff y = 0 :=
  Real.smoothTransition.zero_of_nonpos (by nlinarith)

theorem cutoff_mem_unit_interval (y : ComplexVec n) : 0 ≤ smoothCutoff y ∧ smoothCutoff y ≤ 1 :=
  ⟨Real.smoothTransition.nonneg _, Real.smoothTransition.le_one _⟩

theorem fderiv_cutoff_eq_zero_near_origin {y : ComplexVec n} (hy : normSq2 y < 1 / 16) : fderiv ℝ smoothCutoff y = 0 := by
  have h : (smoothCutoff : ComplexVec n → ℝ) =ᶠ[𝓝 y] fun _ => 1 := by
    have ho : IsOpen {z : ComplexVec n | normSq2 z < 1 / 16} :=
      isOpen_lt (cont_diff_sum_norm_sq3 (n := n)).continuous continuous_const
    filter_upwards [ho.mem_nhds hy] with z hz using cutoff_eq_one_of_sum_norm_sq_lt hz
  rw [h.fderiv_eq, fderiv_const_apply]

theorem exists_uniform_fderiv_cutoff_bound : ∃ K, 0 ≤ K ∧ ∀ y : ComplexVec n, ‖fderiv ℝ smoothCutoff y‖ ≤ K := by
  have hsupp : HasCompactSupport (smoothCutoff : ComplexVec n → ℝ) := by
    refine HasCompactSupport.intro (isCompact_closedBall (0 : ComplexVec n) 1) fun y hy => cutoff_eq_zero_of_le_sum_norm_sq ?_
    have h1 : 1 < ‖y‖ := by simpa using hy
    nlinarith [norm_sq_le_sum_norm_sq3 y]
  obtain ⟨K, hK⟩ := (cont_diff_cutoff.continuous_fderiv (by simp)).bounded_above_of_compact_support
    (hsupp.fderiv ℝ)
  exact ⟨max K 0, le_max_right _ _, fun y => (hK y).trans (le_max_left _ _)⟩

def cutoffExpHalf (P : ComplexVec n → ℂ) (y : ComplexVec n) : ℂ := (smoothCutoff y : ℂ) * cexp (1 / 2 * P y)

theorem cutoff_exp_eventually_zero (P : ComplexVec n → ℂ) {y : ComplexVec n} (hy : 1 / 4 < normSq2 y) :
    cutoffExpHalf P =ᶠ[𝓝 y] fun _ => 0 := by
  have ho : IsOpen {z : ComplexVec n | 1 / 4 < normSq2 z} := isOpen_lt continuous_const (cont_diff_sum_norm_sq3 (n := n)).continuous
  filter_upwards [ho.mem_nhds hy] with z hz
  simp [cutoffExpHalf, cutoff_eq_zero_of_le_sum_norm_sq hz.le]

theorem mem_unit_ball_of_sq_norm_lt_one {y : ComplexVec n} (hy : normSq2 y < 1) : y ∈ ball (0 : ComplexVec n) 1 := by
  rw [mem_ball_zero_iff]
  nlinarith [norm_sq_le_sum_norm_sq3 y, norm_nonneg y]

theorem cont_diff_cutoff_exp {P : ComplexVec n → ℂ} (hP : ContDiffOn ℝ ∞ P (ball 0 1)) : ContDiff ℝ ∞ (cutoffExpHalf P) := by
  refine contDiff_iff_contDiffAt.2 fun y => ?_
  by_cases hy : normSq2 y < 1
  · have hPy : ContDiffAt ℝ ∞ P y := hP.contDiffAt (isOpen_ball.mem_nhds (mem_unit_ball_of_sq_norm_lt_one hy))
    exact (ofRealCLM.contDiff.comp cont_diff_cutoff).contDiffAt.mul
      ((contDiffAt_const.mul hPy).cexp)
  · exact contDiffAt_const.congr_of_eventuallyEq (cutoff_exp_eventually_zero P (by linarith))

theorem norm_basis_vector_le_one (j : Fin n) : ‖restrictToVar j‖ ≤ 1 := by
  refine (pi_norm_le_iff_of_nonneg zero_le_one).2 fun i => ?_
  by_cases h : i = j
  · subst h; simp [restrictToVar]
  · simp [restrictToVar, h]

theorem norm_exp_half_sq (z : ℂ) : ‖cexp (1 / 2 * z)‖ ^ 2 = Real.exp z.re := by
  rw [Complex.norm_exp, sq, ← Real.exp_add]
  congr 1
  simp
  ring

theorem norm_dbar_cutoff_exp_le {P : ComplexVec n → ℂ} (hP : ContDiffOn ℝ ∞ P (ball 0 1)) {y : ComplexVec n}
    (hy : y ∈ ball (0 : ComplexVec n) 1) (u : ComplexVec n) :
    ‖wirtingerDbar (cutoffExpHalf P) y u‖ ≤ ‖cexp (1 / 2 * P y)‖ * (‖wirtingerDbar P y u‖ / 2 + ‖fderiv ℝ smoothCutoff y‖ * ‖u‖) := by
  have hNatDegEq : HasFDerivAt P (fderiv ℝ P y) y :=
    ((hP.contDiffAt (isOpen_ball.mem_nhds hy)).differentiableAt (by simp)).hasFDerivAt
  have hχ : HasFDerivAt (fun z => (smoothCutoff z : ℂ)) (ofRealCLM.comp (fderiv ℝ smoothCutoff y)) y :=
    ofRealCLM.hasFDerivAt.comp y ((cont_diff_cutoff.differentiable (by simp)) y).hasFDerivAt
  have hE := (hNatDegEq.const_mul (1 / 2 : ℂ)).cexp
  have hg : HasFDerivAt (fun z => (smoothCutoff z : ℂ) * cexp (1 / 2 * P z)) _ y := hχ.mul hE
  set D := fderiv ℝ smoothCutoff y
  have key : wirtingerDbar (cutoffExpHalf P) y u = cexp (1 / 2 * P y) * ((smoothCutoff y : ℂ) / 2 * wirtingerDbar P y u +
      (((D u : ℝ) : ℂ) + I * ((D (I • u) : ℝ) : ℂ)) / 2) := by
    unfold wirtingerDbar
    rw [show cutoffExpHalf P = fun z => (smoothCutoff z : ℂ) * cexp (1 / 2 * P z) from rfl, hg.fderiv]
    simp only [ContinuousLinearMap.add_apply, ContinuousLinearMap.smul_apply, ContinuousLinearMap.comp_apply,
      ofRealCLM_apply, smul_eq_mul]
    ring
  rw [key, norm_mul]
  gcongr
  have h1 : ‖(smoothCutoff y : ℂ) / 2 * wirtingerDbar P y u‖ ≤ ‖wirtingerDbar P y u‖ / 2 := by
    rw [norm_mul, norm_div, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (cutoff_mem_unit_interval y).1]
    have := (cutoff_mem_unit_interval y).2
    have := norm_nonneg (wirtingerDbar P y u)
    simp only [RCLike.norm_ofNat]
    nlinarith
  have ha : ‖((D u : ℝ) : ℂ)‖ ≤ ‖D‖ * ‖u‖ := by
    rw [Complex.norm_real]; exact D.le_opNorm u
  have hb : ‖((D (I • u) : ℝ) : ℂ)‖ ≤ ‖D‖ * ‖u‖ := by
    rw [Complex.norm_real]
    calc ‖D (I • u)‖ ≤ ‖D‖ * ‖I • u‖ := D.le_opNorm _
      _ = ‖D‖ * ‖u‖ := by rw [norm_smul, Complex.norm_I, one_mul]
  have h2 : ‖(((D u : ℝ) : ℂ) + I * ((D (I • u) : ℝ) : ℂ)) / 2‖ ≤ ‖D‖ * ‖u‖ := by
    rw [norm_div]
    simp only [RCLike.norm_ofNat]
    have := norm_add_le ((D u : ℝ) : ℂ) (I * ((D (I • u) : ℝ) : ℂ))
    rw [norm_mul, Complex.norm_I, one_mul] at this
    linarith
  exact (norm_add_le _ _).trans (add_le_add h1 h2)

theorem cutoff_exp_weighted_bounds {P : ComplexVec n → ℂ} {v : ComplexVec n → ℝ} {c K : ℝ} (hP : ContDiffOn ℝ ∞ P (ball 0 1))
    (hc : 0 ≤ c) (hK0 : 0 ≤ K) (hK : ∀ y, ‖fderiv ℝ (smoothCutoff : ComplexVec n → ℝ) y‖ ≤ K)
    (hApprox55 : ∀ y ∈ ball (0 : ComplexVec n) 1, |(P y).re - v y| ≤ c * ‖y‖ ^ 2 ∧ ∀ u, ‖wirtingerDbar P y u‖ ≤ c * ‖y‖ * ‖u‖) :
    (∀ y j, ‖wirtingerDbar (cutoffExpHalf P) y (restrictToVar j)‖ ^ 2 * Real.exp (-v y) ≤ radialDbarBound (Real.exp c * (c / 2 + K) ^ 2) y) ∧
    (∀ y, ‖cutoffExpHalf P y‖ ^ 2 * Real.exp (-v y) ≤ Real.exp c) ∧ (∀ y, 1 / 4 ≤ normSq2 y → cutoffExpHalf P y = 0) ∧
    ‖cutoffExpHalf P 0‖ ^ 2 * Real.exp (-v 0) = 1 := by
  have hE : ∀ y ∈ ball (0 : ComplexVec n) 1, ‖cexp (1 / 2 * P y)‖ ^ 2 * Real.exp (-v y) ≤ Real.exp (c * ‖y‖ ^ 2) := by
    intro y hy
    rw [norm_exp_half_sq, ← Real.exp_add]
    exact Real.exp_le_exp.2 (by linarith [(abs_le.1 (hApprox55 y hy).1).2])
  have hy1 : ∀ y ∈ ball (0 : ComplexVec n) 1, ‖y‖ ^ 2 ≤ 1 := fun y hy => by
    have := mem_ball_zero_iff.1 hy
    nlinarith [norm_nonneg y]
  refine ⟨fun y j => ?_, fun y => ?_, fun y hy => by simp [cutoffExpHalf, cutoff_eq_zero_of_le_sum_norm_sq hy], ?_⟩
  · by_cases h1 : normSq2 y < 1
    · have hy := mem_unit_ball_of_sq_norm_lt_one h1
      have hd := norm_dbar_cutoff_exp_le hP hy (restrictToVar j)
      have hdP := (hApprox55 y hy).2 (restrictToVar j)
      have hax := norm_basis_vector_le_one j
      have hny := norm_nonneg y
      have hDiffAux2 : ‖wirtingerDbar P y (restrictToVar j)‖ / 2 + ‖fderiv ℝ smoothCutoff y‖ * ‖restrictToVar j‖ ≤ c * ‖y‖ / 2 + ‖fderiv ℝ smoothCutoff y‖ := by
        have := norm_nonneg (fderiv ℝ (smoothCutoff : ComplexVec n → ℝ) y)
        have : c * ‖y‖ * ‖restrictToVar j‖ ≤ c * ‖y‖ := mul_le_of_le_one_right (by positivity) hax
        nlinarith [norm_nonneg (restrictToVar j)]
      have hsq : ‖wirtingerDbar (cutoffExpHalf P) y (restrictToVar j)‖ ^ 2 ≤
          ‖cexp (1 / 2 * P y)‖ ^ 2 * (c * ‖y‖ / 2 + ‖fderiv ℝ smoothCutoff y‖) ^ 2 := by
        rw [← mul_pow]
        exact pow_le_pow_left₀ (norm_nonneg _) (hd.trans (mul_le_mul_of_nonneg_left hDiffAux2 (norm_nonneg _))) 2
      have hExp : Real.exp (c * ‖y‖ ^ 2) ≤ Real.exp c := Real.exp_le_exp.2 (by nlinarith [hy1 y hy])
      have hMainBound : ‖wirtingerDbar (cutoffExpHalf P) y (restrictToVar j)‖ ^ 2 * Real.exp (-v y) ≤
          Real.exp c * (c * ‖y‖ / 2 + ‖fderiv ℝ smoothCutoff y‖) ^ 2 := by
        calc ‖wirtingerDbar (cutoffExpHalf P) y (restrictToVar j)‖ ^ 2 * Real.exp (-v y)
            ≤ ‖cexp (1 / 2 * P y)‖ ^ 2 * (c * ‖y‖ / 2 + ‖fderiv ℝ smoothCutoff y‖) ^ 2 * Real.exp (-v y) :=
              mul_le_mul_of_nonneg_right hsq (Real.exp_pos _).le
          _ = (‖cexp (1 / 2 * P y)‖ ^ 2 * Real.exp (-v y)) * (c * ‖y‖ / 2 + ‖fderiv ℝ smoothCutoff y‖) ^ 2 := by ring
          _ ≤ Real.exp c * (c * ‖y‖ / 2 + ‖fderiv ℝ smoothCutoff y‖) ^ 2 :=
              mul_le_mul_of_nonneg_right ((hE y hy).trans hExp) (sq_nonneg _)
      by_cases h2 : normSq2 y < 1 / 16
      · simp only [radialDbarBound, h2, ↓reduceIte]
        rw [fderiv_cutoff_eq_zero_near_origin h2, norm_zero, add_zero] at hMainBound
        refine hMainBound.trans ?_
        have hn := norm_sq_le_sum_norm_sq3 y
        have : (c * ‖y‖ / 2) ^ 2 ≤ (c / 2 + K) ^ 2 * normSq2 y := by
          have : (c * ‖y‖ / 2) ^ 2 = (c / 2) ^ 2 * ‖y‖ ^ 2 := by ring
          rw [this]
          exact mul_le_mul (pow_le_pow_left₀ (by positivity) (by linarith) 2) hn (by positivity) (by positivity)
        calc Real.exp c * (c * ‖y‖ / 2) ^ 2 ≤ Real.exp c * ((c / 2 + K) ^ 2 * normSq2 y) := by gcongr
          _ = Real.exp c * (c / 2 + K) ^ 2 * normSq2 y := by ring
      · simp only [radialDbarBound, h2, h1, ↓reduceIte]
        refine hMainBound.trans ?_
        have hy' : ‖y‖ ≤ 1 := (mem_ball_zero_iff.1 hy).le
        have : c * ‖y‖ / 2 + ‖fderiv ℝ smoothCutoff y‖ ≤ c / 2 + K := by
          have := hK y
          nlinarith
        gcongr
    · have h2 : ¬ normSq2 y < 1 / 16 := fun h => h1 (h.trans (by norm_num))
      have hz : fderiv ℝ (cutoffExpHalf P) y = 0 := by
        rw [(cutoff_exp_eventually_zero P (by linarith : (1 : ℝ) / 4 < normSq2 y)).fderiv_eq, fderiv_const_apply]
      simp only [radialDbarBound, h1, h2, ↓reduceIte, wirtingerDbar, hz]
      simp
  · by_cases h1 : normSq2 y < 1
    · have hy := mem_unit_ball_of_sq_norm_lt_one h1
      have : ‖cutoffExpHalf P y‖ ^ 2 ≤ ‖cexp (1 / 2 * P y)‖ ^ 2 := by
        rw [cutoffExpHalf, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (cutoff_mem_unit_interval y).1]
        have := (cutoff_mem_unit_interval y)
        rw [mul_pow]
        exact mul_le_of_le_one_left (by positivity) (by nlinarith)
      calc ‖cutoffExpHalf P y‖ ^ 2 * Real.exp (-v y) ≤ ‖cexp (1 / 2 * P y)‖ ^ 2 * Real.exp (-v y) :=
            mul_le_mul_of_nonneg_right this (Real.exp_pos _).le
        _ ≤ Real.exp (c * ‖y‖ ^ 2) := hE y hy
        _ ≤ Real.exp c := Real.exp_le_exp.2 (by nlinarith [hy1 y hy])
    · rw [show cutoffExpHalf P y = 0 by simp [cutoffExpHalf, cutoff_eq_zero_of_le_sum_norm_sq (by linarith : (1 : ℝ) / 4 ≤ normSq2 y)]]
      simp [Real.exp_nonneg]
  · have h0 : normSq2 (0 : ComplexVec n) = 0 := by simp [normSq2]
    have hc0 := cutoff_eq_one_of_sum_norm_sq_lt (n := n) (y :=           0) (by rw [h0]; norm_num)
    have hTailBound : (P 0).re = v 0 := by
      have := (hApprox55 0 (mem_ball_self one_pos)).1
      simp only [norm_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, mul_zero] at this
      linarith [abs_nonneg ((P 0).re - v 0),     abs_le.1 this]
    rw [cutoffExpHalf, hc0, Complex.ofReal_one, one_mul, norm_exp_half_sq, hTailBound, ← Real.exp_add, add_neg_cancel,
      Real.exp_zero]

end ArithmeticCore.Hyperbolic2.Subharmonic.CombinedIntermediateConditionStep.CutoffExponential
