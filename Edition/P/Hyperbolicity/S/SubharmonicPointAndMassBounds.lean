/- Reading edition
Combines circle mean estimates and logarithmic integral identities to bound the negative
of a nonpositive subharmonic function and its Levi mass using its value at zero.
-/

import P.Hyperbolicity.A.AnalyticImplicationsForPeriodWeights
import P.Hyperbolicity.C.CircleMeanExcessByLeviIntegral
import P.Hyperbolicity.D.DiskIntegralByCircleAverages

noncomputable section

open MeasureTheory Metric Set Filter Topology Complex
open scoped ENNReal

namespace ArithmeticCore.Hyperbolic2.Hypotheses3.RightBaseConditionStep.SubharmonicDiskBounds

open ArithmeticCore.Hyperbolic2 ArithmeticCore.Hyperbolic2.Hypotheses3.RightBaseConditionStep.CircleMeanExcess
  ArithmeticCore.Hyperbolic2.Hypotheses3.RightBaseConditionStep.DiskCircleAverages

private lemma circleAverage_neg (f : ℂ → ℝ) (c : ℂ) (R : ℝ) :
    Real.circleAverage (fun z => -f z) c R = -Real.circleAverage f c R := by
  simp [Real.circleAverage_def, intervalIntegral.integral_neg]

private lemma lintegral_ball_translate (g : ℂ → ℝ≥0∞) (a : ℂ) (r : ℝ) :
    ∫⁻ z in ball (0 : ℂ) r, g (a + z) = ∫⁻ w in ball a r, g w := by
  have h := (measurePreserving_add_left (volume : Measure ℂ) a).setLIntegral_comp_preimage_emb
    (measurableEmbedding_addLeft a) g (ball a r)
  have hpre : (fun z => a + z) ⁻¹' ball a r = ball 0 r := by
    ext z; simp [dist_eq_norm]
  rw [hpre] at h
  exact h

variable {v : ℂ → ℝ}

private lemma circleAverage_nonpos
    (hWitness : ∀ z ∈ ball (0 : ℂ) (3 / 2), ContDiffAt ℝ 2 v z ∧ 0 ≤ leviForm2 v z 1 ∧ v z ≤ 0)
    {c : ℂ} {r : ℝ} (hr : 0 ≤ r) (hc : closedBall c r ⊆ ball (0 : ℂ) (3 / 2)) :
    Real.circleAverage v c r ≤ 0 := by
  have hSphereBound : sphere c |r| ⊆ ball (0 : ℂ) (3 / 2) := by
    rw [abs_of_nonneg hr]; exact sphere_subset_closedBall.trans hc
  have hint : CircleIntegrable v c r := by
    apply ContinuousOn.circleIntegrable'
    intro z hz
    exact (hWitness z (hSphereBound hz)).1.continuousAt.continuousWithinAt
  exact Real.circleAverage_mono_on_of_le_circle hint fun x hx => (hWitness x (hSphereBound hx)).2.2

private lemma circle_mean_excess_on_subdisk (hL : leviFormCalculus) (hG : diskGreenFormulas)
    (hWitness : ∀ z ∈ ball (0 : ℂ) (3 / 2), ContDiffAt ℝ 2 v z ∧ 0 ≤ leviForm2 v z 1 ∧ v z ≤ 0)
    {c : ℂ} {r : ℝ} (hr : 0 < r) (hc : closedBall c r ⊆ ball (0 : ℂ) (3 / 2)) :
    0 ≤ Real.circleAverage v c r - v c ∧
    ENNReal.ofReal (Real.circleAverage v c r - v c) = ∫⁻ w in ball c r,
      ENNReal.ofReal (Real.log (r / ‖w - c‖)) * ENNReal.ofReal (2 / Real.pi * leviForm2 v w 1) :=
  circle_mean_excess_eq_levi_integral hL hG hr (fun z hz => (hWitness z (hc hz)).1)
    (fun z hz => (hWitness z (hc hz)).2.1)

private lemma circleAverage_neg_le_of_center (hL : leviFormCalculus) (hG : diskGreenFormulas)
    (hWitness : ∀ z ∈ ball (0 : ℂ) (3 / 2), ContDiffAt ℝ 2 v z ∧ 0 ≤ leviForm2 v z 1 ∧ v z ≤ 0) {κ : ℝ}
    (hκ : -κ ≤ v 0) {r : ℝ} (hr0 : 0 ≤ r) (hr : r < 3 / 2) :
    Real.circleAverage (fun w => -v w) 0 r ≤ κ := by
  rcases hr0.eq_or_lt with rfl | hrPos
  · simp only [Real.circleAverage_zero]; linarith
  have hc : closedBall (0 : ℂ) r ⊆ ball (0 : ℂ) (3 / 2) := closedBall_subset_ball hr
  have h := (circle_mean_excess_on_subdisk hL hG hWitness hrPos hc).1
  rw [circleAverage_neg]; linarith

theorem neg_le_center_bound_add_levi_integral (hL : leviFormCalculus) (hG : diskGreenFormulas) {v : ℂ → ℝ} {κ : ℝ}
    (hWitness : ∀ z ∈ ball (0 : ℂ) (3 / 2), ContDiffAt ℝ 2 v z ∧ 0 ≤ leviForm2 v z 1 ∧ v z ≤ 0) (hκ : -κ ≤ v 0)
    {a : ℂ} (ha : a ∈ ball (0 : ℂ) 1) :
    ENNReal.ofReal (-v a) ≤ 25 * ENNReal.ofReal κ + ∫⁻ w in ball a (1 / 4),
      ENNReal.ofReal (Real.log ((1 / 4) / ‖w - a‖)) * ENNReal.ofReal (2 / Real.pi * leviForm2 v w 1) := by
  set Ψ := ∫⁻ w in ball a (1 / 4),
    ENNReal.ofReal (Real.log ((1 / 4) / ‖w - a‖)) * ENNReal.ofReal (2 / Real.pi * leviForm2 v w 1) with hΨ
  have ha' : ‖a‖ < 1 := by simpa using ha
  have hsub : ∀ r : ℝ, r ≤ 1 / 4 → closedBall a r ⊆ ball (0 : ℂ) (3 / 2) := by
    intro r hr w hw
    rw [mem_closedBall, dist_eq_norm] at hw
    rw [mem_ball, dist_zero_right]
    calc ‖w‖ = ‖(w - a) + a‖ := by rw [sub_add_cancel]
      _ ≤ ‖w - a‖ + ‖a‖ := norm_add_le _ _
      _ < 3 / 2 := by linarith
  have hball : ball a (1 / 4) ⊆ ball (0 : ℂ) (5 / 4) := by
    intro w hw
    rw [mem_ball, dist_eq_norm] at hw
    rw [mem_ball, dist_zero_right]
    calc ‖w‖ = ‖(w - a) + a‖ := by rw [sub_add_cancel]
      _ ≤ ‖w - a‖ + ‖a‖ := norm_add_le _ _
      _ < 5 / 4 := by linarith
  have hs0 : ∀ z ∈ ball (0 : ℂ) (3 / 2), 0 ≤ -v z := fun z hz => by linarith [(hWitness z hz).2.2]
  have pathRayCut : ∀ z ∈ ball (0 : ℂ) (1 / 4), ENNReal.ofReal (-v a) ≤
      ENNReal.ofReal (Real.circleAverage (fun w => -v w) a ‖z‖) + Ψ := by
    intro z hz
    have hz' : ‖z‖ < 1 / 4 := by simpa using hz
    rcases (norm_nonneg z).eq_or_lt with h0 | hpos
    · rw [← h0, Real.circleAverage_zero]; exact le_self_add
    obtain ⟨hExcess, hIndexJ⟩ := circle_mean_excess_on_subdisk hL hG hWitness hpos (hsub _ hz'.le)
    have hAvgNonpos : Real.circleAverage v a ‖z‖ ≤ 0 := circleAverage_nonpos hWitness hpos.le (hsub _ hz'.le)
    have heq : -v a = (Real.circleAverage v a ‖z‖ - v a) + (-Real.circleAverage v a ‖z‖) := by ring
    rw [heq, ENNReal.ofReal_add hExcess (by linarith), circleAverage_neg]
    refine (add_comm _ _).le.trans (add_le_add le_rfl ?_)
    rw [hIndexJ]
    calc ∫⁻ w in ball a ‖z‖, ENNReal.ofReal (Real.log (‖z‖ / ‖w - a‖)) *
          ENNReal.ofReal (2 / Real.pi * leviForm2 v w 1)
        ≤ ∫⁻ w in ball a ‖z‖, ENNReal.ofReal (Real.log ((1 / 4) / ‖w - a‖)) *
          ENNReal.ofReal (2 / Real.pi * leviForm2 v w 1) := by
          apply lintegral_mono
          intro w
          refine mul_le_mul_of_nonneg_right ?_ (by positivity)
          apply ENNReal.ofReal_le_ofReal
          rcases (norm_nonneg (w - a)).eq_or_lt with h1 | h1
          · rw [← h1]; simp
          · exact Real.log_le_log (div_pos hpos h1) (div_le_div_of_nonneg_right hz'.le h1.le)
      _ ≤ Ψ := lintegral_mono_set (ball_subset_ball hz'.le)
  have hContinuous3 : ContinuousOn (fun w => -v w) (closedBall a (1 / 4)) := fun w hw =>
    ((hWitness w (hsub _ le_rfl hw)).1.continuousAt.neg).continuousWithinAt
  have hContinuous6 : ContinuousOn (fun w => -v w) (closedBall (0 : ℂ) (5 / 4)) := fun w hw =>
    ((hWitness w (closedBall_subset_ball (by norm_num) hw)).1.continuousAt.neg).continuousWithinAt
  have haBound3 := lintegral_ball_eq_circleAverage hContinuous3
    (fun z hz => hs0 z (hsub _ le_rfl hz))
  have hB0 := lintegral_ball_eq_circleAverage hContinuous6
    (fun z hz => hs0 z (closedBall_subset_ball (by norm_num) hz))
  simp only [zero_add] at haBound3 hB0
  have hV : volume (ball (0 : ℂ) (5 / 4)) = 25 * volume (ball (0 : ℂ) (1 / 4)) := by
    rw [Measure.addHaar_ball_of_pos volume (0 : ℂ) (by norm_num : (0 : ℝ) < 5 / 4),
      Measure.addHaar_ball_of_pos volume (0 : ℂ) (by norm_num : (0 : ℝ) < 1 / 4),
      Complex.finrank_real_complex, ← mul_assoc]
    congr 1
    rw [show ((5 / 4 : ℝ)) ^ 2 = 25 * (1 / 4) ^ 2 by norm_num, ENNReal.ofReal_mul (by norm_num)]
    norm_num
  have key : volume (ball (0 : ℂ) (1 / 4)) * ENNReal.ofReal (-v a) ≤
      volume (ball (0 : ℂ) (1 / 4)) * (25 * ENNReal.ofReal κ + Ψ) := by
    calc volume (ball (0 : ℂ) (1 / 4)) * ENNReal.ofReal (-v a)
        = ∫⁻ _ in ball (0 : ℂ) (1 / 4), ENNReal.ofReal (-v a) := by rw [setLIntegral_const, mul_comm]
      _ ≤ ∫⁻ z in ball (0 : ℂ) (1 / 4),
          (ENNReal.ofReal (Real.circleAverage (fun w => -v w) a ‖z‖) + Ψ) :=
          setLIntegral_mono' measurableSet_ball pathRayCut
      _ = (∫⁻ z in ball (0 : ℂ) (1 / 4), ENNReal.ofReal (Real.circleAverage (fun w => -v w) a ‖z‖)) +
          volume (ball (0 : ℂ) (1 / 4)) * Ψ := by
          rw [lintegral_add_right _ measurable_const, setLIntegral_const, mul_comm]
      _ = (∫⁻ w in ball a (1 / 4), ENNReal.ofReal (-v w)) + volume (ball (0 : ℂ) (1 / 4)) * Ψ := by
          rw [← haBound3, lintegral_ball_translate (fun w => ENNReal.ofReal (-v w)) a (1 / 4)]
      _ ≤ (∫⁻ w in ball (0 : ℂ) (5 / 4), ENNReal.ofReal (-v w)) + volume (ball (0 : ℂ) (1 / 4)) * Ψ := by
          gcongr ?_ + _
          exact lintegral_mono_set hball
      _ = (∫⁻ z in ball (0 : ℂ) (5 / 4), ENNReal.ofReal (Real.circleAverage (fun w => -v w) 0 ‖z‖)) +
          volume (ball (0 : ℂ) (1 / 4)) * Ψ := by rw [hB0]
      _ ≤ (∫⁻ _ in ball (0 : ℂ) (5 / 4), ENNReal.ofReal κ) + volume (ball (0 : ℂ) (1 / 4)) * Ψ := by
          gcongr ?_ + _
          refine setLIntegral_mono' measurableSet_ball fun z hz => ENNReal.ofReal_le_ofReal ?_
          have hz' : ‖z‖ < 5 / 4 := by simpa using hz
          exact circleAverage_neg_le_of_center hL hG hWitness hκ (norm_nonneg z) (by linarith)
      _ = volume (ball (0 : ℂ) (1 / 4)) * (25 * ENNReal.ofReal κ + Ψ) := by
          rw [setLIntegral_const, hV]; ring
  exact (ENNReal.mul_le_mul_iff_right (measure_ball_pos volume _ (by norm_num)).ne'
    measure_ball_lt_top.ne).1 key

theorem levi_mass_le_of_center_bound (hL : leviFormCalculus) (hG : diskGreenFormulas) {v : ℂ → ℝ} {κ : ℝ}
    (hWitness : ∀ z ∈ ball (0 : ℂ) (3 / 2), ContDiffAt ℝ 2 v z ∧ 0 ≤ leviForm2 v z 1 ∧ v z ≤ 0) (hκ : -κ ≤ v 0) :
    ∫⁻ w in ball (0 : ℂ) (5 / 4), ENNReal.ofReal (2 / Real.pi * leviForm2 v w 1) ≤
      ENNReal.ofReal (κ / Real.log (16 / 15)) := by
  have hc : closedBall (0 : ℂ) (4 / 3) ⊆ ball (0 : ℂ) (3 / 2) := closedBall_subset_ball (by norm_num)
  obtain ⟨hExcess, hIndexJ⟩ := circle_mean_excess_on_subdisk hL hG hWitness (by norm_num : (0 : ℝ) < 4 / 3) hc
  have hAvgNonpos := circleAverage_nonpos hWitness (by norm_num : (0 : ℝ) ≤ 4 / 3) hc
  have hlog : 0 < Real.log (16 / 15) := Real.log_pos (by norm_num)
  rw [ENNReal.ofReal_div_of_pos hlog, ENNReal.le_div_iff_mul_le (Or.inl (by simpa using hlog))
    (Or.inl ENNReal.ofReal_ne_top), mul_comm, ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  calc ∫⁻ w in ball (0 : ℂ) (5 / 4), ENNReal.ofReal (Real.log (16 / 15)) *
        ENNReal.ofReal (2 / Real.pi * leviForm2 v w 1)
      ≤ ∫⁻ w in ball (0 : ℂ) (5 / 4), ENNReal.ofReal (Real.log ((4 / 3) / ‖w - 0‖)) *
        ENNReal.ofReal (2 / Real.pi * leviForm2 v w 1) := by
        apply lintegral_mono_ae
        filter_upwards [ae_restrict_mem measurableSet_ball,
          ae_restrict_of_ae (compl_mem_ae_iff.mpr (measure_singleton (0 : ℂ)))] with w hw hw0
        have hw' : ‖w‖ < 5 / 4 := by simpa using hw
        have hwNeZero : 0 < ‖w‖ := norm_pos_iff.mpr (by simpa using hw0)
        refine mul_le_mul_of_nonneg_right ?_ (by positivity)
        apply ENNReal.ofReal_le_ofReal
        rw [sub_zero]
        apply Real.log_le_log (by norm_num)
        rw [le_div_iff₀ hwNeZero]
        linarith
    _ ≤ ∫⁻ w in ball (0 : ℂ) (4 / 3), ENNReal.ofReal (Real.log ((4 / 3) / ‖w - 0‖)) *
        ENNReal.ofReal (2 / Real.pi * leviForm2 v w 1) := lintegral_mono_set (ball_subset_ball (by norm_num))
    _ = ENNReal.ofReal (Real.circleAverage v 0 (4 / 3) - v 0) := hIndexJ.symm
    _ ≤ ENNReal.ofReal κ := ENNReal.ofReal_le_ofReal (by linarith)

end ArithmeticCore.Hyperbolic2.Hypotheses3.RightBaseConditionStep.SubharmonicDiskBounds
