/- Reading edition
Uses a complex gradient whose antiholomorphic derivative is twice the Levi form, plus
boundary sign analysis, to show the Levi form integral over the disc is monotone under
boundary-matching domination.
-/

import P.Hyperbolicity.A.AnalyticImplicationsForPeriodWeights

noncomputable section

open MeasureTheory Metric Set Filter Topology Complex
open scoped ContDiff

namespace ArithmeticCore.Hyperbolic2.LeviIntegralComparison

private def complexGradient (D : ℂ → ℝ) (z : ℂ) : ℂ := (fderiv ℝ D z 1 : ℂ) - I * (fderiv ℝ D z I : ℂ)

private theorem contDiffAt_fderiv_of_contDiffAt_two {D : ℂ → ℝ} {z : ℂ} (hD : ContDiffAt ℝ 2 D z) :
    ContDiffAt ℝ 1 (fderiv ℝ D) z :=
  hD.fderiv_right (by norm_num)

private theorem contDiffAt_complexGradient {D : ℂ → ℝ} {z : ℂ} (hD : ContDiffAt ℝ 2 D z) : ContDiffAt ℝ 1 (complexGradient D) z := by
  have h1 := contDiffAt_fderiv_of_contDiffAt_two hD
  have ha : ContDiffAt ℝ 1 (fun w => (fderiv ℝ D w 1 : ℂ)) z :=
    ofRealCLM.contDiff.contDiffAt.comp z (h1.clm_apply contDiffAt_const)
  have hb : ContDiffAt ℝ 1 (fun w => (fderiv ℝ D w I : ℂ)) z :=
    ofRealCLM.contDiff.contDiffAt.comp z (h1.clm_apply contDiffAt_const)
  exact ha.sub (contDiffAt_const.mul hb)

private theorem hasFDerivAt_fderiv_apply {D : ℂ → ℝ} {z : ℂ} (hD : ContDiffAt ℝ 2 D z) (u : ℂ) :
    HasFDerivAt (fun w => (fderiv ℝ D w u : ℂ))
      (ofRealCLM.comp ((ContinuousLinearMap.apply ℝ ℝ u).comp (fderiv ℝ (fderiv ℝ D) z))) z := by
  have hd : DifferentiableAt ℝ (fderiv ℝ D) z := (contDiffAt_fderiv_of_contDiffAt_two hD).differentiableAt (by norm_num)
  exact ofRealCLM.hasFDerivAt.comp z ((ContinuousLinearMap.apply ℝ ℝ u).hasFDerivAt.comp z hd.hasFDerivAt)

private theorem dbar_complexGradient_eq_leviForm {D : ℂ → ℝ} {z : ℂ} (hD : ContDiffAt ℝ 2 D z) :
    wirtingerDbar (complexGradient D) z 1 = ((2 * leviForm2 D z 1 : ℝ) : ℂ) := by
  have hsymm := hD.isSymmSndFDerivAt (by simp)
  have h := (hasFDerivAt_fderiv_apply hD 1).sub ((hasFDerivAt_fderiv_apply hD I).const_mul I)
  have hg : fderiv ℝ (complexGradient D) z = _ := h.fderiv
  simp only [wirtingerDbar, leviForm2, hg]
  simp
  rw [hsymm I 1]
  linear_combination (-(fderiv ℝ (fderiv ℝ D) z I I : ℂ) / 2) * I_sq

private theorem re_complexGradient_mul_eq_radial {D : ℂ → ℝ} (z : ℂ) : (complexGradient D z * z).re = fderiv ℝ D z z := by
  have hz : z = z.re • (1 : ℂ) + z.im • I := by
    apply Complex.ext <;> simp
  have : fderiv ℝ D z z = z.re * fderiv ℝ D z 1 + z.im * fderiv ℝ D z I := by
    rw [congrArg (fderiv ℝ D z) hz, map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul]
  rw [this, complexGradient]
  simp [Complex.mul_re]
  ring

private theorem radial_deriv_nonpos_at_boundary_min {D : ℂ → ℝ} {z : ℂ} (hD : ContDiffAt ℝ 2 D z) (hz : z ∈ sphere (0 : ℂ) 1)
    (hMin2 : ∀ w ∈ closedBall (0 : ℂ) 1, D z ≤ D w) : fderiv ℝ D z z ≤ 0 := by
  have hzClosed : z ∈ closedBall (0 : ℂ) 1 := sphere_subset_closedBall hz
  have hloc : IsLocalMinOn D (closedBall (0 : ℂ) 1) z := (show IsMinOn D _ z from hMin2).isLocalMinOn
  have hcone : -z ∈ posTangentConeAt (closedBall (0 : ℂ) 1) z := by
    apply mem_posTangentConeAt_of_segment_subset
    exact (convex_closedBall 0 1).segment_subset hzClosed (by simp)
  have hdiff : DifferentiableAt ℝ D z := hD.differentiableAt (by norm_num)
  have := hloc.hasFDerivWithinAt_nonneg hdiff.hasFDerivAt.hasFDerivWithinAt hcone
  rw [map_neg] at this
  linarith

theorem integral_leviForm_nonpos_of_boundary_zero (hG : diskGreenFormulas) {D : ℂ → ℝ} (hD : ∀ z ∈ closedBall (0 : ℂ) 1, ContDiffAt ℝ 2 D z)
    (hpos : ∀ z ∈ ball (0 : ℂ) 1, 0 ≤ D z) (hZeroOnSphere : ∀ z ∈ sphere (0 : ℂ) 1, D z = 0) :
    ∫ z in ball (0 : ℂ) 1, leviForm2 D z 1 ≤ 0 := by
  have hDomain3 := hG.2 (complexGradient D) fun z hz => contDiffAt_complexGradient (hD z hz)
  rw [setIntegral_congr_fun measurableSet_ball
    (fun z hz => dbar_complexGradient_eq_leviForm (hD z (ball_subset_closedBall hz))), integral_complex_ofReal,
    integral_const_mul] at hDomain3
  have hcont : ContinuousOn (fun z => complexGradient D z * z) (sphere (0 : ℂ) 1) := fun z hz =>
    ((contDiffAt_complexGradient (hD z (sphere_subset_closedBall hz))).continuousAt.mul continuousAt_id).continuousWithinAt
  have hint : CircleIntegrable (fun z => complexGradient D z * z) 0 1 := hcont.circleIntegrable zero_le_one
  have hTailBound := congrArg Complex.re hDomain3
  rw [ofReal_re, re_ofReal_mul, ← reCLM_apply, ← reCLM.circleAverage_comp_comm hint] at hTailBound
  suffices h : Real.pi * Real.circleAverage (reCLM ∘ fun z => complexGradient D z * z) 0 1 ≤ 0 by linarith
  apply mul_nonpos_of_nonneg_of_nonpos Real.pi_pos.le
  apply Real.circleAverage_mono_on_of_le_circle
  · exact (reCLM.continuous.comp_continuousOn hcont).circleIntegrable zero_le_one
  · intro z hz
    rw [abs_one] at hz
    have hMin2 : ∀ w ∈ closedBall (0 : ℂ) 1, D z ≤ D w := by
      intro w hw
      rw [hZeroOnSphere z hz]
      rcases (mem_closedBall.1 hw).lt_or_eq with h | h
      · exact hpos w (mem_ball.2 h)
      · exact (hZeroOnSphere w (mem_sphere.2 h)).ge
    have := radial_deriv_nonpos_at_boundary_min (hD z (sphere_subset_closedBall hz)) hz hMin2
    simp only [Function.comp_apply, reCLM_apply, re_complexGradient_mul_eq_radial]
    linarith

private theorem levi_form_sub_one {u w : ℂ → ℝ} {z : ℂ} (hu : ContDiffAt ℝ 2 u z) (hw : ContDiffAt ℝ 2 w z) :
    leviForm2 (fun x => u x - w x) z 1 = leviForm2 u z 1 - leviForm2 w z 1 := by
  have hRealization : fderiv ℝ (fun x => u x - w x) =ᶠ[𝓝 z] fderiv ℝ u - fderiv ℝ w := by
    filter_upwards [hu.eventually (by simp), hw.eventually (by simp)] with x hUDiff hwx
    exact fderiv_sub (hUDiff.differentiableAt (by norm_num)) (hwx.differentiableAt (by norm_num))
  have hdu : DifferentiableAt ℝ (fderiv ℝ u) z := (contDiffAt_fderiv_of_contDiffAt_two hu).differentiableAt (by norm_num)
  have hdAux : DifferentiableAt ℝ (fderiv ℝ w) z := (contDiffAt_fderiv_of_contDiffAt_two hw).differentiableAt (by norm_num)
  unfold leviForm2
  rw [hRealization.fderiv_eq, fderiv_sub hdu hdAux]
  simp only [sub_apply]
  ring

private theorem integrable_on_levi_form_one {u : ℂ → ℝ} (hu : ∀ z ∈ closedBall (0 : ℂ) 1, ContDiffAt ℝ 2 u z) :
    IntegrableOn (fun z => leviForm2 u z 1) (ball (0 : ℂ) 1) := by
  refine (ContinuousOn.integrableOn_compact (isCompact_closedBall 0 1) ?_).mono_set ball_subset_closedBall
  intro z hz
  have h2 : ContinuousAt (fderiv ℝ (fderiv ℝ u)) z :=
    ((contDiffAt_fderiv_of_contDiffAt_two (hu z hz)).fderiv_right (m := 0) (by norm_num)).continuousAt
  have : ContinuousAt (fun x => leviForm2 u x 1) z := by
    unfold leviForm2
    exact (((h2.clm_apply continuousAt_const).clm_apply continuousAt_const).add
      ((h2.clm_apply continuousAt_const).clm_apply continuousAt_const)).div_const 4
  exact this.continuousWithinAt

theorem integral_leviForm_le_of_boundary_eq (hG : diskGreenFormulas) {u w : ℂ → ℝ} (hu : ∀ z ∈ closedBall (0 : ℂ) 1, ContDiffAt ℝ 2 u z)
    (hw : ∀ z ∈ closedBall (0 : ℂ) 1, ContDiffAt ℝ 2 w z) (hle : ∀ z ∈ ball (0 : ℂ) 1, w z ≤ u z)
    (heq : ∀ z ∈ sphere (0 : ℂ) 1, u z = w z) :
    ∫ z in ball (0 : ℂ) 1, leviForm2 u z 1 ≤ ∫ z in ball (0 : ℂ) 1, leviForm2 w z 1 := by
  have h := integral_leviForm_nonpos_of_boundary_zero hG (D := fun x => u x - w x) (fun z hz => (hu z hz).sub (hw z hz))
    (fun z hz => sub_nonneg.2 (hle z hz)) (fun z hz => sub_eq_zero.2 (heq z hz))
  rw [setIntegral_congr_fun measurableSet_ball
    (fun z hz => levi_form_sub_one (hu z (ball_subset_closedBall hz)) (hw z (ball_subset_closedBall hz))),
    integral_sub (integrable_on_levi_form_one hu) (integrable_on_levi_form_one hw)] at h
  linarith

end ArithmeticCore.Hyperbolic2.LeviIntegralComparison
