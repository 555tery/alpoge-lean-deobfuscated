/- Reading edition
Derives the Wirtinger formulas for complex differentiable functions and uses boundary
cancellation to compare derivative energies on the unit disk under the assumed integration
identities.
-/

import P.Hyperbolicity.A.AnalyticImplicationsForPeriodWeights

noncomputable section

open MeasureTheory Metric Set Filter Topology Complex

namespace ArithmeticCore.Hyperbolic2.JointInitialConditionStep.BoundaryEnergyEstimate

open ArithmeticCore.Hyperbolic2

variable {f g : ℂ → ℂ} {z : ℂ}

private lemma wirtingerConj_apply_one (f : ℂ → ℂ) (z : ℂ) : wirtingerDbar f z 1 = (fderiv ℝ f z 1 + I * fderiv ℝ f z I) / 2 := by
  simp [wirtingerDbar]

private lemma wirtinger_apply_one (f : ℂ → ℂ) (z : ℂ) : exists_conjugating f z 1 = (fderiv ℝ f z 1 - I * fderiv ℝ f z I) / 2 := by
  simp [exists_conjugating]

private lemma dbar_eq_of_has_fderiv {L : ℂ →L[ℝ] ℂ} (h : HasFDerivAt f L z) : wirtingerDbar f z 1 = (L 1 + I * L I) / 2 := by
  rw [wirtingerConj_apply_one, h.fderiv]

private lemma dz_eq_of_has_fderiv {L : ℂ →L[ℝ] ℂ} (h : HasFDerivAt f L z) : exists_conjugating f z 1 = (L 1 - I * L I) / 2 := by
  rw [wirtinger_apply_one, h.fderiv]

private lemma dbar_mul (hf : DifferentiableAt ℝ f z) (hg : DifferentiableAt ℝ g z) :
    wirtingerDbar (fun t => f t * g t) z 1 = wirtingerDbar f z 1 * g z + f z * wirtingerDbar g z 1 := by
  rw [dbar_eq_of_has_fderiv (f := fun t => f t * g t) (hf.hasFDerivAt.mul hg.hasFDerivAt), wirtingerConj_apply_one, wirtingerConj_apply_one]
  simp only [add_apply, smul_apply, smul_eq_mul]
  ring

private lemma dbar_sub (hf : DifferentiableAt ℝ f z) (hg : DifferentiableAt ℝ g z) :
    wirtingerDbar (fun t => f t - g t) z 1 = wirtingerDbar f z 1 - wirtingerDbar g z 1 := by
  rw [dbar_eq_of_has_fderiv (f := fun t => f t - g t) (hf.hasFDerivAt.sub hg.hasFDerivAt), wirtingerConj_apply_one, wirtingerConj_apply_one]
  simp only [sub_apply]
  ring

private lemma dz_sub (hf : DifferentiableAt ℝ f z) (hg : DifferentiableAt ℝ g z) :
    exists_conjugating (fun t => f t - g t) z 1 = exists_conjugating f z 1 - exists_conjugating g z 1 := by
  rw [dz_eq_of_has_fderiv (f := fun t => f t - g t) (hf.hasFDerivAt.sub hg.hasFDerivAt), wirtinger_apply_one, wirtinger_apply_one]
  simp only [sub_apply]
  ring

private lemma dbar_conj (f : ℂ → ℂ) (z : ℂ) : wirtingerDbar (fun t => star (f t)) z 1 = star (exists_conjugating f z 1) := by
  simp only [wirtingerConj_apply_one, wirtinger_apply_one, fderiv_star]
  simp

private lemma dz_conj (f : ℂ → ℂ) (z : ℂ) : exists_conjugating (fun t => star (f t)) z 1 = star (wirtingerDbar f z 1) := by
  simp only [wirtingerConj_apply_one, wirtinger_apply_one, fderiv_star]
  simp
  ring

private lemma real_fderiv_eq_mul_deriv2 (h : DifferentiableAt ℂ f z) (v : ℂ) : fderiv ℝ f z v = v * deriv f z := by
  rw [(h.hasDerivAt.hasFDerivAt.restrictScalars ℝ).fderiv]
  simp

private lemma I_mul_I_mul (c : ℂ) : I * (I * c) = -c := by
  rw [← mul_assoc, I_mul_I]; ring

private lemma dbar_eq_zero_of_complex_diff2 (h : DifferentiableAt ℂ f z) : wirtingerDbar f z 1 = 0 := by
  rw [wirtingerConj_apply_one, real_fderiv_eq_mul_deriv2 h, real_fderiv_eq_mul_deriv2 h, I_mul_I_mul]
  ring

private lemma dz_eq_deriv_of_complex_diff2 (h : DifferentiableAt ℂ f z) : exists_conjugating f z 1 = deriv f z := by
  rw [wirtinger_apply_one, real_fderiv_eq_mul_deriv2 h, real_fderiv_eq_mul_deriv2 h, I_mul_I_mul]
  ring

private lemma contDiffAt_dbar_of_contDiffAt_two (h : ContDiffAt ℝ 2 f z) : ContDiffAt ℝ 1 (fun t => wirtingerDbar f t 1) z := by
  have hc : ContDiffAt ℝ 1 (fderiv ℝ f) z := h.fderiv_right (m := 1) (by norm_num)
  simp only [wirtingerDbar]
  exact ((hc.clm_apply contDiffAt_const).add (contDiffAt_const.mul (hc.clm_apply contDiffAt_const))).div_const 2

private lemma contDiffAt_wirtinger (h : ContDiffAt ℝ 2 f z) : ContDiffAt ℝ 1 (fun t => exists_conjugating f t 1) z := by
  have hc : ContDiffAt ℝ 1 (fderiv ℝ f) z := h.fderiv_right (m := 1) (by norm_num)
  simp only [exists_conjugating]
  exact ((hc.clm_apply contDiffAt_const).sub (contDiffAt_const.mul (hc.clm_apply contDiffAt_const))).div_const 2

private lemma continuousAt_wirtingerConj (h : ContDiffAt ℝ 1 f z) : ContinuousAt (fun t => wirtingerDbar f t 1) z := by
  have hc : ContinuousAt (fderiv ℝ f) z := (h.fderiv_right (m := 0) (by norm_num)).continuousAt
  simp only [wirtingerDbar]
  exact ((hc.clm_apply continuousAt_const).add (continuousAt_const.mul (hc.clm_apply continuousAt_const))).div_const 2

private lemma continuousAt_wirtinger (h : ContDiffAt ℝ 1 f z) : ContinuousAt (fun t => exists_conjugating f t 1) z := by
  have hc : ContinuousAt (fderiv ℝ f) z := (h.fderiv_right (m := 0) (by norm_num)).continuousAt
  simp only [exists_conjugating]
  exact ((hc.clm_apply continuousAt_const).sub (continuousAt_const.mul (hc.clm_apply continuousAt_const))).div_const 2

private lemma contDiffAt_star3 {n : WithTop ℕ∞} (h : ContDiffAt ℝ n f z) : ContDiffAt ℝ n (fun t => star (f t)) z :=
  ((starL' ℝ : ℂ ≃L[ℝ] ℂ) : ℂ →L[ℝ] ℂ).contDiff.contDiffAt.comp z h

private lemma dbar_dz_eq_dz_dbar (h : ContDiffAt ℝ 2 f z) :
    wirtingerDbar (fun t => exists_conjugating f t 1) z 1 = exists_conjugating (fun t => wirtingerDbar f t 1) z 1 := by
  have hd : DifferentiableAt ℝ (fderiv ℝ f) z :=
    (h.fderiv_right (m := 1) (by norm_num)).differentiableAt (by norm_num)
  have hs : IsSymmSndFDerivAt ℝ f z := h.isSymmSndFDerivAt (by simp)
  have key : ∀ u, HasFDerivAt (fun t => fderiv ℝ f t u) ((fderiv ℝ (fderiv ℝ f) z).flip u) z := fun u => by
    simpa using hd.hasFDerivAt.clm_apply (hasFDerivAt_const u z)
  have e1 : (fun t => exists_conjugating f t 1) = fun t => (1 / 2 : ℂ) * (fderiv ℝ f t 1 - I * fderiv ℝ f t I) := by
    funext t; rw [wirtinger_apply_one]; ring
  have e2 : (fun t => wirtingerDbar f t 1) = fun t => (1 / 2 : ℂ) * (fderiv ℝ f t 1 + I * fderiv ℝ f t I) := by
    funext t; rw [wirtingerConj_apply_one]; ring
  rw [e1, e2, dbar_eq_of_has_fderiv (f := fun t => (1 / 2 : ℂ) * (fderiv ℝ f t 1 - I * fderiv ℝ f t I))
      (((key 1).sub ((key I).const_mul I)).const_mul (1 / 2 : ℂ)),
    dz_eq_of_has_fderiv (f := fun t => (1 / 2 : ℂ) * (fderiv ℝ f t 1 + I * fderiv ℝ f t I))
      (((key 1).add ((key I).const_mul I)).const_mul (1 / 2 : ℂ))]
  simp only [smul_apply, sub_apply, add_apply,
    ContinuousLinearMap.flip_apply, smul_eq_mul]
  rw [hs I 1]
  ring

private lemma circle_average_eq_zero_of_boundary {h : ℂ → ℂ} (hh : ∀ z ∈ sphere (0 : ℂ) 1, h z = 0) :
    Real.circleAverage h 0 1 = 0 := by
  have : ∀ θ, h (circleMap 0 1 θ) = 0 := fun θ => hh _ (by simp)
  simp [Real.circleAverage, this]

private lemma integrableOn_ball_of_continuousAt {E : Type} [NormedAddCommGroup E] {h : ℂ → E}
    (hc : ∀ z ∈ closedBall (0 : ℂ) 1, ContinuousAt h z) : IntegrableOn h (ball 0 1) :=
  (ContinuousOn.integrableOn_compact (isCompact_closedBall 0 1)
    (fun z hz => (hc z hz).continuousWithinAt)).mono_set ball_subset_closedBall

private lemma norm_sq_le_conj_shift_correction (u v c m ω : ℂ) :
    ‖u‖ ^ 2 ≤ ‖v + star c‖ ^ 2 +
      ((m * star ω + u * star u) - (v * star v + ω * star m) - v * (2 * c)).re := by
  simp only [Complex.sq_norm, Complex.normSq_apply, Complex.add_re, Complex.add_im, Complex.sub_re,
    Complex.mul_re, Complex.mul_im, Complex.star_def, Complex.conj_re, Complex.conj_im]
  norm_num
  nlinarith [sq_nonneg c.re, sq_nonneg c.im]

theorem dz_error_energy_le_dbar_energy (hG : diskGreenFormulas) (P a b : ℂ → ℂ)
    (hP : ∀ z ∈ closedBall (0 : ℂ) 1, ContDiffAt ℝ 2 P z)
    (ha : AnalyticOnNhd ℂ a (closedBall 0 1)) (hb : AnalyticOnNhd ℂ b (closedBall 0 1))
    (hBoundary9 : ∀ z ∈ sphere (0 : ℂ) 1, P z = a z + star (b z)) :
    ∫ z in ball (0 : ℂ) 1, ‖exists_conjugating P z 1 - deriv a z‖ ^ 2 ≤ ∫ z in ball (0 : ℂ) 1, ‖wirtingerDbar P z 1‖ ^ 2 := by
  obtain ⟨w, hw⟩ : ∃ w : ℂ → ℂ, w = fun t => P t - a t - star (b t) := ⟨_, rfl⟩
  obtain ⟨G, hG2⟩ : ∃ G : ℂ → ℂ, G = fun t =>
      exists_conjugating w t 1 * star (w t) - w t * star (wirtingerDbar w t 1) - w t * (2 * deriv b t) := ⟨_, rfl⟩
  have haAux6 : ∀ z ∈ closedBall (0 : ℂ) 1, ContDiffAt ℝ 2 a z := fun z hz =>
    ((ha z hz).contDiffAt).restrict_scalars ℝ
  have hb2 : ∀ z ∈ closedBall (0 : ℂ) 1, ContDiffAt ℝ 2 b z := fun z hz =>
    ((hb z hz).contDiffAt).restrict_scalars ℝ
  have hWeightAux4 : ∀ z ∈ closedBall (0 : ℂ) 1, ContDiffAt ℝ 2 w z := fun z hz => by
    rw [hw]; exact ((hP z hz).sub (haAux6 z hz)).sub (contDiffAt_star3 (hb2 z hz))
  have hb' : ∀ z ∈ closedBall (0 : ℂ) 1, AnalyticAt ℂ (fun t => 2 * deriv b t) z := fun z hz =>
    analyticAt_const.mul (hb z hz).deriv
  have hDistLe5 : ∀ z ∈ closedBall (0 : ℂ) 1, ContDiffAt ℝ 1 (fun t => 2 * deriv b t) z := fun z hz =>
    ((hb' z hz).contDiffAt).restrict_scalars ℝ
  have hGOne : ∀ z ∈ closedBall (0 : ℂ) 1, ContDiffAt ℝ 1 G z := fun z hz => by
    have h1 := contDiffAt_wirtinger (hWeightAux4 z hz)
    have h2 := contDiffAt_dbar_of_contDiffAt_two (hWeightAux4 z hz)
    have h3 : ContDiffAt ℝ 1 w z := (hWeightAux4 z hz).of_le (by norm_num)
    rw [hG2]
    exact ((h1.mul (contDiffAt_star3 h3)).sub (h3.mul (contDiffAt_star3 h2))).sub (h3.mul (hDistLe5 z hz))
  have key : ∀ z ∈ ball (0 : ℂ) 1, ‖exists_conjugating P z 1 - deriv a z‖ ^ 2 ≤ ‖wirtingerDbar P z 1‖ ^ 2 + (wirtingerDbar G z 1).re := by
    intro z hz'
    have hz := ball_subset_closedBall hz'
    have hCofWeight : DifferentiableAt ℝ P z := (hP z hz).differentiableAt (by norm_num)
    have hDA2 : DifferentiableAt ℂ a z := (ha z hz).differentiableAt
    have hDistBound5 : DifferentiableAt ℂ b z := (hb z hz).differentiableAt
    have hDiffA : DifferentiableAt ℝ a z := hDA2.restrictScalars ℝ
    have hDiffStarB : DifferentiableAt ℝ (fun t => star (b t)) z :=
      (contDiffAt_star3 (hb2 z hz)).differentiableAt (by norm_num)
    have hErrorLe : DifferentiableAt ℝ w z := (hWeightAux4 z hz).differentiableAt (by norm_num)
    have D1 : DifferentiableAt ℝ (fun t => exists_conjugating w t 1) z :=
      (contDiffAt_wirtinger (hWeightAux4 z hz)).differentiableAt (by norm_num)
    have hDiffStarW : DifferentiableAt ℝ (fun t => star (w t)) z :=
      (contDiffAt_star3 (hWeightAux4 z hz)).differentiableAt (by norm_num)
    have hDiffStarWOne : DifferentiableAt ℝ (fun t => star (wirtingerDbar w t 1)) z :=
      (contDiffAt_star3 (contDiffAt_dbar_of_contDiffAt_two (hWeightAux4 z hz))).differentiableAt (by norm_num)
    have hDiffDerivC : DifferentiableAt ℂ (fun t => 2 * deriv b t) z := (hb' z hz).differentiableAt
    have hDiffDerivR : DifferentiableAt ℝ (fun t => 2 * deriv b t) z := hDiffDerivC.restrictScalars ℝ
    have hPartialW : exists_conjugating w z 1 = exists_conjugating P z 1 - deriv a z := by
      rw [hw, dz_sub (f := fun t => P t - a t) (g := fun t => star (b t)) (hCofWeight.sub hDiffA) hDiffStarB,
        dz_sub hCofWeight hDiffA, dz_eq_deriv_of_complex_diff2 hDA2, dz_conj, dbar_eq_zero_of_complex_diff2 hDistBound5, star_zero, sub_zero]
    have hPartialStar : wirtingerDbar w z 1 = wirtingerDbar P z 1 - star (deriv b z) := by
      rw [hw, dbar_sub (f := fun t => P t - a t) (g := fun t => star (b t)) (hCofWeight.sub hDiffA) hDiffStarB,
        dbar_sub hCofWeight hDiffA, dbar_eq_zero_of_complex_diff2 hDA2, dbar_conj, dz_eq_deriv_of_complex_diff2 hDistBound5, sub_zero]
    have hDLeG : wirtingerDbar G z 1 = (wirtingerDbar (fun t => exists_conjugating w t 1) z 1 * star (w z) + exists_conjugating w z 1 * star (exists_conjugating w z 1)) -
        (wirtingerDbar w z 1 * star (wirtingerDbar w z 1) + w z * star (exists_conjugating (fun t => wirtingerDbar w t 1) z 1)) -
        wirtingerDbar w z 1 * (2 * deriv b z) := by
      rw [hG2, dbar_sub (f := fun t => exists_conjugating w t 1 * star (w t) - w t * star (wirtingerDbar w t 1))
          (g := fun t => w t * (2 * deriv b t)) ((D1.mul hDiffStarW).sub (hErrorLe.mul hDiffStarWOne)) (hErrorLe.mul hDiffDerivR),
        dbar_sub (f := fun t => exists_conjugating w t 1 * star (w t)) (g := fun t => w t * star (wirtingerDbar w t 1))
          (D1.mul hDiffStarW) (hErrorLe.mul hDiffStarWOne),
        dbar_mul D1 hDiffStarW, dbar_mul hErrorLe hDiffStarWOne, dbar_mul hErrorLe hDiffDerivR, dbar_conj, dbar_conj, dbar_eq_zero_of_complex_diff2 hDiffDerivC]
      ring
    rw [dbar_dz_eq_dz_dbar (hWeightAux4 z hz)] at hDLeG
    have hP' : wirtingerDbar P z 1 = wirtingerDbar w z 1 + star (deriv b z) := by rw [hPartialStar]; ring
    rw [hDLeG, ← hPartialW, hP']
    exact norm_sq_le_conj_shift_correction _ _ _ _ _
  have hwAux4 : ∀ z ∈ sphere (0 : ℂ) 1, w z = 0 := fun z hz => by
    rw [hw]; simp [hBoundary9 z hz]
  have hCircleAverage : Real.circleAverage (fun z => G z * z) 0 1 = 0 :=
    circle_average_eq_zero_of_boundary fun z hz => by rw [hG2]; simp [hwAux4 z hz]
  have one_le_I_two : IntegrableOn (fun z => ‖exists_conjugating P z 1 - deriv a z‖ ^ 2) (ball 0 1) := integrableOn_ball_of_continuousAt fun z hz =>
    ((continuousAt_wirtinger ((hP z hz).of_le (by norm_num))).sub (ha z hz).deriv.continuousAt).norm.pow 2
  have alpha_add_three_le_two_pow_I_two : IntegrableOn (fun z => ‖wirtingerDbar P z 1‖ ^ 2) (ball 0 1) := integrableOn_ball_of_continuousAt fun z hz =>
    (continuousAt_wirtingerConj ((hP z hz).of_le (by norm_num))).norm.pow 2
  have one_le_second_constant : IntegrableOn (fun z => wirtingerDbar G z 1) (ball 0 1) := integrableOn_ball_of_continuousAt fun z hz =>
    continuousAt_wirtingerConj (hGOne z hz)
  have scaled_second_constant_le_aux : IntegrableOn (fun z => (wirtingerDbar G z 1).re) (ball 0 1) := integrableOn_ball_of_continuousAt fun z hz =>
    Complex.continuous_re.continuousAt.comp (continuousAt_wirtingerConj (hGOne z hz))
  have hTailBound := integral_re (𝕜 := ℂ) one_le_second_constant
  simp only [RCLike.re_to_complex] at hTailBound
  calc ∫ z in ball (0 : ℂ) 1, ‖exists_conjugating P z 1 - deriv a z‖ ^ 2
      ≤ ∫ z in ball (0 : ℂ) 1, (‖wirtingerDbar P z 1‖ ^ 2 + (wirtingerDbar G z 1).re) :=
        setIntegral_mono_on one_le_I_two (alpha_add_three_le_two_pow_I_two.add scaled_second_constant_le_aux) measurableSet_ball key
    _ = ∫ z in ball (0 : ℂ) 1, ‖wirtingerDbar P z 1‖ ^ 2 := by
        rw [integral_add alpha_add_three_le_two_pow_I_two scaled_second_constant_le_aux, hTailBound, hG.2 G hGOne, hCircleAverage]
        simp

end ArithmeticCore.Hyperbolic2.JointInitialConditionStep.BoundaryEnergyEstimate
