/- Reading edition
Combines quadratic form bounds with integration under disc rescaling to preserve
admissibility, identify restricted energy and bound functional variation by a logarithmic
error.
-/

import P.Hyperbolicity.A.AnalyticImplicationsForPeriodWeights

noncomputable section

open MeasureTheory Metric Set Filter Topology Complex

namespace ArithmeticCore.Hyperbolic2

private lemma sq_norm_smul {k : ℕ} (c : ℂ) (V : ComplexVec k) : normSq2 (c • V) = ‖c‖ ^ 2 * normSq2 V := by
  simp only [normSq2, Pi.smul_apply, smul_eq_mul, norm_mul, mul_pow, Finset.mul_sum]

private lemma sq_norm_nonneg {k : ℕ} (V : ComplexVec k) : 0 ≤ normSq2 V :=
  Finset.sum_nonneg fun _ _ => by positivity

private lemma matrix_quadratic_form_smul {k : ℕ} (H : Matrix (Fin k) (Fin k) ℂ) (c : ℂ) (V : ComplexVec k) :
    realQuadraticForm H (c • V) = ‖c‖ ^ 2 * realQuadraticForm H V := by
  have h : star (c • V) ⬝ᵥ H.mulVec (c • V) = ((‖c‖ ^ 2 : ℝ) : ℂ) * (star V ⬝ᵥ H.mulVec V) := by
    rw [Matrix.mulVec_smul, star_smul, smul_dotProduct, dotProduct_smul, smul_eq_mul, smul_eq_mul,
      ← mul_assoc, Complex.ofReal_pow, ← Complex.conj_mul']
    rfl
  simp only [realQuadraticForm, h, Complex.re_ofReal_mul]

private lemma continuous_on_matrix_quadratic_form {k : ℕ} {s : Set ℂ} {M : ℂ → Fin k → Fin k → ℂ} {V : ℂ → ComplexVec k}
    (hM : ContinuousOn M s) (hV : ContinuousOn V s) :
    ContinuousOn (fun z => realQuadraticForm (Matrix.of (M z)) (V z)) s := by
  have hMEntry : ∀ i j, ContinuousOn (fun z => M z i j) s := fun i j =>
    (continuous_apply j).comp_continuousOn ((continuous_apply i).comp_continuousOn hM)
  have hIntegrand : ∀ i, ContinuousOn (fun z => V z i) s := fun i => (continuous_apply i).comp_continuousOn hV
  unfold realQuadraticForm
  simp only [Matrix.mulVec, dotProduct, Matrix.of_apply, Pi.star_apply]
  exact Complex.continuous_re.comp_continuousOn (continuousOn_finsetSum _ fun i _ =>
    (continuous_star.comp_continuousOn (hIntegrand i)).mul
      (continuousOn_finsetSum _ fun j _ => (hMEntry i j).mul (hIntegrand j)))

private lemma integrable_on_ball_log_norm (R : ℝ) :
    IntegrableOn (fun z : ℂ => Real.log ‖z‖) (ball (0 : ℂ) R) := by
  rw [integrableOn_fun_norm_addHaar volume (f := Real.log)]
  simp only [Complex.finrank_real_complex, smul_eq_mul, Nat.reduceSub, pow_one]
  exact (Real.continuous_mul_log.integrableOn_Icc (μ := volume) (a := 0) (b := R)).mono_set Ioo_subset_Icc_self

private lemma integral_unit_ball_comp_mul (F : ℂ → ℝ) {r : ℝ} (hr : 0 < r) :
    ∫ z in ball (0 : ℂ) 1, F (r * z) = (r ^ 2)⁻¹ * ∫ w in ball (0 : ℂ) r, F w := by
  have h := Measure.setIntegral_comp_smul_of_pos volume F (ball (0 : ℂ) 1) hr
  simp only [Complex.finrank_real_complex, smul_unitBall_of_pos hr, smul_eq_mul, Complex.real_smul] at h
  exact h

private lemma integrable_on_unit_ball_comp_mul {F : ℂ → ℝ} {r : ℝ} (hr : 0 < r)
    (hF : IntegrableOn F (ball (0 : ℂ) r)) : IntegrableOn (fun z : ℂ => F (r * z)) (ball (0 : ℂ) 1) := by
  rw [← integrable_indicator_iff measurableSet_ball] at hF ⊢
  have h := (integrable_comp_smul_iff volume ((ball (0 : ℂ) r).indicator F) hr.ne').2 hF
  refine h.congr (Eventually.of_forall fun z => ?_)
  have hmem : r • z ∈ ball (0 : ℂ) r ↔ z ∈ ball (0 : ℂ) 1 := by
    simp only [mem_ball_zero_iff, norm_smul, Real.norm_eq_abs, abs_of_pos hr]
    exact mul_lt_iff_lt_one_right hr
  by_cases hz : z ∈ ball (0 : ℂ) 1
  · have h' := hmem.2 hz
    rw [Complex.real_smul] at h'
    simp only [indicator_of_mem hz, indicator_of_mem h', Complex.real_smul]
  · simp only [indicator_of_notMem hz, indicator_of_notMem (mt hmem.1 hz)]

theorem right_base_input : DiscRescalingEstimatesStep := by
  intro hG hF N n C δ φ hφ
  obtain ⟨⟨H, hHEstimate, hH⟩, ⟨b, hb⟩, -, -⟩ := hF N n C δ φ hφ
  refine ⟨max b 0, fun x X hX r hr => ?_⟩
  obtain ⟨⟨hdiff, hPeriod⟩, ⟨c, hc⟩, hXint⟩ := hX
  have hr0 : 0 < r := hr.1
  have hr1 : r < 1 := hr.2
  have hRankAux3 : (r : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hr0.ne'
  have hnr : ‖(r : ℂ)‖ = r := by simp [abs_of_pos hr0]
  have hsub : ball (0 : ℂ) r ⊆ ball 0 1 := ball_subset_ball hr1.le
  have hmaps : ∀ z ∈ ball (0 : ℂ) 1, (r : ℂ) * z ∈ ball (0 : ℂ) 1 := by
    intro z hz
    rw [mem_ball_zero_iff] at hz ⊢
    rw [norm_mul, hnr]
    nlinarith [norm_nonneg z]
  have hderiv : ∀ z, deriv (fun z => X (r * z)) z = (r : ℂ) • deriv X (r * z) := fun z =>
    deriv_comp_mul_left (r : ℂ) X z
  set f : ℂ → ℝ := fun z => normSq2 (deriv X z) / normSq2 (X z)
  set G : ℂ → ℝ := fun z => C.tripleForm δ φ (X z) (deriv X z)
  have hfNeZero2 : ∀ z, 0 ≤ f z := fun z => div_nonneg (sq_norm_nonneg _) (sq_norm_nonneg _)
  have hfr : ∀ z, normSq2 (deriv (fun z => X (r * z)) z) / normSq2 (X (r * z)) = r ^ 2 * f (r * z) := by
    intro z
    rw [hderiv, sq_norm_smul, hnr, mul_div_assoc]
  have hDerivContinuous : ContinuousOn (deriv X) (ball 0 1) :=
    (hdiff.contDiffOn (n := 1) isOpen_ball).continuousOn_deriv_of_isOpen isOpen_ball le_rfl
  have hGContinuous : ContinuousOn G (ball 0 1) := by
    have hHX : ContinuousOn (fun z => H (X z)) (ball 0 1) := hHEstimate.comp hdiff.continuousOn hPeriod
    refine (continuous_on_matrix_quadratic_form hHX hDerivContinuous).congr fun z hz => ?_
    exact (hH (X z) (hPeriod z hz)).2 _
  have hAbsGLe : ∀ z ∈ ball (0 : ℂ) 1, |G z| ≤ max b 0 * f z := by
    intro z hz
    have hy := hPeriod z hz
    obtain ⟨-, hMapAux19, hFormEstimate, -⟩ := (hG N 0).2 (X z) hy.1 |>.2 (deriv X z)
    calc |G z| ≤ b * projectiveMetricSq (X z) (deriv X z) := ((hb (X z) hy).2 (deriv X z)).1
      _ ≤ max b 0 * projectiveMetricSq (X z) (deriv X z) := mul_le_mul_of_nonneg_right (le_max_left _ _) hMapAux19
      _ ≤ max b 0 * f z := mul_le_mul_of_nonneg_left hFormEstimate (le_max_right _ _)
  have hScaledIntegrand : ∀ z ∈ ball (0 : ℂ) 1,
      C.tripleForm δ φ (X (r * z)) (deriv (fun z => X (r * z)) z) = r ^ 2 * G (r * z) := by
    intro z hz
    have hy := hPeriod _ (hmaps z hz)
    rw [hderiv, (hH _ hy).2, matrix_quadratic_form_smul, hnr, ← (hH _ hy).2 (deriv X (r * z))]
  have hGIntegrable : IntegrableOn G (ball 0 1) :=
    (Integrable.const_mul hXint (max b 0)).mono' (hGContinuous.aestronglyMeasurable measurableSet_ball)
      (ae_restrict_of_forall_mem measurableSet_ball fun z hz => by
        rw [Real.norm_eq_abs]; exact hAbsGLe z hz)
  have hLogIntegrable : ∀ R : ℝ, IntegrableOn (fun z : ℂ => 2 / Real.pi * -Real.log ‖z‖) (ball 0 R) := fun R =>
    Integrable.const_mul (Integrable.neg (integrable_on_ball_log_norm R)) (2 / Real.pi)
  have hInnerIntegrable : IntegrableOn (fun z => 2 / Real.pi * -Real.log ‖z‖ * G z) (ball 0 r) := by
    have h := IntegrableOn.continuousOn_mul_of_subset (hGContinuous.mono (closedBall_subset_ball hr1))
      (hLogIntegrable r) (isCompact_closedBall 0 r) measurableSet_ball ball_subset_closedBall
    exact h.congr_fun (fun z _ => mul_comm _ _) measurableSet_ball
  have hLogRNeg : Real.log r < 0 := Real.log_neg hr0 hr1
  set K := 2 / Real.pi * -Real.log r * max b 0 with hK
  have hAnnulusMeas : MeasurableSet (ball (0 : ℂ) 1 \ ball 0 r) := measurableSet_ball.diff measurableSet_ball
  have hAnnulusNormBounds : ∀ z ∈ ball (0 : ℂ) 1 \ ball 0 r, r ≤ ‖z‖ ∧ ‖z‖ < 1 := fun z hz =>
    ⟨by simpa [mem_ball_zero_iff] using hz.2, mem_ball_zero_iff.1 hz.1⟩
  have hAnnulusBound : ∀ z ∈ ball (0 : ℂ) 1 \ ball 0 r, |2 / Real.pi * -Real.log ‖z‖ * G z| ≤ K * f z := by
    intro z hz
    obtain ⟨hzr, hzLtOne⟩ := hAnnulusNormBounds z hz
    have hLogRLe : Real.log r ≤ Real.log ‖z‖ := Real.log_le_log hr0 hzr
    have hLogZNeg : Real.log ‖z‖ < 0 := Real.log_neg (hr0.trans_le hzr) hzLtOne
    rw [abs_mul, abs_mul, abs_of_pos (by positivity : (0 : ℝ) < 2 / Real.pi),
      abs_of_pos (by linarith : 0 < -Real.log ‖z‖)]
    calc 2 / Real.pi * -Real.log ‖z‖ * |G z| ≤ 2 / Real.pi * -Real.log r * (max b 0 * f z) :=
          mul_le_mul (mul_le_mul_of_nonneg_left (by linarith) (by positivity)) (hAbsGLe z hz.1)
            (abs_nonneg _) (mul_nonneg (by positivity) (by linarith))
      _ = K * f z := by rw [hK]; ring
  have hAnnulusIntegrable : IntegrableOn (fun z => 2 / Real.pi * -Real.log ‖z‖ * G z) (ball 0 1 \ ball 0 r) := by
    have hcont : ContinuousOn (fun z : ℂ => 2 / Real.pi * -Real.log ‖z‖ * G z) (ball 0 1 \ ball 0 r) := by
      refine (continuousOn_const.mul (ContinuousOn.neg ?_)).mul (hGContinuous.mono sdiff_subset)
      exact continuous_norm.continuousOn.log fun z hz => (hr0.trans_le (hAnnulusNormBounds z hz).1).ne'
    exact (Integrable.const_mul (hXint.mono_set sdiff_subset) K).mono' (hcont.aestronglyMeasurable hAnnulusMeas)
      (ae_restrict_of_forall_mem hAnnulusMeas fun z hz => by rw [Real.norm_eq_abs]; exact hAnnulusBound z hz)
  have hsplit : ∀ g : ℂ → ℝ, IntegrableOn g (ball 0 r) → IntegrableOn g (ball 0 1 \ ball 0 r) →
      ∫ z in ball (0 : ℂ) 1, g z = (∫ z in ball (0 : ℂ) r, g z) + ∫ z in ball (0 : ℂ) 1 \ ball 0 r, g z := by
    intro g h1 h2
    rw [← setIntegral_union disjoint_sdiff_right hAnnulusMeas h1 h2, union_sdiff_cancel hsub]
  have hConstLogIntegrable : IntegrableOn (fun z => 2 / Real.pi * Real.log r * G z) (ball 0 r) :=
    Integrable.const_mul (hGIntegrable.mono_set hsub) _
  have hScaledEnergy : C.weightedGreenEnergy δ φ (fun z => X (r * z)) = ∫ w in ball (0 : ℂ) r,
      (2 / Real.pi * -Real.log ‖w‖ * G w + 2 / Real.pi * Real.log r * G w) := by
    have e1 : C.weightedGreenEnergy δ φ (fun z => X (r * z)) = ∫ z in ball (0 : ℂ) 1,
        r ^ 2 * (2 / Real.pi * -Real.log ‖(r : ℂ)⁻¹ * (r * z)‖ * G (r * z)) := by
      refine setIntegral_congr_fun measurableSet_ball fun z hz => ?_
      simp only [hScaledIntegrand z hz, inv_mul_cancel_left₀ hRankAux3]
      ring
    have e2 := integral_unit_ball_comp_mul
      (fun w : ℂ => r ^ 2 * (2 / Real.pi * -Real.log ‖(r : ℂ)⁻¹ * w‖ * G w)) hr0
    rw [e1, e2, integral_const_mul, ← mul_assoc,
      inv_mul_cancel₀ (by positivity), one_mul]
    refine setIntegral_congr_ae measurableSet_ball ?_
    filter_upwards [compl_mem_ae_iff.2 (measure_singleton (μ := (volume : Measure ℂ)) 0)] with w hw _
    have hw0 : w ≠ 0 := hw
    rw [norm_mul, norm_inv, hnr, Real.log_mul (inv_ne_zero hr0.ne') (norm_ne_zero_iff.2 hw0), Real.log_inv]
    ring
  refine ⟨⟨⟨?_, fun z hz => hPeriod _ (hmaps z hz)⟩, ⟨c, by simp [hc]⟩, ?_⟩, ?_, ?_⟩
  · exact hdiff.comp (differentiable_id.const_mul (r : ℂ)).differentiableOn hmaps
  · have h : IntegrableOn (fun z : ℂ => r ^ 2 * f (r * z)) (ball 0 1) :=
      Integrable.const_mul (integrable_on_unit_ball_comp_mul hr0 (hXint.mono_set hsub)) (r ^ 2)
    exact h.congr_fun (fun z _ => (hfr z).symm) measurableSet_ball
  · show ∫ z in ball (0 : ℂ) 1, normSq2 (deriv (fun z => X (r * z)) z) / normSq2 (X (r * z)) = ∫ z in ball (0 : ℂ) r, f z
    simp only [hfr]
    rw [integral_const_mul, integral_unit_ball_comp_mul f hr0, ← mul_assoc, mul_inv_cancel₀ (by positivity),
      one_mul]
  · have hEnergyDef : C.weightedGreenEnergy δ φ X = ∫ z in ball (0 : ℂ) 1, 2 / Real.pi * -Real.log ‖z‖ * G z := rfl
    have hE : diskEnergy X = ∫ z in ball (0 : ℂ) 1, f z := rfl
    rw [hEnergyDef, hScaledEnergy, hsplit _ hInnerIntegrable hAnnulusIntegrable, integral_add hInnerIntegrable hConstLogIntegrable, integral_const_mul, hE,
      hsplit f (hXint.mono_set hsub) (hXint.mono_set sdiff_subset)]
    have h1 : |∫ z in ball (0 : ℂ) 1 \ ball 0 r, 2 / Real.pi * -Real.log ‖z‖ * G z| ≤
        K * ∫ z in ball (0 : ℂ) 1 \ ball 0 r, f z := by
      rw [← integral_const_mul, ← Real.norm_eq_abs]
      exact norm_integral_le_of_norm_le (Integrable.const_mul (hXint.mono_set sdiff_subset) K)
        (ae_restrict_of_forall_mem hAnnulusMeas fun z hz => by rw [Real.norm_eq_abs]; exact hAnnulusBound z hz)
    have h2 : |∫ z in ball (0 : ℂ) r, G z| ≤ max b 0 * ∫ z in ball (0 : ℂ) r, f z := by
      rw [← integral_const_mul, ← Real.norm_eq_abs]
      exact norm_integral_le_of_norm_le (Integrable.const_mul (hXint.mono_set hsub) _)
        (ae_restrict_of_forall_mem measurableSet_ball fun z hz => by
          rw [Real.norm_eq_abs]; exact hAbsGLe z (hsub hz))
    have hp : 0 ≤ ∫ z in ball (0 : ℂ) r, f z := setIntegral_nonneg measurableSet_ball fun z _ => hfNeZero2 z
    have hq : 0 ≤ ∫ z in ball (0 : ℂ) 1 \ ball 0 r, f z := setIntegral_nonneg hAnnulusMeas fun z _ => hfNeZero2 z
    have hpi : 2 / Real.pi ≤ 1 := by
      rw [div_le_one Real.pi_pos]; linarith [Real.pi_gt_three]
    have hL : 0 ≤ 2 / Real.pi * -Real.log r := mul_nonneg (by positivity) (by linarith)
    have hB : 0 ≤ max b 0 := le_max_right _ _
    set p := ∫ z in ball (0 : ℂ) r, f z
    set q := ∫ z in ball (0 : ℂ) 1 \ ball 0 r, f z
    set a := ∫ z in ball (0 : ℂ) 1 \ ball 0 r, 2 / Real.pi * -Real.log ‖z‖ * G z
    set g := ∫ z in ball (0 : ℂ) r, G z
    set u := ∫ z in ball (0 : ℂ) r, 2 / Real.pi * -Real.log ‖z‖ * G z
    calc |u + a - (u + 2 / Real.pi * Real.log r * g)| = |a + (2 / Real.pi * -Real.log r) * g| := by
          ring_nf
      _ ≤ |a| + (2 / Real.pi * -Real.log r) * |g| := by
          refine (abs_add_le _ _).trans_eq ?_
          rw [abs_mul, abs_of_nonneg hL]
      _ ≤ K * q + (2 / Real.pi * -Real.log r) * (max b 0 * p) :=
          add_le_add h1 (mul_le_mul_of_nonneg_left h2 hL)
      _ = 2 / Real.pi * (max b 0 * (p + q) * -Real.log r) := by rw [hK]; ring
      _ ≤ 1 * (max b 0 * (p + q) * -Real.log r) :=
          mul_le_mul_of_nonneg_right hpi (mul_nonneg (mul_nonneg hB (add_nonneg hp hq)) (by linarith))
      _ = max b 0 * (p + q) * -Real.log r := one_mul _

end ArithmeticCore.Hyperbolic2
