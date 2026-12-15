/- Reading edition
Relates Wirtinger derivatives of real functions to the Levi form, identifies the Levi form
of log‖X‖² for analytic curves, and combines boundary estimates to bound a disk energy
integral.
-/

import P.Hyperbolicity.A.AnalyticImplicationsForPeriodWeights

noncomputable section

open MeasureTheory Metric Set Filter Topology Complex

namespace ArithmeticCore.Hyperbolic2.JointInitialConditionStep.LogNormLeviEnergy

open ArithmeticCore.Hyperbolic2

variable {N : ℕ}

theorem normSq_pos13 {y : ComplexVec N} (hy : y ≠ 0) : 0 < normSq2 y := by
  obtain ⟨i, hi⟩ := Function.ne_iff.mp hy
  exact lt_of_lt_of_le (pow_pos (norm_pos_iff.2 hi) 2)
    (Finset.single_le_sum (f := fun j => ‖y j‖ ^ 2) (fun j _ => by positivity) (Finset.mem_univ i))

theorem contDiff_normSq9 : ContDiff ℝ 2 (normSq2 : ComplexVec N → ℝ) := by
  unfold normSq2
  exact ContDiff.sum fun i _ => (contDiff_norm_sq ℝ).comp (contDiff_apply ℝ ℂ i)

theorem contDiffAt_star_dotProduct {Y W : ℂ → ComplexVec N} {z : ℂ} (hY : ContDiffAt ℝ 2 Y z)
    (hW : ContDiffAt ℝ 2 W z) : ContDiffAt ℝ 2 (fun t => star (Y t) ⬝ᵥ W t) z := by
  simp only [dotProduct]
  refine ContDiffAt.sum fun i _ => ?_
  have h1 : ContDiffAt ℝ 2 (fun t => Y t i) z := (contDiff_apply ℝ ℂ i).contDiffAt.comp z hY
  have h2 : ContDiffAt ℝ 2 (fun t => W t i) z := (contDiff_apply ℝ ℂ i).contDiffAt.comp z hW
  have h3 : ContDiffAt ℝ 2 (fun t => starRingEnd ℂ (Y t i)) z :=
    conjCLE.contDiff.contDiffAt.comp z h1
  exact h3.mul h2

theorem contDiffAt_fubiniStudy {Y W : ℂ → ComplexVec N} {z : ℂ} (hY : ContDiffAt ℝ 2 Y z)
    (hW : ContDiffAt ℝ 2 W z) (h0 : Y z ≠ 0) : ContDiffAt ℝ 2 (fun t => projectiveMetricSq (Y t) (W t)) z := by
  unfold projectiveMetricSq
  have hYSmooth : ContDiffAt ℝ 2 (fun t => normSq2 (Y t)) z := contDiff_normSq9.contDiffAt.comp z hY
  have hWSmooth : ContDiffAt ℝ 2 (fun t => normSq2 (W t)) z := contDiff_normSq9.contDiffAt.comp z hW
  have hd : ContDiffAt ℝ 2 (fun t => ‖star (Y t) ⬝ᵥ W t‖ ^ 2) z :=
    (contDiff_norm_sq ℝ).contDiffAt.comp z (contDiffAt_star_dotProduct hY hW)
  exact ((hYSmooth.mul hWSmooth).sub hd).div (hYSmooth.pow 2) (pow_ne_zero 2 (normSq_pos13 h0).ne')

theorem contDiffAt_log_normSq {Y : ℂ → ComplexVec N} {z : ℂ} (hY : ContDiffAt ℝ 2 Y z) (h0 : Y z ≠ 0) :
    ContDiffAt ℝ 2 (fun t => Real.log (normSq2 (Y t))) z :=
  (contDiff_normSq9.contDiffAt.comp z hY).log (normSq_pos13 h0).ne'

theorem fderiv_ofReal_apply {f : ℂ → ℝ} {z : ℂ} (hf : DifferentiableAt ℝ f z) (v : ℂ) :
    fderiv ℝ (fun t => (f t : ℂ)) z v = (fderiv ℝ f z v : ℂ) := by
  have h := (ofRealCLM.hasFDerivAt.comp z hf.hasFDerivAt).fderiv
  rw [show (fun t => (f t : ℂ)) = ofRealCLM ∘ f from rfl, h]
  simp

theorem dbar_ofReal_eq_star_dz {f : ℂ → ℝ} {z : ℂ} (hf : DifferentiableAt ℝ f z) :
    wirtingerDbar (fun t => (f t : ℂ)) z 1 = starRingEnd ℂ (exists_conjugating (fun t => (f t : ℂ)) z 1) := by
  simp only [wirtingerDbar, exists_conjugating, fderiv_ofReal_apply hf, smul_eq_mul, mul_one, map_div₀, map_sub, map_mul,
    conj_ofReal, conj_I, map_ofNat]
  ring


theorem dbar_dz_ofReal_eq_levi {f : ℂ → ℝ} {z : ℂ} (hf : ContDiffAt ℝ 2 f z) :
    wirtingerDbar (fun t => exists_conjugating (fun s => (f s : ℂ)) t 1) z 1 = (leviForm2 f z 1 : ℂ) := by
  have hfDiffNear : ∀ᶠ t in 𝓝 z, DifferentiableAt ℝ f t :=
    (hf.eventually (by simp)).mono fun t ht => ht.differentiableAt (by simp)
  have heq : (fun t => exists_conjugating (fun s => (f s : ℂ)) t 1) =ᶠ[𝓝 z]
      fun t => (2⁻¹ : ℂ) * (((fderiv ℝ f t 1 : ℝ) : ℂ) - I * ((fderiv ℝ f t I : ℝ) : ℂ)) := by
    filter_upwards [hfDiffNear] with t ht
    simp only [exists_conjugating, fderiv_ofReal_apply ht, smul_eq_mul, mul_one]
    ring
  have hD : HasFDerivAt (fderiv ℝ f) (fderiv ℝ (fderiv ℝ f) z) z :=
    ((hf.fderiv_right (m := 1) (by norm_num)).differentiableAt (by norm_num)).hasFDerivAt
  have hA : ∀ w : ℂ, HasFDerivAt (fun t => ((fderiv ℝ f t w : ℝ) : ℂ))
      (ofRealCLM.comp ((fderiv ℝ f z).comp (0 : ℂ →L[ℝ] ℂ) + (fderiv ℝ (fderiv ℝ f) z).flip w)) z :=
    fun w => ofRealCLM.hasFDerivAt.comp z (hD.clm_apply (hasFDerivAt_const w z))
  have hB : HasFDerivAt (fun t => (2⁻¹ : ℂ) * (((fderiv ℝ f t 1 : ℝ) : ℂ) - I * ((fderiv ℝ f t I : ℝ) : ℂ))) _ z :=
    ((hA 1).sub ((hA I).const_mul I)).const_mul (2⁻¹ : ℂ)
  have hsymm := (hf.isSymmSndFDerivAt (by simp)) 1 I
  simp only [wirtingerDbar, heq.fderiv_eq, hB.fderiv, leviForm2]
  simp only [FunLike.coe_smul, FunLike.coe_sub, ContinuousLinearMap.coe_comp,
    Function.comp_apply, add_apply, zero_apply, map_zero,
    ContinuousLinearMap.flip_apply, ofRealCLM_apply, Pi.smul_apply, Pi.sub_apply, smul_eq_mul,
    zero_add, mul_one]
  rw [hsymm]
  push_cast
  linear_combination (-((fderiv ℝ (fderiv ℝ f) z I I : ℝ) : ℂ) / 4) * I_mul_I

theorem leviForm_log_normSq_eq_fubiniStudy (hL : leviFormCalculus) (hR : GramExistenceAndDeterminantChange) {X : ℂ → ComplexVec N} {z : ℂ} (hX : AnalyticAt ℂ X z)
    (h0 : X z ≠ 0) : leviForm2 (fun t => Real.log (normSq2 (X t))) z 1 = projectiveMetricSq (X z) (deriv X z) := by
  have h2 : ContDiffAt ℝ 2 (fun y : ComplexVec N => Real.log (normSq2 y)) (X z) :=
    contDiff_normSq9.contDiffAt.log (normSq_pos13 h0).ne'
  have h := hL.2.1 ℂ (ComplexVec N) (fun y => Real.log (normSq2 y)) X z 1 h2 hX
  rw [show (fun t => Real.log (normSq2 (X t))) = (fun y : ComplexVec N => Real.log (normSq2 y)) ∘ X from rfl, h]
  exact ((hR N 0).2 (X z) h0).2 (fderiv ℂ X z 1) |>.1

theorem continuousAt_dz {g : ℂ → ℂ} {z : ℂ} (hg : ContDiffAt ℝ 1 g z) :
    ContinuousAt (fun t => exists_conjugating g t 1) z := by
  have h := (hg.fderiv_right (m := 0) (by norm_num)).continuousAt
  simp only [exists_conjugating]
  exact ((h.clm_apply continuousAt_const).sub
    (continuousAt_const.mul (h.clm_apply continuousAt_const))).div_const 2

theorem continuousAt_dbar {g : ℂ → ℂ} {z : ℂ} (hg : ContDiffAt ℝ 1 g z) :
    ContinuousAt (fun t => wirtingerDbar g t 1) z := by
  have h := (hg.fderiv_right (m := 0) (by norm_num)).continuousAt
  simp only [wirtingerDbar]
  exact ((h.clm_apply continuousAt_const).add
    (continuousAt_const.mul (h.clm_apply continuousAt_const))).div_const 2

theorem contDiffAt_dz {g : ℂ → ℂ} {z : ℂ} (hg : ContDiffAt ℝ 2 g z) :
    ContDiffAt ℝ 1 (fun t => exists_conjugating g t 1) z := by
  have h := hg.fderiv_right (m := 1) (by norm_num)
  simp only [exists_conjugating]
  exact ((h.clm_apply contDiffAt_const).sub
    (contDiffAt_const.mul (h.clm_apply contDiffAt_const))).div_const 2


theorem normSq_nonneg14 (y : ComplexVec N) : 0 ≤ normSq2 y := Finset.sum_nonneg fun _ _ => by positivity

theorem normSq_le_one_of_sphere {X : ℂ → ComplexVec N} (hX : AnalyticOnNhd ℂ X (closedBall 0 1))
    (hS : ∀ z ∈ sphere (0 : ℂ) 1, normSq2 (X z) = 1) {z : ℂ} (hz : z ∈ closedBall (0 : ℂ) 1) :
    normSq2 (X z) ≤ 1 := by
  set L := (PiLp.continuousLinearEquiv 2 ℂ (fun _ : Fin N => ℂ)).symm
  have hn : ∀ t, ‖L (X t)‖ ^ 2 = normSq2 (X t) := fun t => by
    rw [EuclideanSpace.norm_sq_eq]
    simp [L, normSq2]
  have hd : DiffContOnCl ℂ (fun t => L (X t)) (ball 0 1) := by
    apply DifferentiableOn.diffContOnCl
    rw [closure_ball (0 : ℂ) one_ne_zero]
    exact fun t ht => (L.differentiableAt.comp t (hX t ht).differentiableAt).differentiableWithinAt
  have hC : ∀ t ∈ frontier (ball (0 : ℂ) 1), ‖L (X t)‖ ≤ 1 := by
    intro t ht
    rw [frontier_ball (0 : ℂ) one_ne_zero] at ht
    have h1 := hS t ht
    rw [← hn] at h1
    nlinarith [norm_nonneg (L (X t))]
  have h := Complex.norm_le_of_forall_mem_frontier_norm_le isBounded_ball hd hC
    (by rwa [closure_ball (0 : ℂ) one_ne_zero])
  rw [← hn]
  nlinarith [norm_nonneg (L (X z))]

theorem radial_deriv_log_nonneg_on_boundary {X : ℂ → ComplexVec N} (hX : AnalyticOnNhd ℂ X (closedBall 0 1))
    (hXNeZero2 : ∀ z ∈ closedBall (0 : ℂ) 1, X z ≠ 0) (hS : ∀ z ∈ sphere (0 : ℂ) 1, normSq2 (X z) = 1)
    {z : ℂ} (hz : z ∈ sphere (0 : ℂ) 1) : 0 ≤ fderiv ℝ (fun t => Real.log (normSq2 (X t))) z z := by
  have hzClosed : z ∈ closedBall (0 : ℂ) 1 := sphere_subset_closedBall hz
  have hmax : IsMaxOn (fun t => Real.log (normSq2 (X t))) (closedBall 0 1) z := by
    refine isMaxOn_iff.2 fun t ht => ?_
    rw [hS z hz, Real.log_one]
    exact Real.log_nonpos (normSq_nonneg14 _) (normSq_le_one_of_sphere hX hS ht)
  have hdiff : DifferentiableAt ℝ (fun t => Real.log (normSq2 (X t))) z :=
    (contDiffAt_log_normSq ((hX z hzClosed).contDiffAt.restrict_scalars ℝ) (hXNeZero2 z hzClosed)).differentiableAt
      (by norm_num)
  have hcone : -z ∈ posTangentConeAt (closedBall (0 : ℂ) 1) z := by
    apply mem_posTangentConeAt_of_segment_subset
    rw [add_neg_cancel]
    exact (convex_closedBall 0 1).segment_subset hzClosed (mem_closedBall_self zero_le_one)
  have h := hmax.isLocalMaxOn.hasFDerivWithinAt_nonpos hdiff.hasFDerivAt.hasFDerivWithinAt hcone
  rw [map_neg] at h
  linarith


theorem re_dz_mul_eq_half_radial (c : ℝ) {l : ℂ → ℝ} {z : ℂ} (hl : DifferentiableAt ℝ l z) :
    ((c : ℂ) * exists_conjugating (fun t => (l t : ℂ)) z 1 * z).re = c * fderiv ℝ l z z / 2 := by
  have hzDecomp : z = z.re • (1 : ℂ) + z.im • I := by apply Complex.ext <;> simp
  have hz : fderiv ℝ l z z = z.re * fderiv ℝ l z 1 + z.im * fderiv ℝ l z I := by
    rw [congrArg (fderiv ℝ l z) hzDecomp, map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul]
  rw [hz]
  simp only [exists_conjugating, fderiv_ofReal_apply hl, smul_eq_mul, mul_one, Complex.mul_re, Complex.mul_im,
    Complex.div_re, Complex.div_im, Complex.sub_re, Complex.sub_im, Complex.ofReal_re, Complex.ofReal_im,
    Complex.I_re, Complex.I_im]
  norm_num
  ring

theorem integral_dz_dbar_log_le (hL : leviFormCalculus) (hG : diskGreenFormulas) (hR : GramExistenceAndDeterminantChange)
    (X V : ℂ → ComplexVec N) (A : ℝ) (hX : AnalyticOnNhd ℂ X (closedBall 0 1))
    (hV : AnalyticOnNhd ℂ V (closedBall 0 1)) (hXNeZero2 : ∀ z ∈ closedBall (0 : ℂ) 1, X z ≠ 0)
    (hS : ∀ z ∈ sphere (0 : ℂ) 1, normSq2 (X z) = 1 ∧ projectiveMetricSq (X z) (V z) ≤ A) :
    ∫ z in ball (0 : ℂ) 1, 2 * (exists_conjugating (fun t => (projectiveMetricSq (X t) (V t) : ℂ)) z 1 *
        wirtingerDbar (fun t => (Real.log (normSq2 (X t)) : ℂ)) z 1).re ≤
      2 * A * (∫ z in ball (0 : ℂ) 1, projectiveMetricSq (X z) (deriv X z)) -
        2 * ∫ z in ball (0 : ℂ) 1, projectiveMetricSq (X z) (V z) * projectiveMetricSq (X z) (deriv X z) := by
  set F : ℂ → ℝ := fun t => projectiveMetricSq (X t) (V t) with hFDef
  set l : ℂ → ℝ := fun t => Real.log (normSq2 (X t)) with hlDef
  set e : ℂ → ℝ := fun t => projectiveMetricSq (X t) (deriv X t) with heDef
  set G : ℂ → ℂ := fun t => exists_conjugating (fun s => (l s : ℂ)) t 1 with hGEq2
  set R : ℂ → ℝ := fun t => (exists_conjugating (fun s => (F s : ℂ)) t 1 * wirtingerDbar (fun s => (l s : ℂ)) t 1).re
    with hRDef
  have hXSmooth : ∀ z ∈ closedBall (0 : ℂ) 1, ContDiffAt ℝ 2 X z :=
    fun z hz => (hX z hz).contDiffAt.restrict_scalars ℝ
  have hVr : ∀ z ∈ closedBall (0 : ℂ) 1, ContDiffAt ℝ 2 V z :=
    fun z hz => (hV z hz).contDiffAt.restrict_scalars ℝ
  have hFSmooth2 : ∀ z ∈ closedBall (0 : ℂ) 1, ContDiffAt ℝ 2 F z :=
    fun z hz => contDiffAt_fubiniStudy (hXSmooth z hz) (hVr z hz) (hXNeZero2 z hz)
  have hlSmooth2 : ∀ z ∈ closedBall (0 : ℂ) 1, ContDiffAt ℝ 2 l z :=
    fun z hz => contDiffAt_log_normSq (hXSmooth z hz) (hXNeZero2 z hz)
  have heSmooth : ∀ z ∈ closedBall (0 : ℂ) 1, ContDiffAt ℝ 2 e z :=
    fun z hz => contDiffAt_fubiniStudy (hXSmooth z hz) ((hX z hz).deriv.contDiffAt.restrict_scalars ℝ) (hXNeZero2 z hz)
  have hFSmooth : ∀ z ∈ closedBall (0 : ℂ) 1, ContDiffAt ℝ 2 (fun t => (F t : ℂ)) z :=
    fun z hz => ofRealCLM.contDiff.contDiffAt.comp z (hFSmooth2 z hz)
  have hlCastSmooth : ∀ z ∈ closedBall (0 : ℂ) 1, ContDiffAt ℝ 2 (fun t => (l t : ℂ)) z :=
    fun z hz => ofRealCLM.contDiff.contDiffAt.comp z (hlSmooth2 z hz)
  have hGC1 : ∀ z ∈ closedBall (0 : ℂ) 1, ContDiffAt ℝ 1 G z := fun z hz => contDiffAt_dz (hlCastSmooth z hz)
  have hg1 : ∀ z ∈ closedBall (0 : ℂ) 1, ContDiffAt ℝ 1 (fun t => ((A : ℂ) - (F t : ℂ)) * G t) z :=
    fun z hz => (contDiffAt_const.sub ((hFSmooth z hz).of_le (by norm_num))).mul (hGC1 z hz)
  have hDbarRe : ∀ z ∈ closedBall (0 : ℂ) 1,
      (wirtingerDbar (fun t => ((A : ℂ) - (F t : ℂ)) * G t) z 1).re = (A - F z) * e z - R z := by
    intro z hz
    have hu : HasFDerivAt (fun t => (A : ℂ) - (F t : ℂ)) (-(fderiv ℝ (fun t => (F t : ℂ)) z)) z :=
      ((hFSmooth z hz).differentiableAt (by norm_num)).hasFDerivAt.const_sub (A : ℂ)
    have hGHasDeriv : HasFDerivAt G (fderiv ℝ G z) z := ((hGC1 z hz).differentiableAt (by norm_num)).hasFDerivAt
    have hDbarEq : wirtingerDbar (fun t => ((A : ℂ) - (F t : ℂ)) * G t) z 1 =
        ((A : ℂ) - F z) * wirtingerDbar G z 1 - G z * wirtingerDbar (fun t => (F t : ℂ)) z 1 := by
      have hm : HasFDerivAt (fun t => ((A : ℂ) - (F t : ℂ)) * G t) _ z := hu.mul hGHasDeriv
      unfold wirtingerDbar
      rw [hm.fderiv]
      simp only [add_apply, smul_apply, smul_eq_mul,
        neg_apply]
      ring
    have hDbarG : wirtingerDbar G z 1 = (e z : ℂ) := by
      rw [hGEq2, dbar_dz_ofReal_eq_levi (hlSmooth2 z hz), leviForm_log_normSq_eq_fubiniStudy hL hR (hX z hz) (hXNeZero2 z hz)]
    have hDiffConj := dbar_ofReal_eq_star_dz ((hFSmooth2 z hz).differentiableAt (by norm_num))
    have hGConj : G z = starRingEnd ℂ (wirtingerDbar (fun t => (l t : ℂ)) z 1) := by
      rw [dbar_ofReal_eq_star_dz ((hlSmooth2 z hz).differentiableAt (by norm_num)), Complex.conj_conj]
    rw [hDbarEq, hDbarG, hDiffConj, hGConj, ← map_mul]
    simp only [hRDef, Complex.sub_re, Complex.conj_re, Complex.mul_re, Complex.ofReal_re,
      Complex.ofReal_im, Complex.sub_im]
    ring
  have hI : ∀ f : ℂ → ℝ, ContinuousOn f (closedBall 0 1) → IntegrableOn f (ball 0 1) :=
    fun f hf => (hf.integrableOn_compact (isCompact_closedBall 0 1)).mono_set ball_subset_closedBall
  have heCont : ContinuousOn e (closedBall 0 1) := fun z hz => (heSmooth z hz).continuousAt.continuousWithinAt
  have hFc : ContinuousOn F (closedBall 0 1) := fun z hz => (hFSmooth2 z hz).continuousAt.continuousWithinAt
  have hRCont : ContinuousOn R (closedBall 0 1) := fun z hz =>
    (Complex.continuous_re.continuousAt.comp ((continuousAt_dz ((hFSmooth z hz).of_le (by norm_num))).mul
      (continuousAt_dbar ((hlCastSmooth z hz).of_le (by norm_num))))).continuousWithinAt
  have hS2 := hG.2 _ hg1
  have hci : CircleIntegrable (fun t => ((A : ℂ) - (F t : ℂ)) * G t * t) 0 1 :=
    ContinuousOn.circleIntegrable zero_le_one fun z hz =>
      (((hg1 z (sphere_subset_closedBall hz)).continuousAt).mul continuousAt_id).continuousWithinAt
  have hdc : ContinuousOn (fun z => wirtingerDbar (fun t => ((A : ℂ) - (F t : ℂ)) * G t) z 1) (closedBall 0 1) :=
    fun z hz => (continuousAt_dbar (hg1 z hz)).continuousWithinAt
  have hdi : IntegrableOn (fun z => wirtingerDbar (fun t => ((A : ℂ) - (F t : ℂ)) * G t) z 1) (ball 0 1) :=
    (hdc.integrableOn_compact (isCompact_closedBall 0 1)).mono_set ball_subset_closedBall
  have hIntNonneg : 0 ≤ ∫ z in ball (0 : ℂ) 1, (wirtingerDbar (fun t => ((A : ℂ) - (F t : ℂ)) * G t) z 1).re := by
    have hIntRe := integral_re hdi
    simp only [RCLike.re_to_complex] at hIntRe
    rw [hIntRe, hS2, Complex.re_ofReal_mul]
    apply mul_nonneg Real.pi_pos.le
    rw [← Complex.reCLM_apply, ← reCLM.circleAverage_comp_comm hci]
    apply Real.circleAverage_nonneg_of_nonneg
    intro t ht
    rw [abs_one] at ht
    simp only [Function.comp_apply, Complex.reCLM_apply]
    rw [show ((A : ℂ) - (F t : ℂ)) = ((A - F t : ℝ) : ℂ) by push_cast; rfl]
    rw [re_dz_mul_eq_half_radial _ ((hlSmooth2 t (sphere_subset_closedBall ht)).differentiableAt (by norm_num))]
    have h1 := radial_deriv_log_nonneg_on_boundary hX hXNeZero2 (fun z hz => (hS z hz).1) ht
    have h2 := sub_nonneg.2 (hS t ht).2
    exact div_nonneg (mul_nonneg h2 h1) zero_le_two
  have hIntEq : ∫ z in ball (0 : ℂ) 1, (wirtingerDbar (fun t => ((A : ℂ) - (F t : ℂ)) * G t) z 1).re =
      ∫ z in ball (0 : ℂ) 1, ((A - F z) * e z - R z) :=
    setIntegral_congr_fun measurableSet_ball fun z hz => hDbarRe z (ball_subset_closedBall hz)
  have hsplit : ∫ z in ball (0 : ℂ) 1, ((A - F z) * e z - R z) =
      A * (∫ z in ball (0 : ℂ) 1, e z) - (∫ z in ball (0 : ℂ) 1, F z * e z) -
        ∫ z in ball (0 : ℂ) 1, R z := by
    have hProdCont : ContinuousOn (fun z => (A - F z) * e z) (closedBall 0 1) :=
      (continuousOn_const.sub hFc).mul heCont
    rw [integral_sub (hI _ hProdCont) (hI _ hRCont)]
    have hProdExpand : (fun z => (A - F z) * e z) = fun z => A * e z - F z * e z := by
      funext z
      ring
    rw [hProdExpand, integral_sub (hI (fun z => A * e z) (continuousOn_const.mul heCont))
      (hI (fun z => F z * e z) (hFc.mul heCont)), integral_const_mul]
  show ∫ z in ball (0 : ℂ) 1, 2 * R z ≤ 2 * A * (∫ z in ball (0 : ℂ) 1, e z) -
    2 * ∫ z in ball (0 : ℂ) 1, F z * e z
  rw [integral_const_mul]
  linarith

end ArithmeticCore.Hyperbolic2.JointInitialConditionStep.LogNormLeviEnergy
