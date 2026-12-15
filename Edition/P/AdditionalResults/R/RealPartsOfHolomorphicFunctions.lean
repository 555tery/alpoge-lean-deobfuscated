/- Reading edition
Studies real functions on ℂ^g that are locally real parts of holomorphic maps,
characterizing them by vanishing of the form D²f(v,w)+D²f(iv,iw), with smoothness,
translation, mollification and Hermitian-form constructions.
-/

import P.AdditionalResults.T.ThetaDataAndBihomogeneousAddition
import P.AdditionalResults.C.CircleInvariantMollifiers
import P.AdditionalResults.A.AnalyticityFromComplexLineDerivatives

namespace ThetaArithmetic.T.HermitianWeightNormalization

open MeasureTheory Metric Filter Topology Complex Matrix
variable {g : ℕ} {ρ f f' : (Fin g → ℂ) → ℝ} {r : ℝ} {x : Fin g → ℂ}

def IsLocallyRealPartHolomorphic (f : (Fin g → ℂ) → ℝ) (x : Fin g → ℂ) : Prop :=
  ∃ F : (Fin g → ℂ) → ℂ, ∀ᶠ y in 𝓝 x, DifferentiableAt ℂ F y ∧ f y = (F y).re

noncomputable def secondDerivative (f : (Fin g → ℂ) → ℝ) (x v w : Fin g → ℂ) : ℝ :=
  fderiv ℝ (fun y => fderiv ℝ f y w) x v

noncomputable def level2 (f : (Fin g → ℂ) → ℝ) (x v w : Fin g → ℂ) : ℝ :=
  secondDerivative f x v w + secondDerivative f x (Complex.I • v) (Complex.I • w)

theorem hAnalytic2 {F : (Fin g → ℂ) → ℂ} (h : ∀ᶠ y in 𝓝 x, DifferentiableAt ℂ F y) : AnalyticAt ℂ F x := by
  obtain ⟨U, u1, huMem14, hMem118⟩ := _root_.eventually_nhds_iff.1 h
  exact Transcendence.K.analyticOnNhd_of_differentiableOn2 huMem14 (fun y hy => (u1 y hy).differentiableWithinAt) x hMem118

theorem IsLocallyRealPartHolomorphic.toMatrix3 (h : IsLocallyRealPartHolomorphic f x) : ContDiffAt ℝ (⊤ : ℕ∞) f x := by
  obtain ⟨F, h⟩ := h
  exact (reCLM.contDiff.contDiffAt.comp x
    ((hAnalytic2 (h.mono fun _ k => k.1)).contDiffAt.restrict_scalars ℝ)).congr_of_eventuallyEq
      (h.mono fun _ k => k.2)

theorem extend_local_condition {n : WithTop ℕ∞} (hn : n ≤ (⊤ : ℕ∞)) {a b : ℝ} (ha : 0 < a) (hb : a < b)
    (h : ∀ y ∈ ball x b, ContDiffAt ℝ n f y) :
    ∃ f', ContDiff ℝ n f' ∧ HasCompactSupport f' ∧ ∀ y ∈ ball x a, f' y = f y := by
  let χ : ContDiffBump x := ⟨a, (a + b) / 2, ha, by linarith⟩
  refine ⟨fun y => χ y * f y, contDiff_iff_contDiffAt.2 fun y => ?_, χ.hasCompactSupport.mul_right,
    fun y hy => by simp [χ.one_of_mem_closedBall (ball_subset_closedBall hy)]⟩
  by_cases k : y ∈ ball x b
  · exact ((χ.contDiff (n := ⊤)).of_le hn).contDiffAt.mul (h y k)
  · refine (contDiffAt_const (c := 0)).congr_of_eventuallyEq ?_
    filter_upwards [(isClosed_closedBall (x := x) (ε := (a + b) / 2)).isOpen_compl.mem_nhds
      fun e => k (closedBall_subset_ball (by linarith) e)] with z hz
    rw [χ.zero_of_le_dist (not_le.1 (mt mem_closedBall.2 hz)).le, zero_mul]

theorem exists_compactSupport_extension_of_continuousOn {a b : ℝ} (ha : 0 < a) (hb : a < b) (h : ContinuousOn f (ball x b)) :
    ∃ f', Continuous f' ∧ HasCompactSupport f' ∧ ∀ y ∈ ball x a, f' y = f y := by
  obtain ⟨f', a, b⟩ := extend_local_condition (n := 0) zero_le ha hb fun y hy =>
    (contDiffOn_zero.2 h).contDiffAt (isOpen_ball.mem_nhds hy)
  exact ⟨f', a.continuous, b⟩

theorem IsMollifier.mollify_eq_self_of_locallyRealPart (h : IsMollifier ρ r) (hr : 0 < r) (k : ∀ y ∈ ball x (2 * r), IsLocallyRealPartHolomorphic f y) : mollify ρ f x = f x := by
  obtain ⟨u, u1, huMem14, hMem118⟩ := extend_local_condition le_rfl hr (by linarith : r < 2 * r) fun y hy => (k y hy).toMatrix3
  have hHeight5 := u1.continuous
  have mem : ∀ t : Fin g → ℂ, ‖t‖ < r → ∀ c : ℂ, ‖c‖ ≤ 1 → x - c • t ∈ ball x r := fun t ht c hc => by
    rw [mem_ball, dist_eq_norm, sub_sub_cancel_left, norm_neg, norm_smul]
    exact (mul_le_of_le_one_left (norm_nonneg _) hc).trans_lt ht
  have hRotInvariant : ∀ c : ℂ, ‖c‖ = 1 → ∫ t, ρ t * u (x - c • t) = mollify ρ u x := fun c hc => by
    let e := rotation ⟨c, mem_sphere_zero_iff_norm.2 hc⟩
    have m := measurePreserving_pi (fun _ : Fin g => (volume : Measure ℂ)) (fun _ => volume)
      fun _ => e.measurePreserving
    have := m.integral_comp (Homeomorph.piCongrRight fun _ => e.toHomeomorph).measurableEmbedding
      fun t => ρ t * u (x - t)
    refine Eq.trans (congrArg (integral _) (funext fun t => ?_)) this
    rw [← h.hRotInvariant c t hc]
    rfl
  obtain ⟨C, hC⟩ := hHeight5.bounded_above_of_compact_support huMem14
  have : IsFiniteMeasure ((volume : Measure ℝ).restrict (Set.uIoc 0 (2 * Real.pi))) :=
    by unfold Set.uIoc; infer_instance
  have swapLabel := intervalIntegral_integral_swap (μ := volume) (a := 0) (b := 2 * Real.pi)
    (f := fun θ t => ρ t * u (x - circleMap 0 1 θ • t))
    (((h.int (f := fun _ => C) continuous_const).comp_snd _).mono'
      (by have := h.toMatrix3.continuous
          exact Continuous.aestronglyMeasurable (by unfold Function.uncurry; fun_prop))
      (.of_forall fun p => by
        rw [Function.uncurry, norm_mul, Real.norm_of_nonneg (h.nn _)]
        exact mul_le_mul_of_nonneg_left (hC _) (h.nn _)))
  have ci : ∀ t, ∫ θ in (0 : ℝ)..2 * Real.pi, ρ t * u (x - circleMap 0 1 θ • t) =
      ρ t * (2 * Real.pi * f x) := fun t => by
    rcases le_or_gt r ‖t‖ with e | e
    · simp [h.out t e]
    have : InnerProductSpace.HarmonicOnNhd (fun c : ℂ => u (x - c • t)) (closedBall 0 |1|) :=
      fun c hc => by
        have m := mem t e c (by simpa using hc)
        obtain ⟨F, hF⟩ := k _ (ball_subset_ball (by linarith) m)
        have a : AnalyticAt ℂ (fun c : ℂ => x - c • t) c := by fun_prop
        refine (InnerProductSpace.harmonicAt_congr_nhds ?_).2
          ((hAnalytic2 (hF.mono fun _ k => k.1)).fun_comp_of_eq a rfl).harmonicAt_re
        filter_upwards [a.continuousAt.eventually hF,
          a.continuousAt.eventually (isOpen_ball.mem_nhds m)] with z a b
        rw [hMem118 _ b, a.2]
    have := this.circleAverage_eq
    rw [Real.circleAverage, zero_smul, sub_zero, hMem118 x (mem_ball_self hr), smul_eq_mul,
      inv_mul_eq_iff_eq_mul₀ Real.two_pi_pos.ne'] at this
    rw [intervalIntegral.integral_const_mul, this]
  simp only [ci, hRotInvariant _ (by simp : ‖circleMap 0 1 _‖ = 1), intervalIntegral.integral_const,
    integral_mul_const, h.one, one_mul, sub_zero, smul_eq_mul] at swapLabel
  rw [← mul_left_cancel₀ Real.two_pi_pos.ne' swapLabel]
  exact h.congr fun t ht => (hMem118 _ (by simpa using mem t ht 1 (by simp))).symm

theorem secondDeriv_eq_fderiv_fderiv (h : ContDiffAt ℝ (⊤ : ℕ∞) f x) (v w) : secondDerivative f x v w = fderiv ℝ (fderiv ℝ f) x v w := by
  rw [secondDerivative, fderiv_clm_apply ((h.fderiv_right (m := 1) (by norm_cast)).differentiableAt
    one_ne_zero) (differentiableAt_const _)]
  simp

theorem leviForm_translate_congr {l : Fin g → ℂ} (h : ∀ᶠ y in 𝓝 x, f (y + l) = f' y) (v w) :
    level2 f (x + l) v w = level2 f' x v w := by
  have : ∀ v w, secondDerivative f (x + l) v w = secondDerivative f' x v w := fun v w => by
    rw [secondDerivative, secondDerivative, ← fderiv_comp_add_right]
    refine congrArg (fun L : (Fin g → ℂ) →L[ℝ] ℝ => L v) (EventuallyEq.fderiv_eq ?_)
    filter_upwards [EventuallyEq.fderiv (𝕜 := ℝ) h] with y hy
    rw [← hy, fderiv_comp_add_right]
  rw [level2, level2, this, this]

theorem secondDerivative_add (h : ContDiffAt ℝ (⊤ : ℕ∞) f x) (h' : ContDiffAt ℝ (⊤ : ℕ∞) f' x) (v w) :
    level2 (fun y => f y + f' y) x v w = level2 f x v w + level2 f' x v w := by
  have d : ∀ {f : (Fin g → ℂ) → ℝ}, ContDiffAt ℝ (⊤ : ℕ∞) f x → (∀ᶠ y in 𝓝 x, DifferentiableAt ℝ f y) ∧
      ∀ w, DifferentiableAt ℝ (fun y => fderiv ℝ f y w) x := fun h =>
    ⟨((h.of_le (m := 1) (by norm_cast)).eventually (by simp)).mono
      fun _ k => k.differentiableAt one_ne_zero, fun w => ((h.fderiv_right (m := 1)
        (by norm_cast)).differentiableAt one_ne_zero).clm_apply
          (differentiableAt_const _)⟩
  have : ∀ v w, secondDerivative (fun y => f y + f' y) x v w = secondDerivative f x v w + secondDerivative f' x v w := fun v w => by
    rw [secondDerivative, secondDerivative, secondDerivative, ← _root_.add_apply, ← fderiv_fun_add ((d h).2 w) ((d h').2 w)]
    refine congrArg (fun L : (Fin g → ℂ) →L[ℝ] ℝ => L v) (EventuallyEq.fderiv_eq ?_)
    filter_upwards [(d h).1, (d h').1] with y a b
    rw [fderiv_fun_add a b, _root_.add_apply]
  rw [level2, level2, level2, this, this]
  ring

theorem IsLocallyRealPartHolomorphic.level2 (h : IsLocallyRealPartHolomorphic f x) (v w) : level2 f x v w = 0 := by
  obtain ⟨F, h⟩ := h
  have a := hAnalytic2 (h.mono fun _ k => k.1)
  have : ∀ v w, secondDerivative f x v w = (fderiv ℂ (fderiv ℂ F) x v w).re := fun v w => by
    have e : (fun y => fderiv ℝ f y w) =ᶠ[𝓝 x] fun y => (fderiv ℂ F y w).re := by
      filter_upwards [h.eventually_nhds] with y hy
      rw [EventuallyEq.fderiv_eq (hy.mono fun _ k => k.2)]
      exact congrArg (· w) (reCLM.hasFDerivAt.comp y
        (hy.self_of_nhds.1.hasFDerivAt.restrictScalars ℝ)).fderiv
    rw [secondDerivative, e.fderiv_eq]
    refine (congrArg (· v) (reCLM.hasFDerivAt.comp x ((a.fderiv.differentiableAt.hasFDerivAt.clm_apply
      (hasFDerivAt_const w x)).restrictScalars ℝ)).fderiv).trans ?_
    simp
  simp [HermitianWeightNormalization.level2, this]

theorem continuous_leviForm (h : ContDiff ℝ (⊤ : ℕ∞) f) (v w) : Continuous fun x => level2 f x v w := by
  have : ∀ v w, Continuous fun x => secondDerivative f x v w := fun v w =>
    (((h.fderiv_right (m := 1) (by norm_cast)).clm_apply contDiff_const).continuous_fderiv
      one_ne_zero).clm_apply continuous_const
  exact (this _ _).add (this _ _)

theorem IsMollifier.leviForm_mollify_comm (h : IsMollifier ρ r) (hf : ContDiff ℝ (⊤ : ℕ∞) f) (hc : HasCompactSupport f) (x v w) :
    level2 (mollify ρ f) x v w = mollify ρ (fun y => level2 f y v w) x := by
  have d : ∀ {f : (Fin g → ℂ) → ℝ}, ContDiff ℝ 1 f → HasCompactSupport f → ∀ x w,
      fderiv ℝ (mollify ρ f) x w = mollify ρ (fun y => fderiv ℝ f y w) x := fun hf hc x w =>
    (congrArg (· w) (hc.hasFDerivAt_convolution_right (ContinuousLinearMap.mul ℝ ℝ)
      h.toMatrix3.continuous.locallyIntegrable hf x).fderiv).trans
      (convolution_precompR_apply _ h.toMatrix3.continuous.locallyIntegrable (hc.fderiv ℝ)
        (hf.continuous_fderiv one_ne_zero) x w)
  have c : ∀ w, ContDiff ℝ 1 fun y => fderiv ℝ f y w := fun w =>
    (hf.fderiv_right (m := 1) (by norm_cast)).clm_apply contDiff_const
  have : ∀ v w, secondDerivative (mollify ρ f) x v w = mollify ρ (fun y => secondDerivative f y v w) x := fun v w => by
    simp only [secondDerivative, d (hf.of_le (by norm_cast)) hc]
    exact d (c w) (hc.fderiv_apply ℝ w) x v
  rw [level2, this, this, ← h.add]
  · rfl
  all_goals exact ((c _).continuous_fderiv one_ne_zero).clm_apply continuous_const

theorem symm (h : ContDiffAt ℝ (⊤ : ℕ∞) f x) (v w) :
    fderiv ℝ (fderiv ℝ f) x v w = fderiv ℝ (fderiv ℝ f) x w v :=
  (h.isSymmSndFDerivAt (by simp)).eq v w

theorem isLocallyRealPart_of_leviForm_eq_zero (hr : 0 < r) (h : ∀ y ∈ ball x r, ContDiffAt ℝ (⊤ : ℕ∞) f y)
    (k : ∀ y ∈ ball x r, ∀ v w, level2 f y v w = 0) : IsLocallyRealPartHolomorphic f x := by
  let J : (Fin g → ℂ) →L[ℝ] (Fin g → ℂ) := (-Complex.I) • ContinuousLinearMap.id ℝ _
  have d : ∀ y ∈ ball x r, HasFDerivAt (fderiv ℝ f) (fderiv ℝ (fderiv ℝ f) y) y := fun y hy =>
    (((h y hy).fderiv_right (m := 1) (by norm_cast)).differentiableAt
      one_ne_zero).hasFDerivAt
  have d' := fun y hy => (d y hy).clm_comp (hasFDerivAt_const J y)
  obtain ⟨u, hu⟩ := (convex_ball x r).exists_forall_hasFDerivAt_of_fderiv_symmetric isOpen_ball
    (ω := fun y => (fderiv ℝ f y).comp J)
    (fun y hy => (d' y hy).differentiableAt.differentiableWithinAt) fun y hy v w => by
      have := k y hy (Complex.I • v) w
      rw [level2, secondDeriv_eq_fderiv_fderiv (h y hy), secondDeriv_eq_fderiv_fderiv (h y hy), smul_smul, I_mul_I, neg_one_smul,
        symm (h y hy)] at this
      rw [(d' y hy).fderiv]
      simp only [map_neg, _root_.neg_apply] at this
      simp [J]
      linarith
  refine ⟨fun y => f y + Complex.I * u y, ?_⟩
  filter_upwards [ball_mem_nhds x hr] with y hy
  refine ⟨?_, by simp⟩
  have := (ofRealCLM.hasFDerivAt.comp y ((h y hy).differentiableAt (by simp)).hasFDerivAt).add
    ((ofRealCLM.hasFDerivAt.comp y (hu y hy)).const_mul Complex.I)
  refine (hasFDerivAt_of_restrictScalars ℝ (f' := StrongDual.extendRCLike (fderiv ℝ f y)) this
    ?_).differentiableAt
  ext v : 1
  simp [J, StrongDual.extendRCLike_apply, sub_eq_add_neg]

theorem normalize_to_quadric (B : (Fin g → ℂ) →L[ℝ] (Fin g → ℂ) →L[ℝ] ℝ) (h₁ : ∀ v w, B v w = B w v)
    (h₂ : ∀ v w, B (Complex.I • v) (Complex.I • w) = B v w) : ∃ H : Matrix (Fin g) (Fin g) ℂ, H.IsHermitian ∧
      ContDiff ℝ (⊤ : ℕ∞) (fun z => -(Real.pi / 2 * (hermitianForm H z z).re)) ∧
      ∀ y v w, level2 (fun z => -(Real.pi / 2 * (hermitianForm H z z).re)) y v w = -B v w := by
  have h₃ : ∀ v w, B (Complex.I • v) w = -B v (Complex.I • w) := fun v w => by
    rw [← h₂, smul_smul, I_mul_I, neg_one_smul, map_neg, _root_.neg_apply]
  let e : Fin g → Fin g → ℂ := fun i => Pi.single i 1
  let H : Matrix (Fin g) (Fin g) ℂ := .of fun j k =>
    (2 * Real.pi : ℝ)⁻¹ • ((B (e k) (e j) : ℂ) + Complex.I * B (e k) (Complex.I • e j))
  have k : ∀ z, -(Real.pi / 2 * (hermitianForm H z z).re) = -(1 / 4) * B z z := fun z => by
    have hSplit5 : z = ∑ i, ((z i).re • e i + (z i).im • Complex.I • e i) := by
      funext j
      simp [e, Pi.single_apply, Finset.sum_add_distrib]
    have : (hermitianForm H z z).re = (2 * Real.pi)⁻¹ * B z z := by
      conv_rhs => rw [hSplit5]
      simp only [hermitianForm, dotProduct, mulVec, map_sum, _root_.sum_apply, Finset.mul_sum, re_sum,
        map_add, map_smul, _root_.add_apply, _root_.smul_apply, smul_eq_mul, h₂, h₃ (e _) (e _)]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [← Finset.sum_add_distrib, Finset.mul_sum]
      refine Finset.sum_congr rfl fun k _ => ?_
      simp [H]
      ring
    rw [this]
    field_simp
    ring
  refine ⟨H, ?_, ?_, fun y v w => ?_⟩
  · ext j k
    have := h₃ (e k) (e j)
    rw [h₁] at this
    simp [H, this, h₁ (e k) (e j)]
  · simp only [k]
    exact contDiff_const.mul (B.contDiff.clm_apply contDiff_id)
  · have d : ∀ y w, fderiv ℝ (fun z => -(1 / 4) * B z z) y w = -(1 / 2) * B y w := fun y w => by
      erw [((B.hasFDerivAt.clm_apply (hasFDerivAt_id y)).const_mul (-(1 / 4))).fderiv]
      simp [h₁ w y]
      ring
    have : ∀ v w, secondDerivative (fun z => -(1 / 4) * B z z) y v w = -(1 / 2) * B v w := fun v w => by
      simp only [secondDerivative, d]
      rw [((B.hasFDerivAt.clm_apply (hasFDerivAt_const w y)).const_mul (-(1 / 2))).fderiv]
      simp
    simp only [k, level2, this, h₂]
    ring

end ThetaArithmetic.T.HermitianWeightNormalization
