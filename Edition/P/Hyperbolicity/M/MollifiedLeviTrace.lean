/- Reading edition
Shows the Levi trace is continuous for C² functions, commutes with radial mollification,
and its mollified value times ball volume is bounded by a constant times its integral over
the ball.
-/

import P.Hyperbolicity.A.AnalyticImplicationsForPeriodWeights

noncomputable section

open MeasureTheory Metric Set Filter Topology Complex
open scoped ContDiff

namespace ArithmeticCore.Hyperbolic2.MollifiedLeviTrace

variable {n : ℕ}

private def quadEval2 (u : ComplexVec n) : (ComplexVec n →L[ℝ] ComplexVec n →L[ℝ] ℝ) →L[ℝ] ℝ :=
  (ContinuousLinearMap.apply ℝ ℝ u).comp (ContinuousLinearMap.apply ℝ (ComplexVec n →L[ℝ] ℝ) u)

private def leviTraceFunctional : (ComplexVec n →L[ℝ] ComplexVec n →L[ℝ] ℝ) →L[ℝ] ℝ :=
  (4 : ℝ)⁻¹ • ∑ j, (quadEval2 (restrictToVar j) + quadEval2 (I • restrictToVar j))

private theorem leviTrace_eq_functional (f : ComplexVec n → ℝ) (y : ComplexVec n) :
    leviTrace f y = leviTraceFunctional (fderiv ℝ (fderiv ℝ f) y) := by
  have h : ∀ j, leviForm2 f y (restrictToVar j) = (fderiv ℝ (fderiv ℝ f) y (restrictToVar j) (restrictToVar j) +
      fderiv ℝ (fderiv ℝ f) y (I • restrictToVar j) (I • restrictToVar j)) / 4 := fun j => rfl
  simp only [leviTrace, h, leviTraceFunctional, FunLike.coe_smul, FunLike.coe_sum, FunLike.coe_add,
    Pi.smul_apply, Finset.sum_apply, Pi.add_apply, quadEval2, ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.apply_apply, smul_eq_mul, Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  ring

private theorem continuous_mollifier_integrand {H : Type} [NormedAddCommGroup H] [NormedSpace ℝ H]
    {ρ : ComplexVec n → ℝ} (hCont18 : Continuous ρ) {K : ComplexVec n → H} {W : Set (ComplexVec n)} (hW : IsOpen W)
    (hK : ContinuousOn K W) {x : ComplexVec n} {s : ℝ} (hx : ∀ ζ ∈ tsupport ρ, x + s • ζ ∈ W) :
    Continuous (fun ζ => ρ ζ • K (x + s • ζ)) := by
  apply continuous_of_tsupport
  intro ζ hζ
  have hζ' : ζ ∈ tsupport ρ := tsupport_smul_subset_left _ _ hζ
  apply ContinuousAt.smul hCont18.continuousAt
  exact ContinuousAt.comp (f := fun ζ => x + s • ζ) (g := K)
    (hK.continuousAt (hW.mem_nhds (hx ζ hζ'))) (by fun_prop)

private theorem hasFDerivAt_mollified_integral {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]
    {ρ : ComplexVec n → ℝ} (hCont18 : Continuous ρ) (hCompactSupp : HasCompactSupport ρ) {G : ComplexVec n → F}
    {W : Set (ComplexVec n)} (hW : IsOpen W) (hG : ContDiffOn ℝ 1 G W) {s δ : ℝ} {z : ComplexVec n} (hδ : 0 < δ)
    (hsub : ∀ x ∈ closedBall z δ, ∀ ζ ∈ tsupport ρ, x + s • ζ ∈ W) :
    HasFDerivAt (fun x => ∫ ζ, ρ ζ • G (x + s • ζ)) (∫ ζ, ρ ζ • fderiv ℝ G (z + s • ζ)) z := by
  have hKc : IsCompact (tsupport ρ) := hCompactSupp
  have hLc : IsCompact ((fun p : ComplexVec n × ComplexVec n => p.1 + s • p.2) '' (closedBall z δ ×ˢ tsupport ρ)) :=
    ((isCompact_closedBall z δ).prod hKc).image (by fun_prop)
  have hImageSub : (fun p : ComplexVec n × ComplexVec n => p.1 + s • p.2) '' (closedBall z δ ×ˢ tsupport ρ) ⊆ W := by
    rintro _ ⟨⟨x, ζ⟩, ⟨hx, hζ⟩, rfl⟩
    exact hsub x hx ζ hζ
  have hG' : ContinuousOn (fderiv ℝ G) W := hG.continuousOn_fderiv_of_isOpen hW le_rfl
  obtain ⟨B, hB⟩ := hLc.exists_bound_of_continuousOn (hG'.mono hImageSub)
  have hdiff : ∀ y ∈ W, HasFDerivAt G (fderiv ℝ G y) y := fun y hy =>
    (((hG.differentiableOn one_ne_zero) y hy).differentiableAt (hW.mem_nhds hy)).hasFDerivAt
  have hz : ∀ ζ ∈ tsupport ρ, z + s • ζ ∈ W := fun ζ hζ => hsub z (mem_closedBall_self hδ.le) ζ hζ
  refine hasFDerivAt_integral_of_dominated_of_fderiv_le (s := ball z δ) (bound := fun ζ => ‖ρ ζ‖ * B)
    (F' := fun x ζ => ρ ζ • fderiv ℝ G (x + s • ζ)) (ball_mem_nhds z hδ) ?_ ?_ ?_ ?_ ?_ ?_
  · filter_upwards [ball_mem_nhds z hδ] with x hx
    exact (continuous_mollifier_integrand hCont18 hW hG.continuousOn
      (fun ζ hζ => hsub x (ball_subset_closedBall hx) ζ hζ)).aestronglyMeasurable
  · exact (continuous_mollifier_integrand hCont18 hW hG.continuousOn hz).integrable_of_hasCompactSupport
      (hCompactSupp.smul_right (f' := fun ζ => G (z + s • ζ)))
  · exact (continuous_mollifier_integrand hCont18 hW hG' hz).aestronglyMeasurable
  · refine Filter.Eventually.of_forall (fun ζ x hx => ?_)
    rw [norm_smul]
    by_cases hζ : ζ ∈ tsupport ρ
    · exact mul_le_mul_of_nonneg_left (hB _ ⟨(x, ζ), ⟨ball_subset_closedBall hx, hζ⟩, rfl⟩) (norm_nonneg _)
    · rw [image_eq_zero_of_notMem_tsupport hζ]
      simp
  · exact (hCont18.integrable_of_hasCompactSupport hCompactSupp).norm.mul_const B
  · refine Filter.Eventually.of_forall (fun ζ x hx => ?_)
    by_cases hζ : ζ ∈ tsupport ρ
    · have h1 := (hdiff _ (hsub x (ball_subset_closedBall hx) ζ hζ)).comp x
        ((hasFDerivAt_id x).add_const (s • ζ))
      have h2 := h1.const_smul (ρ ζ)
      rw [ContinuousLinearMap.comp_id] at h2
      exact h2
    · have h0 : ρ ζ = 0 := image_eq_zero_of_notMem_tsupport hζ
      simp only [h0, zero_smul]
      exact hasFDerivAt_const _ _

theorem continuousOn_leviTrace {n : ℕ} {v : ComplexVec n → ℝ} {U : Set (ComplexVec n)} (hU : IsOpen U)
    (hWitness : ∀ x ∈ U, ContDiffAt ℝ 2 v x) : ContinuousOn (leviTrace v) U := by
  have hVSpec3 : ContDiffOn ℝ 2 v U := fun x hx => (hWitness x hx).contDiffWithinAt
  have h : ContinuousOn (fderiv ℝ (fderiv ℝ v)) U :=
    (hVSpec3.fderiv_of_isOpen hU (m := 1) (by norm_num)).continuousOn_fderiv_of_isOpen hU le_rfl
  have : leviTrace v = fun y => leviTraceFunctional (fderiv ℝ (fderiv ℝ v) y) := funext (leviTrace_eq_functional v)
  rw [this]
  exact leviTraceFunctional.continuous.comp_continuousOn h

private theorem hasCompactSupport_of_radialMollifier {ρ : ComplexVec n → ℝ} (hρ : isRadialMollifier ρ) : HasCompactSupport ρ :=
  (isCompact_closedBall (0 : ComplexVec n) 1).of_isClosed_subset (isClosed_tsupport ρ)
    (hρ.2.2.1.trans ball_subset_closedBall)

theorem leviTrace_mollify_comm {n : ℕ} {ρ : ComplexVec n → ℝ} (hρ : isRadialMollifier ρ) {v : ComplexVec n → ℝ} {z : ComplexVec n}
    {s : ℝ} (hs : 0 < s) (hWitness : ∀ x ∈ ball z s, ContDiffAt ℝ 2 v x) :
    leviTrace (convolve ρ s v) z = convolve ρ s (leviTrace v) z := by
  have hCont18 : Continuous ρ := hρ.1.continuous
  have hCompactSupp : HasCompactSupport ρ := hasCompactSupport_of_radialMollifier hρ
  obtain ⟨r', hrLt, hr'⟩ := exists_lt_subset_ball (isClosed_tsupport ρ) hρ.2.2.1
  set δ := s * (1 - r') / 2 with hDeltaDef
  have hδ : 0 < δ := by
    have : 0 < 1 - r' := by linarith
    positivity
  have hShiftMemBall : ∀ x ∈ closedBall z (2 * δ), ∀ ζ ∈ tsupport ρ, x + s • ζ ∈ ball z s := by
    intro x hx ζ hζ
    have h1 : ‖ζ‖ < r' := mem_ball_zero_iff.mp (hr' hζ)
    rw [mem_closedBall, dist_eq_norm] at hx
    rw [mem_ball, dist_eq_norm]
    calc ‖x + s • ζ - z‖ = ‖(x - z) + s • ζ‖ := by congr 1; abel
      _ ≤ ‖x - z‖ + ‖s • ζ‖ := norm_add_le _ _
      _ = ‖x - z‖ + s * ‖ζ‖ := by rw [norm_smul, Real.norm_eq_abs, abs_of_pos hs]
      _ < s := by nlinarith
  have hVSpec3 : ContDiffOn ℝ 2 v (ball z s) := fun x hx => (hWitness x hx).contDiffWithinAt
  have hv1 : ContDiffOn ℝ 1 v (ball z s) := hVSpec3.of_le (by norm_num)
  have hFderivSmooth : ContDiffOn ℝ 1 (fderiv ℝ v) (ball z s) := hVSpec3.fderiv_of_isOpen isOpen_ball (by norm_num)
  have hHasFDeriv : ∀ x ∈ ball z δ,
      HasFDerivAt (convolve ρ s v) (∫ ζ, ρ ζ • fderiv ℝ v (x + s • ζ)) x := by
    intro x hx
    refine hasFDerivAt_mollified_integral hCont18 hCompactSupp isOpen_ball hv1 hδ (z := x) (fun x' hx' ζ hζ => hShiftMemBall x' ?_ ζ hζ)
    rw [mem_closedBall] at hx' ⊢
    have := dist_triangle x' x z
    rw [mem_ball] at hx
    linarith
  have hfd : fderiv ℝ (convolve ρ s v) =ᶠ[𝓝 z] fun x => ∫ ζ, ρ ζ • fderiv ℝ v (x + s • ζ) := by
    filter_upwards [ball_mem_nhds z hδ] with x hx using (hHasFDeriv x hx).fderiv
  have hMollifyDiff := hasFDerivAt_mollified_integral hCont18 hCompactSupp isOpen_ball hFderivSmooth hδ (z := z)
    (fun x' hx' ζ hζ => hShiftMemBall x' (closedBall_subset_closedBall (by linarith) hx') ζ hζ)
  have h2 : fderiv ℝ (fderiv ℝ (convolve ρ s v)) z =
      ∫ ζ, ρ ζ • fderiv ℝ (fderiv ℝ v) (z + s • ζ) := by
    rw [hfd.fderiv_eq]
    exact hMollifyDiff.fderiv
  have hFderiv2Cont : ContinuousOn (fderiv ℝ (fderiv ℝ v)) (ball z s) :=
    hFderivSmooth.continuousOn_fderiv_of_isOpen isOpen_ball le_rfl
  have hint : Integrable (fun ζ => ρ ζ • fderiv ℝ (fderiv ℝ v) (z + s • ζ)) :=
    (continuous_mollifier_integrand hCont18 isOpen_ball hFderiv2Cont
      (fun ζ hζ => hShiftMemBall z (mem_closedBall_self (by linarith)) ζ hζ)).integrable_of_hasCompactSupport
      (hCompactSupp.smul_right (f' := fun ζ => fderiv ℝ (fderiv ℝ v) (z + s • ζ)))
  rw [leviTrace_eq_functional, h2, ← leviTraceFunctional.integral_comp_comm hint]
  simp only [map_smul, ← leviTrace_eq_functional, smul_eq_mul]
  rfl

private theorem lintegral_ball_rescale2 (g : ComplexVec n → ENNReal) (z : ComplexVec n) {s : ℝ} (hs : 0 < s) :
    volume (ball z s) * ∫⁻ ζ in ball (0 : ComplexVec n) 1, g (z + s • ζ) =
      volume (ball (0 : ComplexVec n) 1) * ∫⁻ x in ball z s, g x := by
  set T : ComplexVec n → ComplexVec n := fun ζ => z + s • ζ with hTDef
  have hT : MeasurableEmbedding T :=
    ((MeasurableEquiv.smul₀ s hs.ne').trans (MeasurableEquiv.addLeft z)).measurableEmbedding
  set c := ENNReal.ofReal |(s ^ Module.finrank ℝ (ComplexVec n))⁻¹|
  have hMapVolume : Measure.map T volume = c • volume := by
    have : T = (fun x => z + x) ∘ (fun ζ => s • ζ) := rfl
    rw [this, ← Measure.map_map (measurable_const_add z) (measurable_const_smul s),
      Measure.map_addHaar_smul volume hs.ne', Measure.map_smul, (measurePreserving_add_left volume z).map_eq]
    exact (measurable_const_add z).aemeasurable
  have hpre : T ⁻¹' ball z s = ball 0 1 := by
    ext ζ
    simp only [T, mem_preimage, mem_ball, dist_eq_norm, add_sub_cancel_left, sub_zero, norm_smul,
      Real.norm_eq_abs, abs_of_pos hs]
    exact mul_lt_iff_lt_one_right hs
  have hI : ∫⁻ ζ in ball (0 : ComplexVec n) 1, g (z + s • ζ) = c * ∫⁻ x in ball z s, g x := by
    rw [← hpre, ← hT.lintegral_map, ← hT.restrict_map, hMapVolume, Measure.restrict_smul, lintegral_smul_measure]
    rfl
  have hV : volume (ball (0 : ComplexVec n) 1) = c * volume (ball z s) := by
    rw [← hpre, ← hT.map_apply, hMapVolume]
    rfl
  rw [hI, hV]
  ring

theorem leviTrace_mollify_le_average {n : ℕ} {ρ : ComplexVec n → ℝ} (hρ : isRadialMollifier ρ) :
    ∃ C : ENNReal, C ≠ ⊤ ∧ ∀ (v : ComplexVec n → ℝ) (z : ComplexVec n) (s : ℝ), 0 < s →
      (∀ x ∈ ball z s, ContDiffAt ℝ 2 v x) → (∀ x ∈ ball z s, 0 ≤ leviTrace v x) →
        ENNReal.ofReal (leviTrace (convolve ρ s v) z) * volume (ball z s) ≤
          C * ∫⁻ x in ball z s, ENNReal.ofReal (leviTrace v x) := by
  have hCont18 : Continuous ρ := hρ.1.continuous
  have hCompactSupp : HasCompactSupport ρ := hasCompactSupport_of_radialMollifier hρ
  obtain ⟨M, hM⟩ := hCont18.bounded_above_of_compact_support hCompactSupp
  refine ⟨ENNReal.ofReal M * volume (ball (0 : ComplexVec n) 1),
    ENNReal.mul_ne_top ENNReal.ofReal_ne_top measure_ball_lt_top.ne, ?_⟩
  intro v z s hs hWitness hvSmooth
  rw [leviTrace_mollify_comm hρ hs hWitness]
  have hsupp : ∀ ζ ∈ tsupport ρ, z + s • ζ ∈ ball z s := by
    intro ζ hζ
    have h1 : ζ ∈ ball (0 : ComplexVec n) 1 := hρ.2.2.1 hζ
    rw [mem_ball, dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_eq_abs, abs_of_pos hs]
    rw [mem_ball_zero_iff] at h1
    nlinarith [norm_nonneg ζ]
  have hSupportBall : ∀ ζ, ρ ζ ≠ 0 → ζ ∈ ball (0 : ComplexVec n) 1 ∧ z + s • ζ ∈ ball z s := fun ζ hζ =>
    ⟨hρ.2.2.1 (subset_tsupport _ hζ), hsupp ζ (subset_tsupport _ hζ)⟩
  have hnn : ∀ ζ, 0 ≤ ρ ζ * leviTrace v (z + s • ζ) := by
    intro ζ
    by_cases hζ : ρ ζ = 0
    · simp [hζ]
    · exact mul_nonneg (hρ.2.1 ζ) (hvSmooth _ (hSupportBall ζ hζ).2)
  have hcont : ContinuousOn (leviTrace v) (ball z s) := continuousOn_leviTrace isOpen_ball hWitness
  have hint : Integrable (fun ζ => ρ ζ * leviTrace v (z + s • ζ)) := by
    have := (continuous_mollifier_integrand hCont18 isOpen_ball hcont hsupp).integrable_of_hasCompactSupport (μ := volume)
      (hCompactSupp.smul_right (f' := fun ζ => leviTrace v (z + s • ζ)))
    simpa [smul_eq_mul] using this
  have hMollifyLe : ENNReal.ofReal (convolve ρ s (leviTrace v) z) ≤
      ENNReal.ofReal M * ∫⁻ ζ in ball (0 : ComplexVec n) 1, ENNReal.ofReal (leviTrace v (z + s • ζ)) := by
    rw [convolve, ofReal_integral_eq_lintegral_ofReal hint (Filter.Eventually.of_forall hnn),
      ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, ← lintegral_indicator measurableSet_ball]
    refine lintegral_mono fun ζ => ?_
    by_cases hζ : ρ ζ = 0
    · simp [hζ]
    · obtain ⟨h1, h2⟩ := hSupportBall ζ hζ
      rw [indicator_of_mem h1]
      have hMNonneg : 0 ≤ M := (le_abs_self _).trans ((Real.norm_eq_abs _) ▸ hM ζ) |>.trans' (hρ.2.1 ζ)
      rw [← ENNReal.ofReal_mul hMNonneg]
      refine ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right ?_ (hvSmooth _ h2))
      exact (le_abs_self _).trans ((Real.norm_eq_abs _) ▸ hM ζ)
  calc ENNReal.ofReal (convolve ρ s (leviTrace v) z) * volume (ball z s)
      ≤ ENNReal.ofReal M * (∫⁻ ζ in ball (0 : ComplexVec n) 1, ENNReal.ofReal (leviTrace v (z + s • ζ))) *
          volume (ball z s) := by gcongr
    _ = ENNReal.ofReal M * (volume (ball z s) *
          ∫⁻ ζ in ball (0 : ComplexVec n) 1, ENNReal.ofReal (leviTrace v (z + s • ζ))) := by ring
    _ = ENNReal.ofReal M * volume (ball (0 : ComplexVec n) 1) *
          ∫⁻ x in ball z s, ENNReal.ofReal (leviTrace v x) := by
      rw [lintegral_ball_rescale2 (fun x => ENNReal.ofReal (leviTrace v x)) z hs]
      ring

end ArithmeticCore.Hyperbolic2.MollifiedLeviTrace
