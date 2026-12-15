/- Reading edition
Constructs a smooth bump equal to one near zero and supported in the half ball, then
bounds the antiholomorphic derivative of a rescaled cutoff times an analytic function on
the transition annulus.
-/

import P.Hyperbolicity.P.PlurisubharmonicHormanderFramework

noncomputable section

open MeasureTheory Metric Set Filter Topology Complex
open scoped ContDiff

namespace ArithmeticCore.Hyperbolic2.BumpCutoffDbarEstimate

theorem exists_smooth_bump_function (n : ℕ) : ∃ χ : ComplexVec n → ℝ, ∃ δ > (0 : ℝ), ∃ K : ℝ, ContDiff ℝ ∞ χ ∧
    (∀ z, χ z ∈ Icc (0 : ℝ) 1) ∧ (∀ z ∈ ball 0 δ, χ z = 1) ∧ tsupport χ ⊆ closedBall 0 (1 / 2) ∧
    ∀ z, ‖fderiv ℝ χ z‖ ≤ K := by
  let φ : ContDiffBump (0 : ℝ) := ⟨1 / 16, 1 / 4, by norm_num, by norm_num⟩
  let χ : ComplexVec n → ℝ := fun z => ∏ j, φ (‖z j‖ ^ 2)
  have hsmooth : ContDiff ℝ ∞ χ := by
    apply contDiff_prod
    intro j _
    exact φ.contDiff.comp ((contDiff_norm_sq ℝ).comp (contDiff_apply ℝ ℂ j))
  have hsupp : Function.support χ ⊆ ball (0 : ComplexVec n) (1 / 2) := by
    intro z hz
    rw [mem_ball_zero_iff, pi_norm_lt_iff (by norm_num)]
    intro j
    have h0 : φ (‖z j‖ ^ 2) ≠ 0 := by
      intro h0
      exact hz (Finset.prod_eq_zero (Finset.mem_univ j) h0)
    have hm : ‖z j‖ ^ 2 ∈ ball (0 : ℝ) (1 / 4) := by
      rw [← φ.support_eq]
      exact h0
    rw [mem_ball_zero_iff, Real.norm_eq_abs, abs_of_nonneg (by positivity)] at hm
    nlinarith [norm_nonneg (z j)]
  have hTsupp2 : tsupport χ ⊆ closedBall 0 (1 / 2) :=
    closure_minimal (hsupp.trans ball_subset_closedBall) isClosed_closedBall
  have hcs : HasCompactSupport χ := (isCompact_closedBall _ _).of_isClosed_subset (isClosed_tsupport _) hTsupp2
  obtain ⟨K, hK⟩ := (hsmooth.continuous_fderiv (by simp)).bounded_above_of_compact_support
    (hcs.fderiv (𝕜 := ℝ))
  refine ⟨χ, 1 / 4, by norm_num, K, hsmooth, fun z => ⟨?_, ?_⟩, fun z hz => ?_, hTsupp2, hK⟩
  · exact Finset.prod_nonneg fun j _ => φ.nonneg
  · exact Finset.prod_le_one₀ (fun j _ => φ.nonneg) fun j _ => φ.le_one
  · apply Finset.prod_eq_one
    intro j _
    apply φ.one_of_mem_closedBall
    rw [mem_closedBall_zero_iff, Real.norm_eq_abs, abs_of_nonneg (by positivity)]
    have hj : ‖z j‖ < 1 / 4 := lt_of_le_of_lt (norm_le_pi_norm z j) (mem_ball_zero_iff.mp hz)
    show ‖z j‖ ^ 2 ≤ 1 / 16
    nlinarith [norm_nonneg (z j)]


theorem cutoff_mul_analytic_properties {n : ℕ} {χ : ComplexVec n → ℝ} {δ K : ℝ} (hχ : ContDiff ℝ ∞ χ)
    (h1 : ∀ z ∈ ball 0 δ, χ z = 1)
    (hsupp : tsupport χ ⊆ closedBall 0 (1 / 2)) (hK : ∀ z, ‖fderiv ℝ χ z‖ ≤ K)
    {H : ComplexVec n → ℂ} {y : ComplexVec n} {ρ : ℝ} (hρ : 0 < ρ) (hH : AnalyticOnNhd ℂ H (ball y ρ)) :
    ContDiff ℝ ∞ (fun z => (χ (ρ⁻¹ • (z - y)) : ℂ) * H z) ∧
    HasCompactSupport (fun z => (χ (ρ⁻¹ • (z - y)) : ℂ) * H z) ∧
    tsupport (fun z => (χ (ρ⁻¹ • (z - y)) : ℂ) * H z) ⊆ closedBall y (ρ / 2) ∧
    (∀ z ∈ ball y (δ * ρ), (χ (ρ⁻¹ • (z - y)) : ℂ) * H z = H z) ∧
    ∀ z, normSq2 (fun j => wirtingerDbar (fun z => (χ (ρ⁻¹ • (z - y)) : ℂ) * H z) z (restrictToVar j)) ≤
      if δ * ρ ≤ ‖z - y‖ ∧ ‖z - y‖ ≤ ρ / 2 then n * K ^ 2 / ρ ^ 2 * ‖H z‖ ^ 2 else 0 := by
  set c : ComplexVec n → ℝ := fun z => χ (ρ⁻¹ • (z - y)) with hc
  set g : ComplexVec n → ℂ := fun z => (c z : ℂ) * H z with hg
  have hnorm : ∀ z, ‖ρ⁻¹ • (z - y)‖ = ‖z - y‖ / ρ := by
    intro z
    rw [norm_smul, Real.norm_eq_abs, abs_inv, abs_of_pos hρ, inv_mul_eq_div]
  have hCutOne : ∀ z ∈ ball y (δ * ρ), c z = 1 := by
    intro z hz
    apply h1
    rw [mem_ball_zero_iff, hnorm, div_lt_iff₀ hρ]
    exact mem_ball_iff_norm.mp hz
  have hSupp5 : Function.support g ⊆ closedBall y (ρ / 2) := by
    intro z hz
    have hcz : c z ≠ 0 := by
      intro h0
      apply hz
      simp [hg, h0]
    have hm : ρ⁻¹ • (z - y) ∈ closedBall (0 : ComplexVec n) (1 / 2) := hsupp (subset_tsupport _ hcz)
    rw [mem_closedBall_zero_iff, hnorm, div_le_iff₀ hρ] at hm
    rw [mem_closedBall_iff_norm]
    linarith
  have hTsupp : tsupport g ⊆ closedBall y (ρ / 2) := closure_minimal hSupp5 isClosed_closedBall
  have hcs : HasCompactSupport g := (isCompact_closedBall _ _).of_isClosed_subset (isClosed_tsupport _) hTsupp
  have hgZero : ∀ z, ρ / 2 < ‖z - y‖ → g =ᶠ[𝓝 z] 0 := by
    intro z hz
    apply notMem_tsupport_iff_eventuallyEq.mp
    intro hm
    have := hTsupp hm
    rw [mem_closedBall_iff_norm] at this
    linarith
  have hcd : ∀ z, HasFDerivAt c ((fderiv ℝ χ (ρ⁻¹ • (z - y))).comp
      (ρ⁻¹ • ContinuousLinearMap.id ℝ (ComplexVec n))) z := by
    intro z
    have hScaleDeriv : HasFDerivAt (fun z : ComplexVec n => ρ⁻¹ • (z - y)) (ρ⁻¹ • ContinuousLinearMap.id ℝ (ComplexVec n)) z :=
      ((hasFDerivAt_id z).sub_const y).const_smul ρ⁻¹
    exact (hχ.differentiable (by simp) _).hasFDerivAt.comp z hScaleDeriv
  have hFderivBound : ∀ z v, |fderiv ℝ c z v| ≤ K / ρ * ‖v‖ := by
    intro z v
    rw [(hcd z).fderiv, ContinuousLinearMap.comp_apply, smul_apply,
      ContinuousLinearMap.id_apply, ← Real.norm_eq_abs]
    calc ‖fderiv ℝ χ (ρ⁻¹ • (z - y)) (ρ⁻¹ • v)‖ ≤ ‖fderiv ℝ χ (ρ⁻¹ • (z - y))‖ * ‖ρ⁻¹ • v‖ :=
          ContinuousLinearMap.le_opNorm _ _
      _ ≤ K * (ρ⁻¹ * ‖v‖) := by
          rw [norm_smul, Real.norm_eq_abs, abs_inv, abs_of_pos hρ]
          exact mul_le_mul_of_nonneg_right (hK _) (by positivity)
      _ = K / ρ * ‖v‖ := by ring
  have hDbarFormula : ∀ z ∈ ball y ρ, ∀ v, wirtingerDbar g z v =
      H z * (((fderiv ℝ c z v : ℝ) : ℂ) + I * ((fderiv ℝ c z (I • v) : ℝ) : ℂ)) / 2 := by
    intro z hz v
    have hHasFDeriv : HasFDerivAt H ((fderiv ℂ H z).restrictScalars ℝ) z :=
      ((hH z hz).differentiableAt.hasFDerivAt).restrictScalars ℝ
    have hcc : HasFDerivAt (fun z => ((c z : ℝ) : ℂ)) (ofRealCLM.comp (fderiv ℝ c z)) z :=
      ofRealCLM.hasFDerivAt.comp z ((hcd z).differentiableAt.hasFDerivAt)
    have hgd := hcc.mul hHasFDeriv
    have hfd : fderiv ℝ g z = ((c z : ℝ) : ℂ) • (fderiv ℂ H z).restrictScalars ℝ +
        H z • ofRealCLM.comp (fderiv ℝ c z) := hgd.fderiv
    simp only [wirtingerDbar, hfd, add_apply, smul_apply, smul_eq_mul,
      ContinuousLinearMap.comp_apply, ContinuousLinearMap.coe_restrictScalars', map_smul, ofRealCLM_apply]
    linear_combination (((c z : ℝ) : ℂ) * fderiv ℂ H z v / 2) * I_mul_I
  have hDbarZeroOutside : ∀ z, ρ / 2 < ‖z - y‖ → ∀ v, wirtingerDbar g z v = 0 := by
    intro z hz v
    have : fderiv ℝ g z = 0 := by
      rw [(hgZero z hz).fderiv_eq]
      exact fderiv_const_apply 0
    simp [wirtingerDbar, this]
  refine ⟨?_, hcs, hTsupp, fun z hz => by
    show ((c z : ℝ) : ℂ) * H z = H z
    rw [hCutOne z hz]
    simp, fun z => ?_⟩
  · rw [contDiff_iff_contDiffAt]
    intro z
    by_cases hz : z ∈ ball y ρ
    · have hContDiffH : ContDiffAt ℝ ∞ H z := ((hH z hz).contDiffAt).restrict_scalars ℝ
      have hc' : ContDiffAt ℝ ∞ (fun z => ((c z : ℝ) : ℂ)) z :=
        (ofRealCLM.contDiff.comp (hχ.comp ((contDiff_id.sub contDiff_const).const_smul ρ⁻¹))).contDiffAt
      exact hc'.mul hContDiffH
    · have : ρ / 2 < ‖z - y‖ := by
        rw [mem_ball_iff_norm, not_lt] at hz
        linarith
      exact contDiffAt_const.congr_of_eventuallyEq (hgZero z this)
  · have hNormSqZero : ∀ f : Fin n → ℂ, (∀ j, f j = 0) → normSq2 f = 0 := by
      intro f hf
      simp [normSq2, hf]
    by_cases hout : ρ / 2 < ‖z - y‖
    · rw [hNormSqZero _ fun j => hDbarZeroOutside z hout _]
      split_ifs <;> [positivity; exact le_rfl]
    have hzMemBall : z ∈ ball y ρ := by
      rw [mem_ball_iff_norm]
      linarith
    by_cases hNear8 : ‖z - y‖ < δ * ρ
    · have hc0 : fderiv ℝ c z = 0 := by
        have : c =ᶠ[𝓝 z] fun _ => 1 :=
          Filter.eventually_of_mem (isOpen_ball.mem_nhds (mem_ball_iff_norm.mpr hNear8)) hCutOne
        rw [this.fderiv_eq]
        exact fderiv_const_apply 1
      rw [hNormSqZero _ fun j => by rw [hDbarFormula z hzMemBall, hc0]; simp]
      split_ifs <;> [positivity; exact le_rfl]
    simp only [not_lt.mp hNear8, not_lt.mp hout, and_self, ↓reduceIte]
    have hK0 : 0 ≤ K := (norm_nonneg _).trans (hK 0)
    have hj : ∀ j, ‖wirtingerDbar g z (restrictToVar j)‖ ≤ ‖H z‖ * (K / ρ) := by
      intro j
      have hax : ‖(restrictToVar j : ComplexVec n)‖ ≤ 1 := by
        refine (pi_norm_le_iff_of_nonneg zero_le_one).mpr fun i => ?_
        by_cases hij : i = j
        · subst hij
          simp [restrictToVar]
        · simp [restrictToVar, hij]
      rw [hDbarFormula z hzMemBall, norm_div, norm_mul, Complex.norm_two]
      have h2 : ‖((fderiv ℝ c z (restrictToVar j) : ℝ) : ℂ) + I * ((fderiv ℝ c z (I • restrictToVar j) : ℝ) : ℂ)‖ ≤
          K / ρ * ‖(restrictToVar j : ComplexVec n)‖ + K / ρ * ‖I • (restrictToVar j : ComplexVec n)‖ := by
        refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
        · rw [Complex.norm_real, Real.norm_eq_abs]
          exact hFderivBound z _
        · rw [norm_mul, Complex.norm_I, one_mul, Complex.norm_real, Real.norm_eq_abs]
          exact hFderivBound z _
      rw [norm_smul, Complex.norm_I, one_mul] at h2
      have hKDivNonneg : 0 ≤ K / ρ := div_nonneg hK0 hρ.le
      have h3 : K / ρ * ‖(restrictToVar j : ComplexVec n)‖ ≤ K / ρ := by
        simpa using mul_le_mul_of_nonneg_left hax hKDivNonneg
      calc ‖H z‖ * ‖((fderiv ℝ c z (restrictToVar j) : ℝ) : ℂ) + I * ((fderiv ℝ c z (I • restrictToVar j) : ℝ) : ℂ)‖ / 2
          ≤ ‖H z‖ * (K / ρ + K / ρ) / 2 := by gcongr; linarith
        _ = ‖H z‖ * (K / ρ) := by ring
    calc normSq2 (fun j => wirtingerDbar g z (restrictToVar j)) = ∑ j : Fin n, ‖wirtingerDbar g z (restrictToVar j)‖ ^ 2 := rfl
      _ ≤ ∑ _j : Fin n, (‖H z‖ * (K / ρ)) ^ 2 := by
          gcongr with j
          exact hj j
      _ = n * K ^ 2 / ρ ^ 2 * ‖H z‖ ^ 2 := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
          field_simp

end ArithmeticCore.Hyperbolic2.BumpCutoffDbarEstimate
