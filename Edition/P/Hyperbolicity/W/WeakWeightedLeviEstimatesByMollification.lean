/- Reading edition
Uses convolution to approximate weak divergence and antisymmetric derivative identities by
smooth ones and controls differences of the weighted quadratic integrands.
-/

import P.Hyperbolicity.A.AnalyticImplicationsForPeriodWeights
import P.Hyperbolicity.W.WirtingerDerivativesOfConvolutions
import P.Hyperbolicity.Q.QuadraticFunctionalPointwiseBound
import P.Hyperbolicity.L.L2MollifierConvergence

noncomputable section

namespace ArithmeticCore.Hyperbolic2

open MeasureTheory Metric Set Filter Topology Complex ContinuousLinearMap
open scoped ContDiff Convolution

private abbrev FormDataIndex (n : ℕ) : Type := Fin n ⊕ Unit ⊕ Fin n × Fin n

private def hIntIndicator (n k : ℕ) : ContDiffBump (0 : ComplexVec n) where
  rIn := 1 / (k + 2)
  rOut := 2 / (k + 2)
  rIn_pos := by positivity
  rIn_lt_rOut := by gcongr; norm_num

private def mollify3 {n : ℕ} (k : ℕ) (f : ComplexVec n → ℂ) : ComplexVec n → ℂ :=
  (hIntIndicator n k).normed volume ⋆[lsmul ℝ ℝ, volume] f

private lemma mollifier_outer_radius_le_one {n : ℕ} (k : ℕ) : (hIntIndicator n k).rOut ≤ 1 := by
  show 2 / ((k : ℝ) + 2) ≤ 1
  rw [div_le_one (by positivity)]
  linarith [(Nat.cast_nonneg k : (0 : ℝ) ≤ k)]

private lemma mollifier_zero_of_one_le_norm {n : ℕ} (k : ℕ) (t : ComplexVec n) (ht : 1 ≤ ‖t‖) :
    (hIntIndicator n k).normed volume t = 0 := by
  have h : t ∉ Function.support ((hIntIndicator n k).normed volume) := by
    rw [ContDiffBump.support_normed_eq, mem_ball_zero_iff, not_lt]
    exact (mollifier_outer_radius_le_one k).trans ht
  simpa using h

private lemma mollify_zero_outside_enlarged_ball {n : ℕ} {f : ComplexVec n → ℂ} {R : ℝ} (hf : ∀ x : ComplexVec n, R < ‖x‖ → f x = 0)
    (k : ℕ) (y : ComplexVec n) (hy : R + 1 < ‖y‖) : mollify3 k f y = 0 :=
  WirtingerConvolution.convolution_eq_zero_of_norm_gt (mollifier_zero_of_one_le_norm k) hf y hy

private lemma mollify_is_test_function {n : ℕ} {f : ComplexVec n → ℂ} {R : ℝ} (hf : ∀ x : ComplexVec n, R < ‖x‖ → f x = 0)
    (hl : LocallyIntegrable f volume) (k : ℕ) : isTestFunctionOn univ (mollify3 k f) := by
  refine ⟨WirtingerConvolution.contDiff_convolution2 ((hIntIndicator n k).contDiff_normed (μ := volume))
    ((hIntIndicator n k).hasCompactSupport_normed (μ := volume)) hl, ?_, subset_univ _⟩
  refine HasCompactSupport.intro (isCompact_closedBall 0 (R + 1)) fun y hy => ?_
  exact mollify_zero_outside_enlarged_ball hf k y (by simpa using hy)

private lemma mollify_tendsto_L2 {n : ℕ} {f : ComplexVec n → ℂ} (hf : MemLp f 2) :
    Tendsto (fun k => eLpNorm (fun y => mollify3 k f y - f y) 2 volume) atTop (𝓝 0) := by
  refine L2MollifierConvergence.tendsto_bump_conv_L2 (K := 2) ?_ (fun k => ?_) hf
  · have : Tendsto (fun k : ℕ => (2 : ℝ) / ((k : ℝ) + 2)) atTop (𝓝 0) := by
      refine tendsto_const_nhds.div_atTop ?_
      exact tendsto_atTop_add_const_right _ 2 tendsto_natCast_atTop_atTop
    exact this
  · show 2 / ((k : ℝ) + 2) ≤ 2 * (1 / ((k : ℝ) + 2))
    rw [mul_one_div]

private lemma mollify_weak_complex_divergence {n : ℕ} {α : Fin n → ComplexVec n → ℂ} {β : ComplexVec n → ℂ}
    (hα : ∀ j, LocallyIntegrable (α j) volume)
    (hw : ∀ θ, isTestFunctionOn univ θ → ∫ y, β y * θ y = -∫ y, ∑ j, α j y * exists_conjugating θ y (restrictToVar j))
    (k : ℕ) (y : ComplexVec n) : ∑ j, exists_conjugating (mollify3 k (α j)) y (restrictToVar j) = mollify3 k β y := by
  have hθ := WirtingerConvolution.isTestFunctionOn_kernel_sub ((hIntIndicator n k).contDiff_normed (μ := volume))
    ((hIntIndicator n k).hasCompactSupport_normed (μ := volume)) y
  simp only [mollify3, WirtingerConvolution.wirtingerDz_convolution ((hIntIndicator n k).contDiff_normed (μ := volume))
    ((hIntIndicator n k).hasCompactSupport_normed (μ := volume)) (hα _), WirtingerConvolution.convolution_eq_integral_mul_kernel,
    hw _ hθ]
  rw [integral_finsetSum _ fun j _ => WirtingerConvolution.integrable_mul_dz_test (hα j) hθ _,
    Finset.sum_neg_distrib]

private lemma mollify_weak_dbar_difference {n : ℕ} {α : Fin n → ComplexVec n → ℂ} {g : ComplexVec n → ℂ} {j l : Fin n}
    (hα : ∀ j, LocallyIntegrable (α j) volume)
    (hw : ∀ θ, isTestFunctionOn univ θ → ∫ y, g y * θ y = -∫ y, (α l y * wirtingerDbar θ y (restrictToVar j) - α j y * wirtingerDbar θ y (restrictToVar l)))
    (k : ℕ) (y : ComplexVec n) :
    wirtingerDbar (mollify3 k (α l)) y (restrictToVar j) - wirtingerDbar (mollify3 k (α j)) y (restrictToVar l) = mollify3 k g y := by
  have hθ := WirtingerConvolution.isTestFunctionOn_kernel_sub ((hIntIndicator n k).contDiff_normed (μ := volume))
    ((hIntIndicator n k).hasCompactSupport_normed (μ := volume)) y
  simp only [mollify3, WirtingerConvolution.wirtingerDbar_convolution ((hIntIndicator n k).contDiff_normed (μ := volume))
    ((hIntIndicator n k).hasCompactSupport_normed (μ := volume)) (hα _), WirtingerConvolution.convolution_eq_integral_mul_kernel,
    hw _ hθ]
  rw [integral_sub (WirtingerConvolution.integrable_mul_test_function_deriv (hα l) hθ _)
    (WirtingerConvolution.integrable_mul_test_function_deriv (hα j) hθ _)]
  ring

private lemma abs_bilinear_diag_sub_le {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] (B : E →L[ℝ] E →L[ℝ] ℝ)
    (a b : E) : |B a a - B b b| ≤ ‖B‖ * (‖a - b‖ * (‖a‖ + ‖b‖)) := by
  have h : B a a - B b b = B (a - b) a + B b (a - b) := by simp only [map_sub, sub_apply]; ring
  rw [h]
  calc |B (a - b) a + B b (a - b)| ≤ |B (a - b) a| + |B b (a - b)| := abs_add_le _ _
    _ ≤ ‖B‖ * ‖a - b‖ * ‖a‖ + ‖B‖ * ‖b‖ * ‖a - b‖ := by
        gcongr
        · exact (Real.norm_eq_abs _).symm.le.trans (B.le_opNorm₂ _ _)
        · exact (Real.norm_eq_abs _).symm.le.trans (B.le_opNorm₂ _ _)
    _ = ‖B‖ * (‖a - b‖ * (‖a‖ + ‖b‖)) := by ring

private lemma abs_norm_sq_sub_norm_sq_le (p q : ℂ) : |‖p‖ ^ 2 - ‖q‖ ^ 2| ≤ ‖p - q‖ * (‖p‖ + ‖q‖) := by
  have h : ‖p‖ ^ 2 - ‖q‖ ^ 2 = (‖p‖ - ‖q‖) * (‖p‖ + ‖q‖) := by ring
  rw [h, abs_mul, abs_of_nonneg (by positivity : (0 : ℝ) ≤ ‖p‖ + ‖q‖)]
  gcongr
  exact abs_norm_sub_norm_le p q

private def weightedLeviIntegrand {n : ℕ} (φ : ComplexVec n → ℝ) (y : ComplexVec n) (w : FormDataIndex n → ℂ) : ℝ :=
  leviForm2 φ y (fun j => w (Sum.inl j)) * Real.exp (-φ y)

private def weightedDerivativeIntegrand {n : ℕ} (φ : ComplexVec n → ℝ) (y : ComplexVec n) (w : FormDataIndex n → ℂ) : ℝ :=
  (‖w (Sum.inr (Sum.inl ())) - ∑ j, exists_conjugating (fun z => (φ z : ℂ)) y (restrictToVar j) * w (Sum.inl j)‖ ^ 2 +
    (∑ j, ∑ l, ‖w (Sum.inr (Sum.inr (j, l)))‖ ^ 2) / 2) * Real.exp (-φ y)

private def minimalComponents {n : ℕ} (α : Fin n → ComplexVec n → ℂ) (β : ComplexVec n → ℂ) (γ : Fin n → Fin n → ComplexVec n → ℂ)
    (y : ComplexVec n) : FormDataIndex n → ℂ :=
  Sum.elim (fun j => α j y) (Sum.elim (fun _ => β y) (fun p => γ p.1 p.2 y))

private lemma abs_levi_form_sub_le {n : ℕ} (f : ComplexVec n → ℝ) (y a b : ComplexVec n) :
    |leviForm2 f y a - leviForm2 f y b| ≤ ‖fderiv ℝ (fderiv ℝ f) y‖ / 2 * (‖a - b‖ * (‖a‖ + ‖b‖)) := by
  set B := fderiv ℝ (fderiv ℝ f) y
  have hI : ∀ x : ComplexVec n, ‖I • x‖ = ‖x‖ := fun x => by rw [norm_smul, Complex.norm_I, one_mul]
  have h1 := abs_bilinear_diag_sub_le B a b
  have h2 := abs_bilinear_diag_sub_le B (I • a) (I • b)
  rw [← smul_sub, hI, hI, hI] at h2
  have h : leviForm2 f y a - leviForm2 f y b = ((B a a - B b b) + (B (I • a) (I • a) - B (I • b) (I • b))) / 4 := by
    simp only [leviForm2, B]; ring
  rw [h, abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 4)]
  calc |B a a - B b b + (B (I • a) (I • a) - B (I • b) (I • b))| / 4
      ≤ (|B a a - B b b| + |B (I • a) (I • a) - B (I • b) (I • b)|) / 4 := by
        gcongr; exact abs_add_le _ _
    _ ≤ (‖B‖ * (‖a - b‖ * (‖a‖ + ‖b‖)) + ‖B‖ * (‖a - b‖ * (‖a‖ + ‖b‖))) / 4 := by gcongr
    _ = ‖B‖ / 2 * (‖a - b‖ * (‖a‖ + ‖b‖)) := by ring

private lemma norm_comp_inl_le {n : ℕ} (w : FormDataIndex n → ℂ) : ‖fun j => w (Sum.inl j)‖ ≤ ‖w‖ :=
  (pi_norm_le_iff_of_nonneg (norm_nonneg w)).2 fun j => norm_le_pi_norm w (Sum.inl j)

private lemma norm_corrected_divergence_le2 {n : ℕ} (d : Fin n → ℂ) (w : FormDataIndex n → ℂ) :
    ‖w (Sum.inr (Sum.inl ())) - ∑ j, d j * w (Sum.inl j)‖ ≤ (1 + ∑ j, ‖d j‖) * ‖w‖ := by
  calc ‖w (Sum.inr (Sum.inl ())) - ∑ j, d j * w (Sum.inl j)‖
      ≤ ‖w (Sum.inr (Sum.inl ()))‖ + ∑ j, ‖d j‖ * ‖w (Sum.inl j)‖ := by
        refine (norm_sub_le _ _).trans (add_le_add le_rfl ((norm_sum_le _ _).trans ?_))
        simp only [norm_mul, le_refl]
    _ ≤ ‖w‖ + ∑ j, ‖d j‖ * ‖w‖ := by
        gcongr with j
        · exact norm_le_pi_norm w _
        · exact norm_le_pi_norm w _
    _ = (1 + ∑ j, ‖d j‖) * ‖w‖ := by rw [← Finset.sum_mul]; ring

private lemma weighted_derivative_integrand_diff_le {n : ℕ} (φ : ComplexVec n → ℝ) (y : ComplexVec n) (a b : FormDataIndex n → ℂ) :
    |weightedDerivativeIntegrand φ y a - weightedDerivativeIntegrand φ y b| ≤ ((1 + ∑ j, ‖exists_conjugating (fun z => (φ z : ℂ)) y (restrictToVar j)‖) ^ 2 +
      (n : ℝ) * n / 2) * Real.exp (-φ y) * (‖a - b‖ * (‖a‖ + ‖b‖)) := by
  set d : Fin n → ℂ := fun j => exists_conjugating (fun z => (φ z : ℂ)) y (restrictToVar j)
  set S := ∑ j, ‖d j‖
  set L : (FormDataIndex n → ℂ) → ℂ := fun w => w (Sum.inr (Sum.inl ())) - ∑ j, d j * w (Sum.inl j)
  have hL : L a - L b = L (a - b) := by
    simp only [L, Pi.sub_apply, mul_sub, Finset.sum_sub_distrib]; ring
  have hS : 0 ≤ S := Finset.sum_nonneg fun j _ => norm_nonneg _
  have hX : |‖L a‖ ^ 2 - ‖L b‖ ^ 2| ≤ (1 + S) ^ 2 * (‖a - b‖ * (‖a‖ + ‖b‖)) := by
    refine (abs_norm_sq_sub_norm_sq_le _ _).trans ?_
    rw [hL]
    calc ‖L (a - b)‖ * (‖L a‖ + ‖L b‖) ≤ ((1 + S) * ‖a - b‖) * ((1 + S) * ‖a‖ + (1 + S) * ‖b‖) := by
          gcongr
          · exact norm_corrected_divergence_le2 d _
          · exact norm_corrected_divergence_le2 d _
          · exact norm_corrected_divergence_le2 d _
      _ = (1 + S) ^ 2 * (‖a - b‖ * (‖a‖ + ‖b‖)) := by ring
  have hY : |∑ j, ∑ l, (‖a (Sum.inr (Sum.inr (j, l)))‖ ^ 2 - ‖b (Sum.inr (Sum.inr (j, l)))‖ ^ 2)| ≤
      (n : ℝ) * n * (‖a - b‖ * (‖a‖ + ‖b‖)) := by
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    calc ∑ j, |∑ l, (‖a (Sum.inr (Sum.inr (j, l)))‖ ^ 2 - ‖b (Sum.inr (Sum.inr (j, l)))‖ ^ 2)|
        ≤ ∑ j : Fin n, ∑ l : Fin n, ‖a - b‖ * (‖a‖ + ‖b‖) := by
          gcongr with j
          refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun l _ => ?_)
          refine (abs_norm_sq_sub_norm_sq_le _ _).trans ?_
          gcongr
          · exact norm_le_pi_norm (a - b) _
          · exact norm_le_pi_norm a _
          · exact norm_le_pi_norm b _
      _ = (n : ℝ) * n * (‖a - b‖ * (‖a‖ + ‖b‖)) := by simp [Finset.sum_const]; ring
  have h : weightedDerivativeIntegrand φ y a - weightedDerivativeIntegrand φ y b = ((‖L a‖ ^ 2 - ‖L b‖ ^ 2) +
      (∑ j, ∑ l, (‖a (Sum.inr (Sum.inr (j, l)))‖ ^ 2 - ‖b (Sum.inr (Sum.inr (j, l)))‖ ^ 2)) / 2) *
        Real.exp (-φ y) := by
    simp only [weightedDerivativeIntegrand, L, d, Finset.sum_sub_distrib]; ring
  rw [h, abs_mul, abs_of_pos (Real.exp_pos _)]
  have hp : 0 ≤ ‖a - b‖ * (‖a‖ + ‖b‖) := by positivity
  calc |‖L a‖ ^ 2 - ‖L b‖ ^ 2 + (∑ j, ∑ l, (‖a (Sum.inr (Sum.inr (j, l)))‖ ^ 2 -
        ‖b (Sum.inr (Sum.inr (j, l)))‖ ^ 2)) / 2| * Real.exp (-φ y)
      ≤ ((1 + S) ^ 2 * (‖a - b‖ * (‖a‖ + ‖b‖)) + (n : ℝ) * n * (‖a - b‖ * (‖a‖ + ‖b‖)) / 2) *
          Real.exp (-φ y) := by
        gcongr
        refine (abs_add_le _ _).trans (add_le_add hX ?_)
        rw [abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
        gcongr
    _ = ((1 + S) ^ 2 + (n : ℝ) * n / 2) * Real.exp (-φ y) * (‖a - b‖ * (‖a‖ + ‖b‖)) := by ring

private lemma weighted_levi_integrand_zero {n : ℕ} (φ : ComplexVec n → ℝ) (y : ComplexVec n) : weightedLeviIntegrand φ y 0 = 0 := by
  have h : (fun j : Fin n => (0 : FormDataIndex n → ℂ) (Sum.inl j)) = 0 := rfl
  simp only [weightedLeviIntegrand, h, leviForm2, smul_zero, map_zero, add_zero, zero_div, zero_mul]

private lemma weighted_derivative_integrand_zero {n : ℕ} (φ : ComplexVec n → ℝ) (y : ComplexVec n) : weightedDerivativeIntegrand φ y 0 = 0 := by
  simp [weightedDerivativeIntegrand]

theorem weak_weighted_estimate_by_mollifying : BaseWithAuxiliaryInputStep := by
  intro _ hRestriction3 n φ α β γ R hφ hα hβ hγ hsupp hAuxEstimate14
  have hLeftConstraint2 : ∀ j, LocallyIntegrable (α j) volume := fun j => (hα j).locallyIntegrable (by norm_num)
  have hBetaAux4 : LocallyIntegrable β volume := hβ.locallyIntegrable (by norm_num)
  have hCoordNe4 : ∀ j l, LocallyIntegrable (γ j l) volume := fun j l => (hγ j l).locallyIntegrable (by norm_num)
  have hVanish7 : ∀ x : ComplexVec n, R < ‖x‖ → β x = 0 := fun x hx => (hsupp x hx).1
  have hRewriteAux : ∀ j, ∀ x : ComplexVec n, R < ‖x‖ → α j x = 0 := fun j x hx => ((hsupp x hx).2 j).1
  have hGammaZ : ∀ j l, ∀ x : ComplexVec n, R < ‖x‖ → γ j l x = 0 := fun j l x hx => ((hsupp x hx).2 j).2 l
  set u : ℕ → ComplexVec n → FormDataIndex n → ℂ := fun k =>
    minimalComponents (fun j => mollify3 k (α j)) (mollify3 k β) (fun j l => mollify3 k (γ j l))
  set v : ComplexVec n → FormDataIndex n → ℂ := minimalComponents α β γ
  have hk : ∀ k, ∫ y, weightedLeviIntegrand φ y (u k y) ≤ ∫ y, weightedDerivativeIntegrand φ y (u k y) := by
    intro k
    have h := hRestriction3 n φ (fun j => mollify3 k (α j)) hφ (fun j => mollify_is_test_function (hRewriteAux j) (hLeftConstraint2 j) k)
    have hd : ∀ j l y, wirtingerDbar (mollify3 k (α l)) y (restrictToVar j) - wirtingerDbar (mollify3 k (α j)) y (restrictToVar l) =
        mollify3 k (γ j l) y := fun j l y => mollify_weak_dbar_difference hLeftConstraint2 (fun θ hθ => (hAuxEstimate14 θ hθ).2 j l) k y
    have hs : ∀ y, ∑ j, exists_conjugating (mollify3 k (α j)) y (restrictToVar j) = mollify3 k β y :=
      mollify_weak_complex_divergence hLeftConstraint2 (fun θ hθ => (hAuxEstimate14 θ hθ).1) k
    simp only [Finset.sum_sub_distrib, hs, hd] at h
    exact h
  have hφ2 : Continuous (fderiv ℝ (fderiv ℝ φ)) :=
    (hφ.fderiv_right (m := 1) (by norm_num)).continuous_fderiv one_ne_zero
  have hφc : Continuous (fderiv ℝ (fun z => (φ z : ℂ))) :=
    (ofRealCLM.contDiff.comp hφ).continuous_fderiv (by simp)
  have hdc : ∀ j, Continuous fun y => exists_conjugating (fun z => (φ z : ℂ)) y (restrictToVar j) := fun j => by
    unfold exists_conjugating; fun_prop
  set K : Set (ComplexVec n) := closedBall 0 (R + 1)
  have hKc : IsCompact K := isCompact_closedBall 0 (R + 1)
  have hPhiNonneg := hφ.continuous
  obtain ⟨M, hM⟩ := hKc.exists_bound_of_continuousOn
    (f := fun y => ‖fderiv ℝ (fderiv ℝ φ) y‖ * Real.exp (-φ y)) (by fun_prop)
  obtain ⟨N, hN⟩ := hKc.exists_bound_of_continuousOn
    (f := fun y => ((1 + ∑ j, ‖exists_conjugating (fun z => (φ z : ℂ)) y (restrictToVar j)‖) ^ 2 + (n : ℝ) * n / 2) *
      Real.exp (-φ y)) (by fun_prop)
  have hAdjoinAux : ∀ k, ∀ y ∉ K, u k y = 0 := fun k y hy => by
    have hy' : R + 1 < ‖y‖ := by simpa [K] using hy
    funext i
    rcases i with j | ⟨⟩ | ⟨j, l⟩
    · exact mollify_zero_outside_enlarged_ball (hRewriteAux j) k y hy'
    · exact mollify_zero_outside_enlarged_ball hVanish7 k y hy'
    · exact mollify_zero_outside_enlarged_ball (hGammaZ j l) k y hy'
  have hVControl : ∀ y ∉ K, v y = 0 := fun y hy => by
    have hy' : R < ‖y‖ := by have : R + 1 < ‖y‖ := by simpa [K] using hy
                             linarith
    funext i
    rcases i with j | ⟨⟩ | ⟨j, l⟩
    · exact hRewriteAux j y hy'
    · exact hVanish7 y hy'
    · exact hGammaZ j l y hy'
  have hu : ∀ k i, MemLp (fun y => u k y i) 2 := fun k i => by
    rcases i with j | ⟨⟩ | ⟨j, l⟩
    · exact L2MollifierConvergence.memLp_bump_conv _ (hα j)
    · exact L2MollifierConvergence.memLp_bump_conv _ hβ
    · exact L2MollifierConvergence.memLp_bump_conv _ (hγ j l)
  have hWitness : ∀ i, MemLp (fun y => v y i) 2 := fun i => by
    rcases i with j | ⟨⟩ | ⟨j, l⟩
    · exact hα j
    · exact hβ
    · exact hγ j l
  have hlim : ∀ i, Tendsto (fun k => eLpNorm (fun y => u k y i - v y i) 2 volume) atTop (𝓝 0) := by
    intro i
    rcases i with j | ⟨⟩ | ⟨j, l⟩
    · exact mollify_tendsto_L2 (hα j)
    · exact mollify_tendsto_L2 hβ
    · exact mollify_tendsto_L2 (hγ j l)
  have hL : Tendsto (fun k => ∫ y, weightedLeviIntegrand φ y (u k y)) atTop (𝓝 (∫ y, weightedLeviIntegrand φ y (v y))) := by
    refine QuadraticFunctionalContinuity.tendsto_integral_of_L2_convergence _ ?_ K (M / 2) (fun y hy a b => ?_)
      (weighted_levi_integrand_zero φ) hu hWitness hAdjoinAux hVControl hlim
    · unfold weightedLeviIntegrand leviForm2; fun_prop
    · have hB := hM y hy
      rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)] at hB
      simp only [weightedLeviIntegrand]
      rw [← sub_mul, abs_mul, abs_of_pos (Real.exp_pos _)]
      calc |leviForm2 φ y (fun j => a (Sum.inl j)) - leviForm2 φ y (fun j => b (Sum.inl j))| * Real.exp (-φ y)
          ≤ ‖fderiv ℝ (fderiv ℝ φ) y‖ / 2 * (‖(fun j => a (Sum.inl j)) - fun j => b (Sum.inl j)‖ *
              (‖fun j => a (Sum.inl j)‖ + ‖fun j => b (Sum.inl j)‖)) * Real.exp (-φ y) := by
            gcongr; exact abs_levi_form_sub_le φ y _ _
        _ ≤ ‖fderiv ℝ (fderiv ℝ φ) y‖ / 2 * (‖a - b‖ * (‖a‖ + ‖b‖)) * Real.exp (-φ y) := by
            gcongr
            · exact norm_comp_inl_le (a - b)
            · exact norm_comp_inl_le a
            · exact norm_comp_inl_le b
        _ = ‖fderiv ℝ (fderiv ℝ φ) y‖ * Real.exp (-φ y) / 2 * (‖a - b‖ * (‖a‖ + ‖b‖)) := by ring
        _ ≤ M / 2 * (‖a - b‖ * (‖a‖ + ‖b‖)) := by gcongr
  have hR : Tendsto (fun k => ∫ y, weightedDerivativeIntegrand φ y (u k y)) atTop (𝓝 (∫ y, weightedDerivativeIntegrand φ y (v y))) := by
    refine QuadraticFunctionalContinuity.tendsto_integral_of_L2_convergence _ ?_ K N (fun y hy a b => ?_)
      (weighted_derivative_integrand_zero φ) hu hWitness hAdjoinAux hVControl hlim
    · have := hdc; unfold weightedDerivativeIntegrand; fun_prop
    · refine (weighted_derivative_integrand_diff_le φ y a b).trans ?_
      have hB := hN y hy
      rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)] at hB
      gcongr
  exact le_of_tendsto_of_tendsto' hL hR hk

end ArithmeticCore.Hyperbolic2
