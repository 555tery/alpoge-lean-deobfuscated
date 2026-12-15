/- Reading edition
Uses a projective derivative bound to construct a holomorphic exponential rescaling of a
nonvanishing disc with explicit upper and lower squared norm bounds on a smaller disc.
-/

import P.Hyperbolicity.A.AnalyticImplicationsForPeriodWeights
import P.Hyperbolicity.S.StrictLeviDiskMinimumPrinciple

noncomputable section

open MeasureTheory Metric Set Filter Topology Complex
open scoped ContDiff ComplexOrder

namespace ArithmeticCore.Hyperbolic2.HolomorphicDiscNormalization

private lemma sum_norm_sq_smul11 {N : ℕ} (c : ℂ) (v : ComplexVec N) : normSq2 (c • v) = ‖c‖ ^ 2 * normSq2 v := by
  simp only [normSq2, Pi.smul_apply, smul_eq_mul, norm_mul, mul_pow, Finset.mul_sum]

private lemma analyticAt_sq_norm_comp {N : ℕ} {φ : ℂ → ComplexVec N} {x : ℂ} (hφ : AnalyticAt ℂ φ x) :
    AnalyticAt ℝ (fun y => normSq2 (φ y)) x := by
  unfold normSq2
  refine Finset.analyticAt_fun_sum _ fun i _ => ?_
  have hi : AnalyticAt ℝ (fun y => φ y i) x :=
    ((ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin N => ℂ) i).analyticAt _ |>.comp hφ).restrictScalars
  have hRePart3 : AnalyticAt ℝ (fun y => (φ y i).re) x := (Complex.reCLM.analyticAt _).comp hi
  have hMapAux4 : AnalyticAt ℝ (fun y => (φ y i).im) x := (Complex.imCLM.analyticAt _).comp hi
  have : (fun y => ‖φ y i‖ ^ 2) = fun y => (φ y i).re * (φ y i).re + (φ y i).im * (φ y i).im := by
    funext y; rw [Complex.sq_norm, Complex.normSq_apply]
  rw [this]
  exact (hRePart3.mul hRePart3).add (hMapAux4.mul hMapAux4)

private lemma cont_diff_two_sum_norm_sq {N : ℕ} : ContDiff ℝ 2 (normSq2 : ComplexVec N → ℝ) := by
  unfold normSq2
  refine ContDiff.sum fun i _ => ?_
  exact (contDiff_norm_sq ℝ).comp (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin N => ℂ) i).contDiff

private lemma sum_norm_sq_pos6 {N : ℕ} {v : ComplexVec N} (hWitness : v ≠ 0) : 0 < normSq2 v := by
  obtain ⟨i, hi⟩ : ∃ i, v i ≠ 0 := by
    by_contra h; exact hWitness (funext fun i => by_contra fun hi => h ⟨i, hi⟩)
  unfold normSq2
  exact lt_of_lt_of_le (by positivity) (Finset.single_le_sum (f := fun j => ‖v j‖ ^ 2)
    (fun j _ => by positivity) (Finset.mem_univ i))

private lemma levi_form_sub {f₁ f₂ : ℂ → ℝ} {z : ℂ} (h₁ : ContDiffAt ℝ 2 f₁ z) (h₂ : ContDiffAt ℝ 2 f₂ z)
    (v : ℂ) : leviForm2 (f₁ - f₂) z v = leviForm2 f₁ z v - leviForm2 f₂ z v := by
  have e : fderiv ℝ (f₁ - f₂) =ᶠ[𝓝 z] fderiv ℝ f₁ - fderiv ℝ f₂ := by
    filter_upwards [h₁.eventually (by simp), h₂.eventually (by simp)] with y hy₁ hy₂
    exact fderiv_sub (hy₁.differentiableAt (by norm_num)) (hy₂.differentiableAt (by norm_num))
  have d₁ : DifferentiableAt ℝ (fderiv ℝ f₁) z :=
    (h₁.fderiv_right (m := 1) (by norm_num)).differentiableAt (by norm_num)
  have d₂ : DifferentiableAt ℝ (fderiv ℝ f₂) z :=
    (h₂.fderiv_right (m := 1) (by norm_num)).differentiableAt (by norm_num)
  have : fderiv ℝ (fderiv ℝ (f₁ - f₂)) z = fderiv ℝ (fderiv ℝ f₁) z - fderiv ℝ (fderiv ℝ f₂) z := by
    rw [e.fderiv_eq]; exact fderiv_sub d₁ d₂
  simp only [leviForm2, this]
  simp
  ring

private lemma levi_scaled_shifted_norm_sq (hL : leviFormCalculus) (c d : ℝ) (z : ℂ) :
    leviForm2 ((fun t : ℝ => c * (t - d)) ∘ fun y : ℂ => ‖y‖ ^ 2) z 1 = c := by
  have hOff2 : ContDiffAt ℝ 2 (fun y : ℂ => ‖y‖ ^ 2) z := (contDiff_norm_sq ℝ).contDiffAt
  have hχ : ContDiffAt ℝ 2 (fun t : ℝ => c * (t - d)) (‖z‖ ^ 2) := by fun_prop
  rw [hL.2.2.1 ℂ (fun t : ℝ => c * (t - d)) (fun y : ℂ => ‖y‖ ^ 2) z 1 hOff2 hχ]
  have hd : deriv (fun t : ℝ => c * (t - d)) = fun _ => c := by
    funext t
    have : HasDerivAt (fun t : ℝ => c * (t - d)) (c * 1) t := ((hasDerivAt_id t).sub_const d).const_mul c
    simp [this.deriv]
  have emb : (fun y : ℂ => ‖y‖ ^ 2) = (normSq2 : ComplexVec 1 → ℝ) ∘
      (ContinuousLinearMap.pi fun _ : Fin 1 => ContinuousLinearMap.id ℂ ℂ) := by
    funext y; simp [normSq2]
  have hl : leviForm2 (fun y : ℂ => ‖y‖ ^ 2) z 1 = 1 := by
    rw [emb, hL.2.1 ℂ (ComplexVec 1) normSq2 _ z 1 (cont_diff_two_sum_norm_sq.contDiffAt)
      (ContinuousLinearMap.analyticAt _ _), (hL.2.2.2 1 _ _).1, ContinuousLinearMap.fderiv]
    simp [normSq2]
  rw [hd, hl]
  simp

theorem exists_holomorphic_exp_rescaling (hL : leviFormCalculus) (hG : GramExistenceAndDeterminantChange) (hBallMem5 : AnalyticCircleDecomposition) {N : ℕ}
    {S : Set (ComplexVec N)} (hS : 0 ∉ S) {r R B : ℝ} (hr : 0 < r) (hrR : r < R) (hB : 0 ≤ B) {g : ℂ → ComplexVec N}
    (hg : DifferentiableOn ℂ g (ball 0 R)) (hMapsTo20 : ∀ z ∈ ball (0 : ℂ) R, g z ∈ S)
    (hDerivBound9 : ∀ z ∈ ball (0 : ℂ) R, projectiveMetricSq (g z) (deriv g z) ≤ B) :
    ∃ h : ℂ → ℂ, DifferentiableOn ℂ h (ball 0 r) ∧ (h 0).im = 0 ∧ ∀ z ∈ ball (0 : ℂ) r,
      Real.exp (-(B + 1) * r ^ 2) ≤ normSq2 (exp (h z) • g z) ∧ normSq2 (exp (h z) • g z) ≤ N := by
  have hClosed4 : closedBall (0 : ℂ) r ⊆ ball 0 R := closedBall_subset_ball hrR
  have hgA : AnalyticOnNhd ℂ g (ball 0 R) := hg.analyticOnNhd isOpen_ball
  have hg0 : ∀ z ∈ ball (0 : ℂ) R, g z ≠ 0 := fun z hz h0 => hS (h0 ▸ hMapsTo20 z hz)
  have hgPos : ∀ z ∈ ball (0 : ℂ) R, 0 < normSq2 (g z) := fun z hz => sum_norm_sq_pos6 (hg0 z hz)
  have hrc : (r : ℂ) ≠ 0 := by exact_mod_cast hr.ne'
  set f : ℂ → ℂ := fun ζ => ((-(1 / 2) * Real.log (normSq2 (g ((r : ℂ) * ζ))) : ℝ) : ℂ) with hfDef
  have hmem : ∀ ζ ∈ sphere (0 : ℂ) 1, (r : ℂ) * ζ ∈ ball (0 : ℂ) R := by
    intro ζ hζ
    rw [mem_sphere_zero_iff_norm] at hζ
    rw [mem_ball_zero_iff, norm_mul, hζ, Complex.norm_real, Real.norm_of_nonneg hr.le, mul_one]
    exact hrR
  have hfA : AnalyticOnNhd ℝ f (sphere 0 1) := by
    intro ζ hζ
    have h1 : AnalyticAt ℂ (fun ζ => g ((r : ℂ) * ζ)) ζ :=
      (hgA _ (hmem ζ hζ)).comp (f := fun ζ : ℂ => (r : ℂ) * ζ) (by fun_prop)
    have h3 : AnalyticAt ℝ (fun ζ => Real.log (normSq2 (g ((r : ℂ) * ζ)))) ζ :=
      (_root_.analyticAt_log (hgPos _ (hmem ζ hζ))).comp
        (f := fun ζ => normSq2 (g ((r : ℂ) * ζ))) (analyticAt_sq_norm_comp h1)
    exact (Complex.ofRealCLM.analyticAt _).comp (analyticAt_const.mul h3)
  obtain ⟨a, b, ha, hb, hab⟩ := hBallMem5 f hfA
  set h₀ : ℂ → ℂ := fun z => a (z / r) + b (z / r) with hh₀
  set h : ℂ → ℂ := fun z => h₀ z - ((h₀ 0).im : ℂ) * I with hh
  have hdiff : ∀ z ∈ closedBall (0 : ℂ) r, DifferentiableAt ℂ h z := by
    intro z hz
    have hz' : z / r ∈ closedBall (0 : ℂ) 1 := by
      rw [mem_closedBall_zero_iff] at hz ⊢
      rw [norm_div, Complex.norm_real, Real.norm_of_nonneg hr.le, div_le_one hr]; exact hz
    have hq : DifferentiableAt ℂ (fun z : ℂ => z / r) z := by fun_prop
    exact (((ha _ hz').differentiableAt.comp z hq).add
      ((hb _ hz').differentiableAt.comp z hq)).sub_const _
  have hRePart3 : ∀ z ∈ sphere (0 : ℂ) r, (h z).re = -(1 / 2) * Real.log (normSq2 (g z)) := by
    intro z hz
    have hLt : z / r ∈ sphere (0 : ℂ) 1 := by
      rw [mem_sphere_zero_iff_norm] at hz ⊢
      rw [norm_div, Complex.norm_real, Real.norm_of_nonneg hr.le, hz, div_self hr.ne']
    have e := congrArg Complex.re (hab _ hLt)
    have hZEstimate : (r : ℂ) * (z / r) = z := by field_simp
    simp only [hfDef, hZEstimate, Complex.ofReal_re, Complex.add_re, Complex.star_def,
      Complex.conj_re] at e
    simp only [hh, hh₀, Complex.sub_re, Complex.add_re, Complex.mul_re, Complex.ofReal_re,
      Complex.ofReal_im, Complex.I_re, Complex.I_im]
    linarith
  set G : ℂ → ComplexVec N := fun z => exp (h z) • g z with hGDef
  have hgd : ∀ z ∈ closedBall (0 : ℂ) r, DifferentiableAt ℂ g z := fun z hz =>
    hg.differentiableAt (isOpen_ball.mem_nhds (hClosed4 hz))
  have hG2 : ∀ z ∈ closedBall (0 : ℂ) r, DifferentiableAt ℂ G z := fun z hz =>
    ((hdiff z hz).cexp).smul (hgd z hz)
  have hGDiff : DifferentiableOn ℂ G (ball 0 r) := fun z hz =>
    (hG2 z (ball_subset_closedBall hz)).differentiableWithinAt
  have hNormSqG2 : ∀ z, normSq2 (G z) = Real.exp (2 * (h z).re) * normSq2 (g z) := by
    intro z
    rw [hGDef, sum_norm_sq_smul11, Complex.norm_exp, ← Real.exp_nat_mul]
    norm_num
  have hGPos : ∀ z ∈ closedBall (0 : ℂ) r, 0 < normSq2 (G z) := fun z hz => by
    rw [hNormSqG2]; exact mul_pos (Real.exp_pos _) (hgPos z (hClosed4 hz))
  have hSphereBound : ∀ z ∈ sphere (0 : ℂ) r, normSq2 (G z) = 1 := by
    intro z hz
    have hp := hgPos z (hClosed4 (sphere_subset_closedBall hz))
    rw [hNormSqG2, hRePart3 z hz, show 2 * (-(1 / 2) * Real.log (normSq2 (g z))) = -Real.log (normSq2 (g z)) by ring,
      Real.exp_neg, Real.exp_log hp, inv_mul_cancel₀ hp.ne']
  have hCoord : ∀ i, ∀ z ∈ ball (0 : ℂ) r, ‖G z i‖ ≤ 1 := by
    intro i z hz
    have hD : DiffContOnCl ℂ (fun z => G z i) (ball 0 r) := by
      apply DifferentiableOn.diffContOnCl
      rw [closure_ball 0 hr.ne']
      intro w hw
      exact (differentiableAt_pi.1 (hG2 w hw) i).differentiableWithinAt
    refine Complex.norm_le_of_forall_mem_frontier_norm_le isBounded_ball hD (fun w hw => ?_)
      (subset_closure hz)
    rw [frontier_ball 0 hr.ne'] at hw
    have h1 : ‖G w i‖ ^ 2 ≤ normSq2 (G w) := Finset.single_le_sum (f := fun j => ‖G w j‖ ^ 2)
      (fun j _ => by positivity) (Finset.mem_univ i)
    rw [hSphereBound w hw] at h1
    nlinarith [norm_nonneg (G w i)]
  set v : ℂ → ℝ := (fun z => Real.log (normSq2 (G z))) -
    ((fun t : ℝ => (B + 1) * (t - r ^ 2)) ∘ fun y : ℂ => ‖y‖ ^ 2) with hvDef2
  have hSection : ∀ z, ContDiffAt ℝ 2 ((fun t : ℝ => (B + 1) * (t - r ^ 2)) ∘ fun y : ℂ => ‖y‖ ^ 2) z :=
    fun z => ((contDiff_const.mul (contDiff_id.sub contDiff_const)).comp (contDiff_norm_sq ℝ)).contDiffAt
  have hAbsBound : ∀ z ∈ ball (0 : ℂ) r, ContDiffAt ℝ 2 (fun z => Real.log (normSq2 (G z))) z := by
    intro z hz
    have hGRegular2 : ContDiffAt ℝ 2 G z :=
      ((hGDiff.contDiffOn isOpen_ball).contDiffAt (isOpen_ball.mem_nhds hz)).restrict_scalars ℝ
    exact (cont_diff_two_sum_norm_sq.contDiffAt.comp z hGRegular2).log (hGPos z (ball_subset_closedBall hz)).ne'
  have hvc : ∀ z ∈ ball (0 : ℂ) r, ContDiffAt ℝ 2 v z := fun z hz => (hAbsBound z hz).sub (hSection z)
  have hneg : ∀ z ∈ ball (0 : ℂ) r, leviForm2 v z 1 < 0 := by
    intro z hz
    have hz' := ball_subset_closedBall hz
    have hGNe : G z ≠ 0 := fun h0 => by simpa [h0, normSq2] using hGPos z hz'
    rw [hvDef2, levi_form_sub (hAbsBound z hz) (hSection z), levi_scaled_shifted_norm_sq hL]
    have hcBound3 : ContDiffAt ℝ 2 (fun w : ComplexVec N => Real.log (normSq2 w)) (G z) :=
      cont_diff_two_sum_norm_sq.contDiffAt.log (hGPos z hz').ne'
    have hGAnalytic : AnalyticAt ℂ G z := hGDiff.analyticOnNhd isOpen_ball z hz
    have e1 := hL.2.1 ℂ (ComplexVec N) (fun w : ComplexVec N => Real.log (normSq2 w)) G z 1 hcBound3 hGAnalytic
    have e2 := (((hG N 0).2 (G z) hGNe).2 (fderiv ℂ G z 1)).1
    have hDerivative : HasDerivAt G (exp (h z) • deriv g z + (exp (h z) * deriv h z) • g z) z :=
      ((hdiff z hz').hasDerivAt.cexp).smul (hgd z hz').hasDerivAt
    have e3 : fderiv ℂ G z 1 = exp (h z) • deriv g z + (exp (h z) * deriv h z) • g z :=
      hDerivative.deriv
    have hEstimate12 := (((hG N 0).2 (g z) (hg0 z (hClosed4 hz'))).2 (deriv g z)).2.2.2 (exp (h z))
      (exp (h z) * deriv h z) (exp_ne_zero _)
    have hRelBound : leviForm2 (fun z => Real.log (normSq2 (G z))) z 1 = projectiveMetricSq (g z) (deriv g z) := by
      change leviForm2 ((fun w : ComplexVec N => Real.log (normSq2 w)) ∘ G) z 1 = _
      rw [e1, e2, e3]; exact hEstimate12
    rw [hRelBound]
    linarith [hDerivBound9 z (hClosed4 hz')]
  have hBounded3 : ∀ z ∈ sphere (0 : ℂ) r, 0 ≤ v z := by
    intro z hz
    have hn : ‖z‖ = r := by simpa using hz
    simp [hvDef2, hSphereBound z hz, hn]
  have hcont : ContinuousOn v (closedBall 0 r) := by
    have hGRegular2 : ContinuousOn G (closedBall 0 r) := fun z hz => (hG2 z hz).continuousAt.continuousWithinAt
    refine ContinuousOn.sub ?_ ?_
    · exact ((cont_diff_two_sum_norm_sq.continuous.comp_continuousOn hGRegular2)).log (fun z hz => (hGPos z hz).ne')
    · exact ((continuous_const.mul (continuous_id.sub continuous_const)).comp
        (continuous_norm.pow 2)).continuousOn
  have hMin2 := StrictDiskMinimumPrinciple.nonneg_on_disk_of_levi_neg hvc hcont hneg hBounded3
  refine ⟨h, fun z hz => (hdiff z (ball_subset_closedBall hz)).differentiableWithinAt, by simp [hh],
    fun z hz => ⟨?_, ?_⟩⟩
  · have hz' := ball_subset_closedBall hz
    have h0 := hMin2 z hz'
    simp only [hvDef2, Pi.sub_apply, Function.comp_apply] at h0
    have hle : -(B + 1) * r ^ 2 ≤ Real.log (normSq2 (G z)) := by nlinarith [norm_nonneg z]
    calc Real.exp (-(B + 1) * r ^ 2) ≤ Real.exp (Real.log (normSq2 (G z))) := Real.exp_le_exp.2 hle
      _ = normSq2 (G z) := Real.exp_log (hGPos z hz')
  · change normSq2 (G z) ≤ N
    unfold normSq2
    calc ∑ i, ‖G z i‖ ^ 2 ≤ ∑ _i : Fin N, (1 : ℝ) :=
          Finset.sum_le_sum fun i _ => pow_le_one₀ (norm_nonneg _) (hCoord i z hz)
      _ = N := by simp

end ArithmeticCore.Hyperbolic2.HolomorphicDiscNormalization
