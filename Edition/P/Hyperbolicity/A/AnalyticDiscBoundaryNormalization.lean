/- Reading edition
Constructs an analytic exponential rescaling giving unit boundary norm and decomposes the
original disc energy into normalized energy and the exponent’s Dirichlet integral.
-/

import P.Hyperbolicity.A.AnalyticImplicationsForPeriodWeights

noncomputable section

open MeasureTheory Metric Set Filter Topology Complex
open scoped ContDiff ComplexOrder ComplexConjugate

namespace ArithmeticCore.Hyperbolic2

variable {N : ℕ}

private lemma sq_norm_le_dim_mul_norm_sq2 (v : ComplexVec N) : normSq2 v ≤ N * ‖v‖ ^ 2 := by
  unfold normSq2
  calc ∑ i, ‖v i‖ ^ 2 ≤ ∑ _i : Fin N, ‖v‖ ^ 2 :=
        Finset.sum_le_sum fun i _ => pow_le_pow_left₀ (norm_nonneg _) (norm_le_pi_norm v i) 2
    _ = N * ‖v‖ ^ 2 := by simp

private lemma one_le_sq_norm_mul_of_dot_eq_one (u v : ComplexVec N) (h : u ⬝ᵥ v = 1) : 1 ≤ normSq2 u * normSq2 v := by
  have h1 : (1 : ℝ) ≤ ∑ i, ‖u i‖ * ‖v i‖ := by
    calc (1 : ℝ) = ‖u ⬝ᵥ v‖ := by simp [h]
      _ ≤ ∑ i, ‖u i‖ * ‖v i‖ := by
        unfold dotProduct; exact (norm_sum_le _ _).trans (le_of_eq (by simp))
  have h2 := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun i => ‖u i‖) (fun i => ‖v i‖)
  have h3 : 0 ≤ ∑ i, ‖u i‖ * ‖v i‖ := Finset.sum_nonneg fun i _ => by positivity
  unfold normSq2; nlinarith

private lemma norm_sq_smul2 (c : ℂ) (v : ComplexVec N) : normSq2 (c • v) = ‖c‖ ^ 2 * normSq2 v := by
  simp [normSq2, Finset.mul_sum, mul_pow]

private lemma integrable_on_ball_of_continuous_on_closed {E : Type} [NormedAddCommGroup E] {f : ℂ → E}
    (hf : ContinuousOn f (closedBall 0 1)) : IntegrableOn f (ball 0 1) :=
  (hf.integrableOn_compact (isCompact_closedBall 0 1)).mono_set ball_subset_closedBall

private lemma integrable_on_unit_ball_sq_norm_deriv2 {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] [CompleteSpace E]
    {f : ℂ → E} (hf : AnalyticOnNhd ℂ f (closedBall 0 1)) :
    IntegrableOn (fun z => ‖deriv f z‖ ^ 2) (ball 0 1) :=
  integrable_on_ball_of_continuous_on_closed (hf.deriv.continuousOn.norm.pow 2)

private lemma norm_le_of_sphere_bound {f : ℂ → ℂ} (hf : AnalyticOnNhd ℂ f (closedBall 0 1)) {K : ℝ}
    (h : ∀ z ∈ sphere (0 : ℂ) 1, ‖f z‖ ≤ K) : ∀ z ∈ closedBall (0 : ℂ) 1, ‖f z‖ ≤ K := by
  intro z hz
  have hd : DiffContOnCl ℂ f (ball 0 1) := by
    refine ⟨fun w hw => (hf w (ball_subset_closedBall hw)).differentiableAt.differentiableWithinAt, ?_⟩
    rw [closure_ball 0 one_ne_zero]; exact fun w hw => (hf w hw).continuousAt.continuousWithinAt
  refine Complex.norm_le_of_forall_mem_frontier_norm_le isBounded_ball hd (fun w hw => h w ?_) ?_
  · rwa [frontier_ball 0 one_ne_zero] at hw
  · rwa [closure_ball 0 one_ne_zero]

private lemma deriv_energy_smul_le {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] [CompleteSpace E]
    {c : ℂ → ℂ} {f : ℂ → E}
    {a b A B : ℝ} (hc : AnalyticOnNhd ℂ c (closedBall 0 1)) (hf : AnalyticOnNhd ℂ f (closedBall 0 1))
    (hca : ∀ z ∈ closedBall (0 : ℂ) 1, ‖c z‖ ≤ a) (hfb : ∀ z ∈ closedBall (0 : ℂ) 1, ‖f z‖ ≤ b)
    (hA : ∫ z in ball (0 : ℂ) 1, ‖deriv c z‖ ^ 2 ≤ A) (hB : ∫ z in ball (0 : ℂ) 1, ‖deriv f z‖ ^ 2 ≤ B) :
    ∫ z in ball (0 : ℂ) 1, ‖deriv (fun z => c z • f z) z‖ ^ 2 ≤ 2 * (b ^ 2 * A + a ^ 2 * B) := by
  have ha : 0 ≤ a := (norm_nonneg _).trans (hca 0 (mem_closedBall_self zero_le_one))
  have hb : 0 ≤ b := (norm_nonneg _).trans (hfb 0 (mem_closedBall_self zero_le_one))
  have hi := ((integrable_on_unit_ball_sq_norm_deriv2 hc).const_mul (b ^ 2)).add ((integrable_on_unit_ball_sq_norm_deriv2 hf).const_mul (a ^ 2))
  calc ∫ z in ball (0 : ℂ) 1, ‖deriv (fun z => c z • f z) z‖ ^ 2
      ≤ ∫ z in ball (0 : ℂ) 1, 2 * (b ^ 2 * ‖deriv c z‖ ^ 2 + a ^ 2 * ‖deriv f z‖ ^ 2) := by
        refine integral_mono_of_nonneg (Eventually.of_forall fun z => by positivity) (hi.const_mul 2)
          ((ae_restrict_iff' measurableSet_ball).2 (Eventually.of_forall fun z hz => ?_))
        have hz' := ball_subset_closedBall hz
        dsimp only
        have hd : deriv (fun z => c z • f z) z = c z • deriv f z + deriv c z • f z :=
          ((hc z hz').differentiableAt.hasDerivAt.smul (hf z hz').differentiableAt.hasDerivAt).deriv
        rw [hd]
        have h1 := norm_add_le (c z • deriv f z) (deriv c z • f z)
        rw [norm_smul, norm_smul] at h1
        have h2 := mul_le_mul_of_nonneg_right (hca z hz') (norm_nonneg (deriv f z))
        have h3 := mul_le_mul_of_nonneg_left (hfb z hz') (norm_nonneg (deriv c z))
        have h4 := norm_nonneg (c z • deriv f z + deriv c z • f z)
        have h5 := pow_le_pow_left₀ h4 (h1.trans (add_le_add h2 h3)) 2
        nlinarith [sq_nonneg (a * ‖deriv f z‖ - ‖deriv c z‖ * b)]
    _ = 2 * ((b ^ 2 * ∫ z in ball (0 : ℂ) 1, ‖deriv c z‖ ^ 2) + a ^ 2 * ∫ z in ball (0 : ℂ) 1, ‖deriv f z‖ ^ 2) := by
        rw [integral_const_mul, integral_add ((integrable_on_unit_ball_sq_norm_deriv2 hc).const_mul _)
          ((integrable_on_unit_ball_sq_norm_deriv2 hf).const_mul _), integral_const_mul, integral_const_mul]
    _ ≤ 2 * (b ^ 2 * A + a ^ 2 * B) := by
        nlinarith [mul_le_mul_of_nonneg_left hA (sq_nonneg b), mul_le_mul_of_nonneg_left hB (sq_nonneg a)]

private lemma deriv_energy_add_le {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] [CompleteSpace E]
    {f g : ℂ → E} {A B : ℝ}
    (hf : AnalyticOnNhd ℂ f (closedBall 0 1)) (hg : AnalyticOnNhd ℂ g (closedBall 0 1))
    (hA : ∫ z in ball (0 : ℂ) 1, ‖deriv f z‖ ^ 2 ≤ A) (hB : ∫ z in ball (0 : ℂ) 1, ‖deriv g z‖ ^ 2 ≤ B) :
    ∫ z in ball (0 : ℂ) 1, ‖deriv (fun z => f z + g z) z‖ ^ 2 ≤ 2 * (A + B) := by
  have hi := (integrable_on_unit_ball_sq_norm_deriv2 hf).add (integrable_on_unit_ball_sq_norm_deriv2 hg)
  calc ∫ z in ball (0 : ℂ) 1, ‖deriv (fun z => f z + g z) z‖ ^ 2
      ≤ ∫ z in ball (0 : ℂ) 1, 2 * (‖deriv f z‖ ^ 2 + ‖deriv g z‖ ^ 2) := by
        refine integral_mono_of_nonneg (Eventually.of_forall fun z => by positivity) (hi.const_mul 2)
          ((ae_restrict_iff' measurableSet_ball).2 (Eventually.of_forall fun z hz => ?_))
        have hz' := ball_subset_closedBall hz
        dsimp only
        have hd : deriv (fun z => f z + g z) z = deriv f z + deriv g z :=
          ((hf z hz').differentiableAt.hasDerivAt.add (hg z hz').differentiableAt.hasDerivAt).deriv
        rw [hd]
        have h1 := norm_add_le (deriv f z) (deriv g z)
        have h5 := pow_le_pow_left₀ (norm_nonneg _) h1 2
        nlinarith [sq_nonneg (‖deriv f z‖ - ‖deriv g z‖)]
    _ = 2 * ((∫ z in ball (0 : ℂ) 1, ‖deriv f z‖ ^ 2) + ∫ z in ball (0 : ℂ) 1, ‖deriv g z‖ ^ 2) := by
        rw [integral_const_mul, integral_add (integrable_on_unit_ball_sq_norm_deriv2 hf) (integrable_on_unit_ball_sq_norm_deriv2 hg)]
    _ ≤ 2 * (A + B) := by linarith

private lemma deriv_energy_contraction_le {E F : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] [CompleteSpace E]
    [NormedAddCommGroup F] [NormedSpace ℂ F] (P : E →L[ℂ] F) (hP : ‖P‖ ≤ 1) {f : ℂ → E} {A : ℝ}
    (hf : AnalyticOnNhd ℂ f (closedBall 0 1)) (hA : ∫ z in ball (0 : ℂ) 1, ‖deriv f z‖ ^ 2 ≤ A) :
    ∫ z in ball (0 : ℂ) 1, ‖deriv (fun z => P (f z)) z‖ ^ 2 ≤ A := by
  refine le_trans (integral_mono_of_nonneg (Eventually.of_forall fun z => by positivity)
    (integrable_on_unit_ball_sq_norm_deriv2 hf) ((ae_restrict_iff' measurableSet_ball).2 (Eventually.of_forall fun z hz => ?_))) hA
  have hd := (hf z (ball_subset_closedBall hz)).differentiableAt.hasDerivAt
  dsimp only
  have hd' : deriv (fun z => P (f z)) z = P (deriv f z) := (P.hasFDerivAt.comp_hasDerivAt z hd).deriv
  rw [hd']
  have h1 : ‖P (deriv f z)‖ ≤ ‖deriv f z‖ :=
    (P.le_opNorm _).trans (by nlinarith [norm_nonneg (deriv f z), norm_nonneg P])
  exact pow_le_pow_left₀ (norm_nonneg _) h1 2

private lemma deriv_energy_exp_le {η : ℂ → ℂ} {K : ℝ} (hη : AnalyticOnNhd ℂ η (closedBall 0 1))
    (hK : ∀ z ∈ closedBall (0 : ℂ) 1, ‖exp (η z)‖ ≤ K) :
    ∫ z in ball (0 : ℂ) 1, ‖deriv (fun z => exp (η z)) z‖ ^ 2 ≤ K ^ 2 * ∫ z in ball (0 : ℂ) 1, ‖deriv η z‖ ^ 2 := by
  rw [← integral_const_mul]
  refine integral_mono_of_nonneg (Eventually.of_forall fun z => by positivity)
    ((integrable_on_unit_ball_sq_norm_deriv2 hη).const_mul _) ((ae_restrict_iff' measurableSet_ball).2
      (Eventually.of_forall fun z hz => ?_))
  have hz' := ball_subset_closedBall hz
  dsimp only
  rw [((hη z hz').differentiableAt.hasDerivAt.cexp).deriv, norm_mul, mul_pow]
  gcongr
  exact hK z hz'


private lemma exists_boundary_normalizing_exponent (hL : AnalyticCircleDecomposition) {X : ℂ → ComplexVec N}
    (hX : AnalyticOnNhd ℂ X (closedBall 0 1)) (h0 : ∀ z ∈ sphere (0 : ℂ) 1, X z ≠ 0) :
    ∃ η : ℂ → ℂ, AnalyticOnNhd ℂ η (closedBall 0 1) ∧ ∀ z ∈ sphere (0 : ℂ) 1, normSq2 (exp (η z) • X z) = 1 := by
  have hsum : ∀ z, ∑ i, conj (X z i) * X z i = (normSq2 (X z) : ℂ) := by
    intro z; simp [normSq2, Complex.conj_mul']
  have hpos : ∀ z ∈ sphere (0 : ℂ) 1, 0 < normSq2 (X z) := by
    intro z hz
    obtain ⟨i, hi⟩ := Function.ne_iff.mp (h0 z hz)
    exact lt_of_lt_of_le (by positivity) (Finset.single_le_sum (fun j _ => sq_nonneg ‖X z j‖)
      (Finset.mem_univ i))
  have hf : AnalyticOnNhd ℝ (fun z => -Complex.log (∑ i, conj (X z i) * X z i)) (sphere 0 1) := by
    intro z hz
    have hXAnalytic : AnalyticAt ℝ X z := (hX z (sphere_subset_closedBall hz)).restrictScalars
    have hs : AnalyticAt ℝ (fun t => ∑ i, conj (X t i) * X t i) z := by
      refine Finset.analyticAt_fun_sum _ fun i _ => ?_
      have hi : AnalyticAt ℝ (fun t => X t i) z :=
        ((ContinuousLinearMap.proj i : ComplexVec N →L[ℝ] ℂ).analyticAt _).comp hXAnalytic
      exact (((conjCLE : ℂ ≃L[ℝ] ℂ) : ℂ →L[ℝ] ℂ).analyticAt _ |>.comp hi).mul hi
    have hmem : (∑ i, conj (X z i) * X z i) ∈ slitPlane := by
      rw [hsum]; exact ofReal_mem_slitPlane.mpr (hpos z hz)
    exact (AnalyticAt.comp (g := Complex.log) (f := fun t => ∑ i, conj (X t i) * X t i)
      (analyticAt_clog hmem).restrictScalars hs).neg
  obtain ⟨a, b, ha, hb, hab⟩ := hL _ hf
  refine ⟨fun z => (1 / 2 : ℂ) * (a z + b z), fun z hz => analyticAt_const.mul ((ha z hz).add (hb z hz)),
    fun z hz => ?_⟩
  have h1 := congrArg Complex.re (hab z hz)
  rw [hsum, ← Complex.ofReal_log (hpos z hz).le] at h1
  simp only [neg_re, ofReal_re, add_re, Complex.star_def, conj_re] at h1
  have h2 : normSq2 (exp ((1 / 2 : ℂ) * (a z + b z)) • X z)
      = Real.exp ((a z).re + (b z).re) * normSq2 (X z) := by
    simp only [normSq2, Pi.smul_apply, smul_eq_mul, norm_mul, mul_pow, ← Finset.mul_sum, Complex.norm_exp]
    congr 1
    rw [← Real.exp_nat_mul]; congr 1; simp
  rw [h2, ← h1, Real.exp_neg, Real.exp_log (hpos z hz)]
  exact inv_mul_cancel₀ (hpos z hz).ne'


private lemma conj_deriv_log_sq_norm_mul {Y : ℂ → ComplexVec N} {h : ℂ → ℂ} {z : ℂ} (hY : AnalyticAt ℂ Y z)
    (hh : AnalyticAt ℂ h z) (hNonzero52 : Y z ≠ 0) :
    ContDiffAt ℝ 1 (fun t => Complex.log (∑ i, conj (Y t i) * Y t i) * h t) z ∧
    wirtingerDbar (fun t => Complex.log (∑ i, conj (Y t i) * Y t i) * h t) z 1 =
      h z * ((∑ i, Y z i * conj (deriv Y z i)) / (normSq2 (Y z) : ℂ)) := by
  have hwz : ∑ i, conj (Y z i) * Y z i = (normSq2 (Y z) : ℂ) := by simp [normSq2, Complex.conj_mul']
  have hpos : 0 < normSq2 (Y z) := by
    obtain ⟨i, hi⟩ := Function.ne_iff.1 hNonzero52
    exact Finset.sum_pos' (fun j _ => by positivity) ⟨i, Finset.mem_univ _, pow_pos (norm_pos_iff.2 hi) 2⟩
  have hSlit : ∑ i, conj (Y z i) * Y z i ∈ slitPlane := by rw [hwz]; exact ofReal_mem_slitPlane.2 hpos
  have hYAnalytic : ∀ i, AnalyticAt ℂ (fun t => Y t i) z := fun i =>
    ((ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin N => ℂ) i).analyticAt _).comp hY
  have hConjAnalytic : ∀ i, AnalyticAt ℝ (fun t => conj (Y t i)) z := fun i => by
    simpa [Function.comp_def] using ((conjCLE : ℂ →L[ℝ] ℂ).analyticAt _).comp ((hYAnalytic i).restrictScalars (𝕜 := ℝ))
  have hwa : AnalyticAt ℝ (fun t => ∑ i, conj (Y t i) * Y t i) z :=
    Finset.analyticAt_fun_sum _ fun i _ => (hConjAnalytic i).fun_mul ((hYAnalytic i).restrictScalars (𝕜 := ℝ))
  refine ⟨((((analyticAt_clog hSlit).restrictScalars (𝕜 := ℝ)).comp (f := fun t => ∑ i, conj (Y t i) * Y t i) hwa).mul
    (hh.restrictScalars (𝕜 := ℝ))).contDiffAt, ?_⟩
  have hYDeriv : ∀ i, HasFDerivAt (fun t => Y t i)
      ((ContinuousLinearMap.smulRight (1 : ℂ →L[ℂ] ℂ) (deriv Y z i)).restrictScalars ℝ) z := fun i =>
    ((hasDerivAt_pi.1 hY.differentiableAt.hasDerivAt) i).hasFDerivAt.restrictScalars ℝ
  have hcf : ∀ i, HasFDerivAt (fun t => conj (Y t i)) ((conjCLE : ℂ →L[ℝ] ℂ).comp
      ((ContinuousLinearMap.smulRight (1 : ℂ →L[ℂ] ℂ) (deriv Y z i)).restrictScalars ℝ)) z := fun i => by
    simpa [Function.comp_def] using (conjCLE : ℂ →L[ℝ] ℂ).hasFDerivAt.comp z (hYDeriv i)
  have hw := HasFDerivAt.fun_sum (u := Finset.univ) fun i _ => (hcf i).fun_mul (hYDeriv i)
  have hLogDeriv := (hasStrictDerivAt_log hSlit).hasDerivAt.comp_hasFDerivAt z hw
  have hhf := (hh.differentiableAt.hasDerivAt.hasFDerivAt).restrictScalars ℝ
  have hg : HasFDerivAt (fun t => Complex.log (∑ i, conj (Y t i) * Y t i) * h t) _ z := hLogDeriv.fun_mul hhf
  unfold wirtingerDbar
  rw [hg.fderiv]
  simp [hwz]
  have e1 : ∑ x, (conj (Y z x) * deriv Y z x + Y z x * conj (deriv Y z x)) =
      (∑ x, conj (Y z x) * deriv Y z x) + ∑ x, Y z x * conj (deriv Y z x) := Finset.sum_add_distrib
  have e2 : ∑ x, (conj (Y z x) * (I * deriv Y z x) + -(Y z x * (I * conj (deriv Y z x)))) =
      I * (∑ x, conj (Y z x) * deriv Y z x) - I * ∑ x, Y z x * conj (deriv Y z x) := by
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib]; congr 1; ext; ring
  rw [e1, e2]
  linear_combination ((log (normSq2 (Y z) : ℂ) * deriv h z + h z * (normSq2 (Y z) : ℂ)⁻¹ *
    ((∑ x, conj (Y z x) * deriv Y z x) - ∑ x, Y z x * conj (deriv Y z x))) / 2) * I_sq


private lemma continuous_sq_norm : Continuous (normSq2 : ComplexVec N → ℝ) :=
  continuous_finsetSum _ fun i _ => (continuous_apply i).norm.pow 2

private lemma sq_norm_pos_of_ne_zero {v : ComplexVec N} (hWitness : v ≠ 0) : 0 < normSq2 v := by
  obtain ⟨i, hi⟩ := Function.ne_iff.1 hWitness
  exact lt_of_lt_of_le (pow_pos (norm_pos_iff.2 hi) 2)
    (Finset.single_le_sum (f := fun j => ‖v j‖ ^ 2) (fun j _ => by positivity) (Finset.mem_univ i))

private lemma sq_norm_ratio_rescaling_identity (c a : ℂ) (x v : ComplexVec N) (hc : c ≠ 0) (hx : x ≠ 0) :
    normSq2 v / normSq2 x = normSq2 (c • (a • x + v)) / normSq2 (c • x) + ‖a‖ ^ 2 -
      2 * (a * ((∑ i, (c • x) i * conj ((c • (a • x + v)) i)) / (normSq2 (c • x) : ℂ))).re := by
  set S := ∑ i, x i * conj (a * x i + v i)
  have hsum : ∑ i, (c • x) i * conj ((c • (a • x + v)) i) = ((‖c‖ ^ 2 : ℝ) : ℂ) * S := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    simp only [Pi.smul_apply, Pi.add_apply, smul_eq_mul, map_mul]
    rw [show c * x i * (conj c * conj (a * x i + v i)) = (c * conj c) * (x i * conj (a * x i + v i)) by ring,
      Complex.mul_conj']
    push_cast; ring
  have key : normSq2 v = normSq2 (a • x + v) + ‖a‖ ^ 2 * normSq2 x - 2 * (a * S).re := by
    simp only [normSq2, S, Finset.mul_sum, Complex.re_sum, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    simp only [Pi.smul_apply, Pi.add_apply, smul_eq_mul, Complex.sq_norm, Complex.normSq_apply, Complex.mul_re,
      Complex.mul_im, Complex.add_re, Complex.add_im, Complex.conj_re, Complex.conj_im]
    ring
  have hcSqPos : (0 : ℝ) < ‖c‖ ^ 2 := by positivity
  have hx2 := sq_norm_pos_of_ne_zero hx
  have hReEq13 : (a * (((‖c‖ ^ 2 : ℝ) : ℂ) * S / ((‖c‖ ^ 2 * normSq2 x : ℝ) : ℂ))).re = (a * S).re / normSq2 x := by
    rw [show a * (((‖c‖ ^ 2 : ℝ) : ℂ) * S / ((‖c‖ ^ 2 * normSq2 x : ℝ) : ℂ)) = a * S / (normSq2 x : ℂ) by
      push_cast; field_simp]
    exact Complex.div_ofReal_re _ _
  rw [norm_sq_smul2, norm_sq_smul2, hsum, hReEq13, mul_div_mul_left _ _ hcSqPos.ne', key]
  field_simp

private lemma disc_energy_boundary_normalization (hG : diskGreenFormulas) {X : ℂ → ComplexVec N} {η : ℂ → ℂ}
    (hX : AnalyticOnNhd ℂ X (closedBall 0 1)) (h0 : ∀ z ∈ closedBall (0 : ℂ) 1, X z ≠ 0)
    (hη : AnalyticOnNhd ℂ η (closedBall 0 1)) (h1 : ∀ z ∈ sphere (0 : ℂ) 1, normSq2 (exp (η z) • X z) = 1) :
    diskEnergy X = diskEnergy (fun z => exp (η z) • X z) + ∫ z in ball (0 : ℂ) 1, ‖deriv η z‖ ^ 2 := by
  set Y : ℂ → ComplexVec N := fun z => exp (η z) • X z with hYDef
  have hYAnalyticOn : AnalyticOnNhd ℂ Y (closedBall 0 1) := fun z hz => ((hη z hz).cexp).smul (hX z hz)
  have hNonzero52 : ∀ z ∈ closedBall (0 : ℂ) 1, Y z ≠ 0 := fun z hz => smul_ne_zero (exp_ne_zero _) (h0 z hz)
  have hDerivY : ∀ z ∈ closedBall (0 : ℂ) 1, deriv Y z = exp (η z) • (deriv η z • X z + deriv X z) := by
    intro z hz
    have hEtaDiff := (hη z hz).differentiableAt
    rw [show Y = (fun z => exp (η z)) • X from rfl, deriv_smul hEtaDiff.cexp (hX z hz).differentiableAt,
      deriv_cexp hEtaDiff, smul_add, smul_smul, add_comm]
  set r : ℂ → ℂ := fun z => (∑ i, Y z i * conj (deriv Y z i)) / (normSq2 (Y z) : ℂ) with hr
  have hNormRatio : ∀ z ∈ closedBall (0 : ℂ) 1, normSq2 (deriv X z) / normSq2 (X z) =
      normSq2 (deriv Y z) / normSq2 (Y z) + ‖deriv η z‖ ^ 2 - 2 * (deriv η z * r z).re := by
    intro z hz
    simp only [hr, hDerivY z hz]
    exact sq_norm_ratio_rescaling_identity _ _ _ _ (exp_ne_zero _) (h0 z hz)
  set g : ℂ → ℂ := fun t => Complex.log (∑ i, conj (Y t i) * Y t i) * deriv η t with hg
  have hdb : ∀ z ∈ closedBall (0 : ℂ) 1, ContDiffAt ℝ 1 g z ∧ wirtingerDbar g z 1 = deriv η z * r z :=
    fun z hz => conj_deriv_log_sq_norm_mul (hYAnalyticOn z hz) (hη.deriv z hz) (hNonzero52 z hz)
  have hCircleAvg : Real.circleAverage (fun z => g z * z) 0 1 = 0 := by
    refine Real.circleAverage_const_on_circle fun z hz => ?_
    rw [abs_one] at hz
    have hs : ∑ i, conj (Y z i) * Y z i = ((normSq2 (Y z) : ℝ) : ℂ) := by
      simp [normSq2, Complex.conj_mul']
    simp only [hg, hs]
    rw [show normSq2 (Y z) = 1 from h1 z hz]
    simp
  have hIntZero : ∫ z in ball (0 : ℂ) 1, deriv η z * r z = 0 := by
    rw [← setIntegral_congr_fun measurableSet_ball fun z hz => (hdb z (ball_subset_closedBall hz)).2,
      hG.2 g fun z hz => (hdb z hz).1, hCircleAvg, mul_zero]
  have hNormCont := hYAnalyticOn.continuousOn
  have hNormNe : ∀ z ∈ closedBall (0 : ℂ) 1, normSq2 (Y z) ≠ 0 := fun z hz => (sq_norm_pos_of_ne_zero (hNonzero52 z hz)).ne'
  have cF : ContinuousOn (fun z => normSq2 (deriv Y z) / normSq2 (Y z)) (closedBall 0 1) :=
    (continuous_sq_norm.comp_continuousOn hYAnalyticOn.deriv.continuousOn).div (continuous_sq_norm.comp_continuousOn hNormCont) hNormNe
  have cG : ContinuousOn (fun z => ‖deriv η z‖ ^ 2) (closedBall 0 1) := hη.deriv.continuousOn.norm.pow 2
  have cH : ContinuousOn (fun z => deriv η z * r z) (closedBall 0 1) := by
    refine hη.deriv.continuousOn.mul (ContinuousOn.div ?_ ?_ fun z hz => by exact_mod_cast hNormNe z hz)
    · exact continuousOn_finsetSum _ fun i _ => ((continuous_apply i).comp_continuousOn hNormCont).mul
        (Complex.continuous_conj.comp_continuousOn ((continuous_apply i).comp_continuousOn hYAnalyticOn.deriv.continuousOn))
    · exact Complex.continuous_ofReal.comp_continuousOn (continuous_sq_norm.comp_continuousOn hNormCont)
  have hIntF := integrable_on_ball_of_continuous_on_closed cF
  have hIntG := integrable_on_ball_of_continuous_on_closed cG
  have hIntH := integrable_on_ball_of_continuous_on_closed cH
  have iR := integrable_on_ball_of_continuous_on_closed (Complex.continuous_re.comp_continuousOn cH)
  have hReEq13 : ∫ z in ball (0 : ℂ) 1, (deriv η z * r z).re = 0 := by
    have := integral_re hIntH
    simp only [RCLike.re_to_complex] at this
    rw [this, hIntZero, Complex.zero_re]
  calc diskEnergy X = ∫ z in ball (0 : ℂ) 1,
        (normSq2 (deriv Y z) / normSq2 (Y z) + ‖deriv η z‖ ^ 2 - 2 * (deriv η z * r z).re) :=
      setIntegral_congr_fun measurableSet_ball fun z hz => hNormRatio z (ball_subset_closedBall hz)
    _ = diskEnergy Y + ∫ z in ball (0 : ℂ) 1, ‖deriv η z‖ ^ 2 := by
      rw [integral_sub, integral_add, integral_const_mul, hReEq13]
      · simp [diskEnergy]
      all_goals first | exact hIntF | exact hIntG | exact hIntF.add hIntG | exact iR.const_mul 2


private lemma linear_independent_of_dual_pairing {k : ℕ} {F L : Fin k → ComplexVec N}
    (h : ∀ a b, L a ⬝ᵥ F b = if a = b then 1 else 0) : LinearIndependent ℂ F := by
  rw [Fintype.linearIndependent_iff]
  intro g hg a
  have := congrArg (fun v => L a ⬝ᵥ v) hg
  simpa [dotProduct_sum, dotProduct_smul, h] using this

theorem normalized_disc_energy_estimates : NormalizedLift := by
  intro hG hC hL N n C T
  set K : ℝ := Real.sqrt N * T with hKDef
  set E₀ : ℝ := N ^ 2 * T ^ 3 with hEZero
  set T' : ℝ := max T (max (K * T) (max (2 * (T ^ 2 * (K ^ 2 * E₀) + K ^ 2 * T))
    (max (T + (K + 1) * T) (2 * (T + 2 * (T ^ 2 * (K ^ 2 * E₀) + (K + 1) ^ 2 * T)))))) with hT'
  refine ⟨T', ?_⟩
  intro X B L hF
  obtain ⟨hfr, hBAux, hFThird, hFFourth⟩ := hF
  have hZero : (0 : ℂ) ∈ closedBall (0 : ℂ) 1 := by simp
  have hT : 0 ≤ T := (norm_nonneg _).trans (hBAux.2.1 0 hZero)
  have hK2 : K ^ 2 = N * T ^ 2 := by
    rw [hKDef, mul_pow, Real.sq_sqrt (Nat.cast_nonneg _)]
  have hK : 0 ≤ K := mul_nonneg (Real.sqrt_nonneg _) hT
  have hSphereSub : sphere (0 : ℂ) 1 ⊆ closedBall (0 : ℂ) 1 := sphere_subset_closedBall
  have hXNe2 : ∀ z ∈ closedBall (0 : ℂ) 1, X z ≠ 0 := fun z hz => (hfr z hz).1.1.1
  have hLDot : ∀ z ∈ closedBall (0 : ℂ) 1, L z 0 ⬝ᵥ X z = 1 := fun z hz => by
    simpa using (hfr z hz).2 0 0
  have hNormUpper : ∀ z ∈ closedBall (0 : ℂ) 1, normSq2 (X z) ≤ N * T ^ 2 := fun z hz =>
    (sq_norm_le_dim_mul_norm_sq2 _).trans
      (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) (hBAux.2.1 z hz) 2) (Nat.cast_nonneg _))
  have hNormLower : ∀ z ∈ closedBall (0 : ℂ) 1, 1 ≤ N * T ^ 2 * normSq2 (X z) := fun z hz => by
    refine (one_le_sq_norm_mul_of_dot_eq_one _ _ (hLDot z hz)).trans ?_
    refine mul_le_mul_of_nonneg_right ((sq_norm_le_dim_mul_norm_sq2 _).trans (mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ (norm_nonneg _) ((norm_le_pi_norm _ 0).trans (hFFourth.2.1 z hz)) 2) (Nat.cast_nonneg _)))
      (Finset.sum_nonneg fun _ _ => by positivity)
  have hpos : ∀ z ∈ closedBall (0 : ℂ) 1, 0 < normSq2 (X z) := fun z hz => by
    have := hNormLower z hz
    by_contra h
    push Not at h
    nlinarith [mul_nonneg (Nat.cast_nonneg N : (0 : ℝ) ≤ N) (sq_nonneg T)]
  obtain ⟨η, hη, h1⟩ := exists_boundary_normalizing_exponent hL hBAux.1 fun z hz => hXNe2 z (hSphereSub hz)
  have hSphereNorm : ∀ z ∈ sphere (0 : ℂ) 1, ‖exp (η z)‖ ^ 2 * normSq2 (X z) = 1 := fun z hz => by
    rw [← norm_sq_smul2]; exact h1 z hz
  have hExpBound14 : ∀ z ∈ closedBall (0 : ℂ) 1, ‖exp (η z)‖ ≤ K := by
    refine norm_le_of_sphere_bound (f := fun z => exp (η z)) (fun z hz => (hη z hz).cexp) fun z hz => ?_
    have h2 := hSphereNorm z hz
    have h3 := hNormLower z (hSphereSub hz)
    refine (pow_le_pow_iff_left₀ (norm_nonneg _) hK two_ne_zero).1 ?_
    rw [hK2]
    by_contra hc
    push Not at hc
    nlinarith [mul_lt_mul_of_pos_right hc (hpos z (hSphereSub hz))]
  have hExpNegBound : ∀ z ∈ closedBall (0 : ℂ) 1, ‖exp (-η z)‖ ≤ K := by
    refine norm_le_of_sphere_bound (f := fun z => exp (-η z)) (fun z hz => (hη z hz).neg.cexp) fun z hz => ?_
    have h2 := hSphereNorm z hz
    refine (pow_le_pow_iff_left₀ (norm_nonneg _) hK two_ne_zero).1 ?_
    rw [hK2, Complex.exp_neg, norm_inv, inv_pow]
    rw [inv_eq_of_mul_eq_one_left (by rw [mul_comm]; exact h2)]
    exact hNormUpper z (hSphereSub hz)
  have hEnergy := disc_energy_boundary_normalization hG hBAux.1 hXNe2 hη h1
  have hIntNonneg : 0 ≤ ∫ z in ball (0 : ℂ) 1, ‖deriv η z‖ ^ 2 :=
    setIntegral_nonneg measurableSet_ball fun _ _ => by positivity
  have hScaledNonneg2 : 0 ≤ diskEnergy (fun z => exp (η z) • X z) :=
    setIntegral_nonneg measurableSet_ball fun _ _ => div_nonneg (by unfold normSq2; positivity) (by unfold normSq2; positivity)
  have hEnergyLe : diskEnergy X ≤ E₀ := by
    have hint : IntegrableOn (fun z => ‖deriv X z‖ ^ 2) (ball (0 : ℂ) 1) :=
      integrable_on_ball_of_continuous_on_closed (hBAux.1.deriv.continuousOn.norm.pow 2)
    calc diskEnergy X ≤ ∫ z in ball (0 : ℂ) 1, ((N : ℝ) ^ 2 * T ^ 2) * ‖deriv X z‖ ^ 2 := by
          refine integral_mono_of_nonneg (ae_restrict_of_forall_mem measurableSet_ball fun z _ => ?_)
            (hint.const_mul _) (ae_restrict_of_forall_mem measurableSet_ball fun z hz => ?_)
          · exact div_nonneg (Finset.sum_nonneg fun _ _ => by positivity)
              (Finset.sum_nonneg fun _ _ => by positivity)
          · have hp := hpos z (ball_subset_closedBall hz)
            have hl := hNormLower z (ball_subset_closedBall hz)
            have hd := sq_norm_le_dim_mul_norm_sq2 (deriv X z)
            rw [div_le_iff₀ hp]
            nlinarith [mul_le_mul_of_nonneg_left hl (by positivity : (0 : ℝ) ≤ N * ‖deriv X z‖ ^ 2)]
      _ = (N : ℝ) ^ 2 * T ^ 2 * ∫ z in ball (0 : ℂ) 1, ‖deriv X z‖ ^ 2 := integral_const_mul _ _
      _ ≤ (N : ℝ) ^ 2 * T ^ 2 * T := mul_le_mul_of_nonneg_left hBAux.2.2 (by positivity)
      _ = E₀ := by rw [hEZero]; ring
  have hDE : ∫ z in ball (0 : ℂ) 1, ‖deriv η z‖ ^ 2 ≤ E₀ := by linarith
  have c1 : T ≤ T' := le_max_left _ _
  have c2 : K * T ≤ T' := (le_max_left _ _).trans (le_max_right _ _)
  have hTFirst : 2 * (T ^ 2 * (K ^ 2 * E₀) + K ^ 2 * T) ≤ T' :=
    ((le_max_left _ _).trans (le_max_right _ _)).trans (le_max_right _ _)
  have hTSecond : T + (K + 1) * T ≤ T' :=
    (((le_max_left _ _).trans (le_max_right _ _)).trans (le_max_right _ _)).trans (le_max_right _ _)
  have hTThird : 2 * (T + 2 * (T ^ 2 * (K ^ 2 * E₀) + (K + 1) ^ 2 * T)) ≤ T' :=
    (((le_max_right _ _).trans (le_max_right _ _)).trans (le_max_right _ _)).trans (le_max_right _ _)
  let Q : (Fin (n + 1) → ComplexVec N) →L[ℂ] (Fin (n + 1) → ComplexVec N) :=
    (ContinuousLinearMap.single ℂ (fun _ : Fin (n + 1) => ComplexVec N) 0).comp (ContinuousLinearMap.proj 0)
  have hQ2 : ∀ v a, Q v a = if a = 0 then v 0 else 0 := fun v a => by
    by_cases ha : a = 0 <;> simp [Q, ha]
  have hQ : ‖Q‖ ≤ 1 := ContinuousLinearMap.opNorm_le_bound Q zero_le_one fun v => by
    rw [one_mul]
    refine (pi_norm_le_iff_of_nonneg (norm_nonneg v)).2 fun a => ?_
    rw [hQ2]
    split_ifs with ha
    · subst ha; exact norm_le_pi_norm v 0
    · simp
  have hPerturbedPairing : ∀ z ∈ closedBall (0 : ℂ) 1, ∀ a b, (L z + (exp (-η z) - 1) • Q (L z)) a ⬝ᵥ
      (Fin.cons (exp (η z) • X z) (B z) : Fin (n + 1) → ComplexVec N) b = if a = b then 1 else 0 := by
    intro z hz a b
    have hd := (hfr z hz).2
    have e1 : exp (η z) * exp (-η z) = 1 := by rw [← Complex.exp_add]; simp
    refine Fin.cases ?_ (fun i => ?_) a <;> refine Fin.cases ?_ (fun j => ?_) b
    · have h0 : L z 0 + (exp (-η z) - 1) • L z 0 = exp (-η z) • L z 0 := by rw [sub_smul, one_smul]; abel
      simp [hQ2, h0, smul_dotProduct, dotProduct_smul, hLDot z hz, e1]
    · have := hd 0 j.succ
      simp [(Fin.succ_ne_zero j).symm] at this
      simp [hQ2, smul_dotProduct, this, (Fin.succ_ne_zero j).symm]
    · have := hd i.succ 0
      simp at this
      simp [hQ2, dotProduct_smul, this]
    · simpa [hQ2] using hd i.succ j.succ
  have hframe : ∀ z ∈ closedBall (0 : ℂ) 1,
      C.IsFrame2 (exp (η z) • X z) (Fin.cons (exp (η z) • X z) (B z)) := by
    intro z hz
    have hy := (hfr z hz).1
    have hScale := ((hC N n C).2.2 (X z) hy.1).1 (exp (η z)) (Complex.exp_ne_zero _)
    refine ⟨hScale.1, fun a => ?_, linear_independent_of_dual_pairing (hPerturbedPairing z hz)⟩
    refine Fin.cases ?_ (fun i => ?_) a
    · intro j
      have := hScale.2 (X z) (by simpa using hy.2.1 0) j
      simp only [Fin.cons_zero] at this ⊢
      rw [dotProduct_smul, this, smul_zero]
    · simpa using hScale.2 _ (hy.2.1 i.succ)
  have hm1 : ∀ z ∈ closedBall (0 : ℂ) 1, ‖exp (-η z) - 1‖ ≤ K + 1 := fun z hz =>
    (norm_sub_le _ _).trans (by rw [norm_one]; linarith [hExpNegBound z hz])
  have hQAnalytic : AnalyticOnNhd ℂ (fun z => Q (L z)) (closedBall 0 1) := fun z hz =>
    (Q.analyticAt _).comp (hFFourth.1 z hz)
  have hc : AnalyticOnNhd ℂ (fun z => exp (-η z) - 1) (closedBall 0 1) := fun z hz =>
    (hη z hz).neg.cexp.sub analyticAt_const
  have hdc : ∫ z in ball (0 : ℂ) 1, ‖deriv (fun z => exp (-η z) - 1) z‖ ^ 2 ≤ K ^ 2 * E₀ := by
    simp only [deriv_sub_const]
    refine (deriv_energy_exp_le (η := fun z => -η z) (fun z hz => (hη z hz).neg) hExpNegBound).trans ?_
    refine mul_le_mul_of_nonneg_left (le_of_eq_of_le ?_ hDE) (sq_nonneg K)
    congr 1; funext z; rw [show (fun z => -η z) = -η from rfl, deriv.neg, norm_neg]
  refine ⟨η, fun z => L z + (exp (-η z) - 1) • Q (L z), hη,
    ⟨fun z hz => ⟨hframe z hz, hPerturbedPairing z hz⟩, ⟨fun z hz => (hη z hz).cexp.smul (hBAux.1 z hz), fun z hz => ?_, ?_⟩,
      ⟨hFThird.1, fun z hz => (hFThird.2.1 z hz).trans c1, hFThird.2.2.trans c1⟩,
      ⟨fun z hz => (hFFourth.1 z hz).add ((hc z hz).smul (hQAnalytic z hz)), fun z hz => ?_, ?_⟩⟩, h1, by linarith⟩
  · rw [norm_smul]
    exact (mul_le_mul (hExpBound14 z hz) (hBAux.2.1 z hz) (norm_nonneg _) hK).trans c2
  · refine (deriv_energy_smul_le (fun z hz => (hη z hz).cexp) hBAux.1 hExpBound14 hBAux.2.1 ?_ hBAux.2.2).trans hTFirst
    exact (deriv_energy_exp_le hη hExpBound14).trans (mul_le_mul_of_nonneg_left hDE (sq_nonneg K))
  · refine (norm_add_le _ _).trans (le_trans ?_ hTSecond)
    rw [norm_smul]
    gcongr
    · exact hFFourth.2.1 z hz
    · exact hm1 z hz
    · exact (Q.le_opNorm _).trans ((mul_le_of_le_one_left (norm_nonneg _) hQ).trans (hFFourth.2.1 z hz))
  · refine (deriv_energy_add_le hFFourth.1 (fun z hz => (hc z hz).smul (hQAnalytic z hz)) hFFourth.2.2
      (deriv_energy_smul_le hc hQAnalytic hm1 (fun z hz => (Q.le_opNorm _).trans
        ((mul_le_of_le_one_left (norm_nonneg _) hQ).trans (hFFourth.2.1 z hz))) hdc
        (deriv_energy_contraction_le Q hQ hFFourth.1 hFFourth.2.2))).trans hTThird

end ArithmeticCore.Hyperbolic2
