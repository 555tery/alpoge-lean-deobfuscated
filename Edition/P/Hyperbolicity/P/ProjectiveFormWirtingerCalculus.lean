/- Reading edition
Develops Wirtinger differentiation rules to express a projective derivative identity using
the Levi form and bound the conjugate derivative of a projection coefficient.
-/

import P.Hyperbolicity.A.AnalyticImplicationsForPeriodWeights

noncomputable section
open MeasureTheory Metric Set Filter Topology Complex

namespace ArithmeticCore.Hyperbolic2.JointInitialConditionStep.ProjectiveWirtingerCalculus

def wirtingerLinearMap (p q : ℂ) : ℂ →L[ℝ] ℂ := p • ContinuousLinearMap.id ℝ ℂ + q • (conjCLE : ℂ →L[ℝ] ℂ)

theorem wirtinger_linear_map_apply (p q h : ℂ) : wirtingerLinearMap p q h = p * h + q * (starRingEnd ℂ) h := by
  simp [wirtingerLinearMap]

theorem wirtinger_linear_map_add (p q p' q' : ℂ) : wirtingerLinearMap p q + wirtingerLinearMap p' q' = wirtingerLinearMap (p + p') (q + q') := by
  ext1 h; simp only [add_apply, wirtinger_linear_map_apply]; ring

theorem smul_wirtinger_linear_map (c p q : ℂ) : c • wirtingerLinearMap p q = wirtingerLinearMap (c * p) (c * q) := by
  ext1 h; simp only [smul_apply, wirtinger_linear_map_apply, smul_eq_mul]; ring

theorem wirtinger_dz_of_has_fderiv {f : ℂ → ℂ} {p q z : ℂ} (h : HasFDerivAt f (wirtingerLinearMap p q) z) : ArithmeticCore.Hyperbolic2.exists_conjugating f z 1 = p := by
  simp only [ArithmeticCore.Hyperbolic2.exists_conjugating, h.fderiv, wirtinger_linear_map_apply, smul_eq_mul, mul_one, map_one, Complex.conj_I]
  ring_nf; simp only [Complex.I_sq]; ring

theorem wirtinger_dbar_of_has_fderiv {f : ℂ → ℂ} {p q z : ℂ} (h : HasFDerivAt f (wirtingerLinearMap p q) z) : ArithmeticCore.Hyperbolic2.wirtingerDbar f z 1 = q := by
  simp only [ArithmeticCore.Hyperbolic2.wirtingerDbar, h.fderiv, wirtinger_linear_map_apply, smul_eq_mul, mul_one, map_one, Complex.conj_I]
  ring_nf; simp only [Complex.I_sq]; ring

theorem has_wirtinger_fderiv_of_has_deriv {g : ℂ → ℂ} {d z : ℂ} (h : HasDerivAt g d z) :
    HasFDerivAt g (wirtingerLinearMap d 0) z := by
  refine (h.hasFDerivAt.restrictScalars ℝ).congr_fderiv ?_
  ext1 k; simp [wirtinger_linear_map_apply, mul_comm]

theorem has_wirtinger_fderiv_conj {f : ℂ → ℂ} {p q z : ℂ} (h : HasFDerivAt f (wirtingerLinearMap p q) z) :
    HasFDerivAt (fun t => (starRingEnd ℂ) (f t)) (wirtingerLinearMap ((starRingEnd ℂ) q) ((starRingEnd ℂ) p)) z := by
  refine ((conjCLE : ℂ →L[ℝ] ℂ).hasFDerivAt.comp z h).congr_fderiv ?_
  ext1 k; simp [wirtinger_linear_map_apply]; ring

theorem has_wirtinger_fderiv_mul {f g : ℂ → ℂ} {p q p' q' z : ℂ} (hf : HasFDerivAt f (wirtingerLinearMap p q) z)
    (hg : HasFDerivAt g (wirtingerLinearMap p' q') z) :
    HasFDerivAt (fun t => f t * g t) (wirtingerLinearMap (p * g z + f z * p') (q * g z + f z * q')) z := by
  refine (hf.mul hg).congr_fderiv ?_
  ext1 k; simp only [add_apply, smul_apply, wirtinger_linear_map_apply, smul_eq_mul]; ring

theorem has_wirtinger_fderiv_comp_complex {g f : ℂ → ℂ} {d p q z : ℂ} (hg : HasDerivAt g d (f z)) (hf : HasFDerivAt f (wirtingerLinearMap p q) z) :
    HasFDerivAt (fun t => g (f t)) (wirtingerLinearMap (d * p) (d * q)) z := by
  refine ((has_wirtinger_fderiv_of_has_deriv hg).comp z hf).congr_fderiv ?_
  ext1 k; simp only [ContinuousLinearMap.comp_apply, wirtinger_linear_map_apply, zero_mul, add_zero]; ring

theorem has_wirtinger_fderiv_sum {ι : Type} (s : Finset ι) {f : ι → ℂ → ℂ} {p q : ι → ℂ} {z : ℂ}
    (h : ∀ i ∈ s, HasFDerivAt (f i) (wirtingerLinearMap (p i) (q i)) z) :
    HasFDerivAt (fun t => ∑ i ∈ s, f i t) (wirtingerLinearMap (∑ i ∈ s, p i) (∑ i ∈ s, q i)) z := by
  refine (HasFDerivAt.fun_sum h).congr_fderiv ?_
  ext1 k; simp only [sum_apply, wirtinger_linear_map_apply, Finset.sum_add_distrib, Finset.sum_mul]

theorem has_wirtinger_fderiv_star_dot {N : ℕ} {U Y : ℂ → ComplexVec N} {z : ℂ} (hU : DifferentiableAt ℂ U z)
    (hY : DifferentiableAt ℂ Y z) :
    HasFDerivAt (fun t => star (U t) ⬝ᵥ Y t)
      (wirtingerLinearMap (star (U z) ⬝ᵥ deriv Y z) (star (deriv U z) ⬝ᵥ Y z)) z := by
  have hU' := hasDerivAt_pi.1 hU.hasDerivAt
  have hY' := hasDerivAt_pi.1 hY.hasDerivAt
  have := has_wirtinger_fderiv_sum Finset.univ (f := fun i t => (starRingEnd ℂ) (U t i) * Y t i)
    (fun i _ => has_wirtinger_fderiv_mul (has_wirtinger_fderiv_conj (has_wirtinger_fderiv_of_has_deriv (hU' i)))
      (has_wirtinger_fderiv_of_has_deriv (hY' i)))
  convert this using 2 <;> simp [dotProduct, mul_comm]

theorem dbar_eq_conj_dz_of_real_valued {F : ℂ → ℝ} {p q t : ℂ} (h : HasFDerivAt (fun s => (F s : ℂ)) (wirtingerLinearMap p q) t) :
    q = (starRingEnd ℂ) p := by
  have h1 : HasFDerivAt (fun s => ((F s : ℂ)).im) (Complex.imCLM.comp (wirtingerLinearMap p q)) t :=
    Complex.imCLM.hasFDerivAt.comp t h
  have h2 : HasFDerivAt (fun s => ((F s : ℂ)).im) (0 : ℂ →L[ℝ] ℝ) t := by
    simp only [Complex.ofReal_im]; exact hasFDerivAt_const 0 t
  have h3 := h1.unique h2
  have e1 := congrArg (fun L : ℂ →L[ℝ] ℝ => L 1) h3
  have e2 := congrArg (fun L : ℂ →L[ℝ] ℝ => L I) h3
  simp [wirtinger_linear_map_apply] at e1 e2
  apply Complex.ext <;> simp <;> linarith

def twiceRealMul : ℂ →L[ℝ] (ℂ →L[ℝ] ℝ) :=
  (2 : ℝ) • (Complex.reCLM.smulRight Complex.reCLM - Complex.imCLM.smulRight Complex.imCLM)

theorem twice_real_mul_apply (w h : ℂ) : twiceRealMul w h = 2 * (w * h).re := by
  simp [twiceRealMul]

theorem levi_eq_re_dbar_of_dz {F : ℂ → ℝ} {p : ℂ → ℂ} {p₁ q₁ z : ℂ}
    (hF : ∀ᶠ t in 𝓝 z, HasFDerivAt (fun s => (F s : ℂ)) (wirtingerLinearMap (p t) ((starRingEnd ℂ) (p t))) t)
    (hp : HasFDerivAt p (wirtingerLinearMap p₁ q₁) z) : ArithmeticCore.Hyperbolic2.leviForm2 F z 1 = q₁.re := by
  have hd : fderiv ℝ F =ᶠ[𝓝 z] fun t => twiceRealMul (p t) := by
    filter_upwards [hF] with t ht
    have h1 : HasFDerivAt (fun s => ((F s : ℂ)).re) (Complex.reCLM.comp (wirtingerLinearMap (p t) ((starRingEnd ℂ) (p t)))) t :=
      Complex.reCLM.hasFDerivAt.comp t ht
    simp only [Complex.ofReal_re] at h1
    rw [h1.fderiv]
    ext1 h; simp [wirtinger_linear_map_apply, twice_real_mul_apply]; ring
  have h2 : HasFDerivAt (fun t => twiceRealMul (p t)) (twiceRealMul.comp (wirtingerLinearMap p₁ q₁)) z :=
    twiceRealMul.hasFDerivAt.comp z hp
  have h3 := (h2.congr_of_eventuallyEq hd).fderiv
  simp only [ArithmeticCore.Hyperbolic2.leviForm2, h3, ContinuousLinearMap.comp_apply, twice_real_mul_apply, wirtinger_linear_map_apply,
    smul_eq_mul, mul_one, map_one, Complex.conj_I]
  simp only [Complex.mul_re, Complex.add_re, Complex.I_re, Complex.I_im, Complex.neg_re, Complex.neg_im,
    Complex.add_im, Complex.mul_im]
  ring

theorem ofReal_normSq_eq_star_dotProduct2 {N : ℕ} (v : ComplexVec N) : ((ArithmeticCore.Hyperbolic2.normSq2 v : ℝ) : ℂ) = star v ⬝ᵥ v := by
  simp only [ArithmeticCore.Hyperbolic2.normSq2, Complex.ofReal_sum, Complex.ofReal_pow, dotProduct, Pi.star_apply]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Complex.star_def, Complex.conj_mul']

theorem conj_star_dot_eq_star_dot_swap {N : ℕ} (u w : ComplexVec N) : (starRingEnd ℂ) (star u ⬝ᵥ w) = star w ⬝ᵥ u := by
  simp [dotProduct, map_sum, mul_comm]

theorem projective_form_eq_dot_quotient {N : ℕ} (y V : ComplexVec N) : ((ArithmeticCore.Hyperbolic2.projectiveMetricSq y V : ℝ) : ℂ) =
    ((star y ⬝ᵥ y) * (star V ⬝ᵥ V) - (star y ⬝ᵥ V) * (star V ⬝ᵥ y)) / (star y ⬝ᵥ y) ^ 2 := by
  simp only [ArithmeticCore.Hyperbolic2.projectiveMetricSq, Complex.ofReal_div, Complex.ofReal_sub, Complex.ofReal_mul, Complex.ofReal_pow,
    ofReal_normSq_eq_star_dotProduct2]
  rw [← Complex.conj_mul', conj_star_dot_eq_star_dot_swap]; ring

theorem has_wirtinger_fderiv_sub {f g : ℂ → ℂ} {p q p' q' z : ℂ} (hf : HasFDerivAt f (wirtingerLinearMap p q) z)
    (hg : HasFDerivAt g (wirtingerLinearMap p' q') z) :
    HasFDerivAt (fun t => f t - g t) (wirtingerLinearMap (p - p') (q - q')) z := by
  refine (hf.sub hg).congr_fderiv ?_
  ext1 k; simp only [sub_apply, wirtinger_linear_map_apply]; ring

theorem has_wirtinger_fderiv_inv {f : ℂ → ℂ} {p q z : ℂ} (hf : HasFDerivAt f (wirtingerLinearMap p q) z) (h0 : f z ≠ 0) :
    HasFDerivAt (fun t => (f t)⁻¹) (wirtingerLinearMap (-(f z ^ 2)⁻¹ * p) (-(f z ^ 2)⁻¹ * q)) z :=
  has_wirtinger_fderiv_comp_complex (hasDerivAt_inv h0) hf

def partner_orientation_spec {N : ℕ} (U Y : ℂ → ComplexVec N) (t : ℂ) : ℂ := star (U t) ⬝ᵥ Y t

theorem has_fderiv_hermitian_pairing {N : ℕ} {U Y : ℂ → ComplexVec N} {t : ℂ} (hU : AnalyticAt ℂ U t) (hY : AnalyticAt ℂ Y t) :
    HasFDerivAt (partner_orientation_spec U Y) (wirtingerLinearMap (partner_orientation_spec U (deriv Y) t) (partner_orientation_spec (deriv U) Y t)) t :=
  has_wirtinger_fderiv_star_dot hU.differentiableAt hY.differentiableAt

theorem normSq_pos14 {N : ℕ} {v : ComplexVec N} (hWitness : v ≠ 0) : 0 < ArithmeticCore.Hyperbolic2.normSq2 v := by
  obtain ⟨i, hi⟩ := Function.ne_iff.1 hWitness
  have : 0 < ‖v i‖ ^ 2 := by positivity
  exact lt_of_lt_of_le this (Finset.single_le_sum (f := fun j => ‖v j‖ ^ 2) (fun j _ => by positivity)
    (Finset.mem_univ i))

theorem self_pairing_ne_zero {N : ℕ} {X : ℂ → ComplexVec N} {t : ℂ} (h : X t ≠ 0) : partner_orientation_spec X X t ≠ 0 := by
  rw [partner_orientation_spec, ← ofReal_normSq_eq_star_dotProduct2]; exact_mod_cast (normSq_pos14 h).ne'

theorem has_wirtinger_fderiv_add {f g : ℂ → ℂ} {p q p' q' z : ℂ} (hf : HasFDerivAt f (wirtingerLinearMap p q) z)
    (hg : HasFDerivAt g (wirtingerLinearMap p' q') z) :
    HasFDerivAt (fun t => f t + g t) (wirtingerLinearMap (p + p') (q + q')) z := by
  refine (hf.add hg).congr_fderiv ?_
  exact wirtinger_linear_map_add p q p' q'

theorem has_wirtinger_fderiv_const (c z : ℂ) : HasFDerivAt (fun _ : ℂ => c) (wirtingerLinearMap 0 0) z := by
  refine (hasFDerivAt_const c z).congr_fderiv ?_
  ext1 k; simp [wirtinger_linear_map_apply]

theorem has_real_fderiv_of_dz_eq {F : ℂ → ℝ} {p q r t : ℂ} (h : HasFDerivAt (fun s => (F s : ℂ)) (wirtingerLinearMap p q) t)
    (hr : p = r) : HasFDerivAt (fun s => (F s : ℂ)) (wirtingerLinearMap r ((starRingEnd ℂ) r)) t := by
  rw [← hr, ← dbar_eq_conj_dz_of_real_valued h]; exact h

theorem normSq_nonneg15 {N : ℕ} (v : ComplexVec N) : 0 ≤ ArithmeticCore.Hyperbolic2.normSq2 v :=
  Finset.sum_nonneg fun _ _ => by positivity

theorem norm_star_dot_sq_le_sq_norm_mul {N : ℕ} (u w : ComplexVec N) :
    ‖star u ⬝ᵥ w‖ ^ 2 ≤ ArithmeticCore.Hyperbolic2.normSq2 u * ArithmeticCore.Hyperbolic2.normSq2 w := by
  have h := norm_inner_le_norm (𝕜 := ℂ) (WithLp.toLp 2 u : EuclideanSpace ℂ (Fin N)) (WithLp.toLp 2 w)
  have e1 : (inner ℂ (WithLp.toLp 2 u : EuclideanSpace ℂ (Fin N)) (WithLp.toLp 2 w)) = star u ⬝ᵥ w := by
    simp [PiLp.inner_apply, dotProduct, mul_comm]
  have e2 : ∀ v : ComplexVec N, ‖(WithLp.toLp 2 v : EuclideanSpace ℂ (Fin N))‖ ^ 2 = ArithmeticCore.Hyperbolic2.normSq2 v := by
    intro v; rw [EuclideanSpace.norm_sq_eq]; rfl
  rw [e1] at h
  calc ‖star u ⬝ᵥ w‖ ^ 2 ≤ (‖(WithLp.toLp 2 u : EuclideanSpace ℂ (Fin N))‖ * ‖(WithLp.toLp 2 w : EuclideanSpace ℂ (Fin N))‖) ^ 2 :=
        pow_le_pow_left₀ (norm_nonneg _) h 2
    _ = _ := by rw [mul_pow, e2, e2]

open ArithmeticCore.Hyperbolic2 in
theorem projective_derivative_levi_identity {N : ℕ} (X V : ℂ → ComplexVec N) (a : ℂ → ℂ) (z : ℂ) (hX : AnalyticAt ℂ X z)
    (hV : AnalyticAt ℂ V z) (hXNeZero2 : X z ≠ 0) :
    (normSq2 (deriv V z - deriv a z • X z - (star (X z) ⬝ᵥ V z / normSq2 (X z)) • deriv X z) -
      projectiveMetricSq (X z) (V z) * normSq2 (deriv X z)) / normSq2 (X z) =
    ‖exists_conjugating (fun t => star (X t) ⬝ᵥ V t / normSq2 (X t)) z 1 - deriv a z‖ ^ 2 +
      leviForm2 (fun t => projectiveMetricSq (X t) (V t)) z 1 +
      ‖wirtingerDbar (fun t => star (X t) ⬝ᵥ V t / normSq2 (X t)) z 1‖ ^ 2 +
      2 * (exists_conjugating (fun t => (projectiveMetricSq (X t) (V t) : ℂ)) z 1 * wirtingerDbar (fun t => (Real.log (normSq2 (X t)) : ℂ)) z 1).re := by
  have hP : (fun t => star (X t) ⬝ᵥ V t / (normSq2 (X t) : ℂ)) = fun t => partner_orientation_spec X V t * (partner_orientation_spec X X t)⁻¹ := by
    funext t; rw [ofReal_normSq_eq_star_dotProduct2, div_eq_mul_inv]; rfl
  have hBaseDerived := self_pairing_ne_zero hXNeZero2
  have hρ := has_fderiv_hermitian_pairing hX hX
  have hi := has_wirtinger_fderiv_inv hρ hBaseDerived
  have hCombined16 := has_wirtinger_fderiv_mul (has_fderiv_hermitian_pairing hX hV) hi
  rw [hP, wirtinger_dz_of_has_fderiv hCombined16, wirtinger_dbar_of_has_fderiv hCombined16]
  have hL : (fun t => ((Real.log (normSq2 (X t)) : ℝ) : ℂ)) = fun t => Complex.log (partner_orientation_spec X X t) := by
    funext t; rw [Complex.ofReal_log (normSq_nonneg15 _), ofReal_normSq_eq_star_dotProduct2]; rfl
  have hSlit : partner_orientation_spec X X z ∈ Complex.slitPlane := by
    rw [partner_orientation_spec, ← ofReal_normSq_eq_star_dotProduct2]; exact Complex.ofReal_mem_slitPlane.2 (normSq_pos14 hXNeZero2)
  have hLogDeriv := has_wirtinger_fderiv_comp_complex (Complex.hasDerivAt_log hSlit) hρ
  rw [hL, wirtinger_dbar_of_has_fderiv hLogDeriv]
  set derivExpr : ℂ → ℂ := fun t => ((partner_orientation_spec X (deriv X) t * partner_orientation_spec V V t + partner_orientation_spec X X t * partner_orientation_spec V (deriv V) t -
      partner_orientation_spec X (deriv V) t * partner_orientation_spec V X t - partner_orientation_spec X V t * partner_orientation_spec V (deriv X) t) * partner_orientation_spec X X t -
      2 * (partner_orientation_spec X X t * partner_orientation_spec V V t - partner_orientation_spec X V t * partner_orientation_spec V X t) * partner_orientation_spec X (deriv X) t) *
      ((partner_orientation_spec X X t)⁻¹ * (partner_orientation_spec X X t)⁻¹ * (partner_orientation_spec X X t)⁻¹) with hpAux5
  have hEvDeriv : ∀ᶠ t in 𝓝 z, HasFDerivAt (fun s => (projectiveMetricSq (X s) (V s) : ℂ))
      (wirtingerLinearMap (derivExpr t) ((starRingEnd ℂ) (derivExpr t))) t := by
    filter_upwards [hX.eventually_analyticAt, hV.eventually_analyticAt,
      hX.continuousAt.eventually_ne hXNeZero2] with t hXtNe hYtNe hPremise
    have hDerived6 := self_pairing_ne_zero hPremise
    have hPairDeriv := has_fderiv_hermitian_pairing hXtNe hXtNe
    have hInvDeriv := has_wirtinger_fderiv_inv hPairDeriv hDerived6
    have h := has_wirtinger_fderiv_mul (has_wirtinger_fderiv_sub (has_wirtinger_fderiv_mul hPairDeriv (has_fderiv_hermitian_pairing hYtNe hYtNe))
      (has_wirtinger_fderiv_mul (has_fderiv_hermitian_pairing hXtNe hYtNe) (has_fderiv_hermitian_pairing hYtNe hXtNe))) (has_wirtinger_fderiv_mul hInvDeriv hInvDeriv)
    have hFunEq : (fun s => (projectiveMetricSq (X s) (V s) : ℂ)) = fun s => (partner_orientation_spec X X s * partner_orientation_spec V V s -
        partner_orientation_spec X V s * partner_orientation_spec V X s) * ((partner_orientation_spec X X s)⁻¹ * (partner_orientation_spec X X s)⁻¹) := by
      funext s; rw [projective_form_eq_dot_quotient, div_eq_mul_inv, pow_two, mul_inv]; rfl
    rw [← hFunEq] at h
    refine has_real_fderiv_of_dz_eq h ?_
    simp only [hpAux5]
    field_simp
    ring
  have hFDeriv2 : HasFDerivAt derivExpr _ z :=
    has_wirtinger_fderiv_mul (has_wirtinger_fderiv_sub (has_wirtinger_fderiv_mul (has_wirtinger_fderiv_sub (has_wirtinger_fderiv_sub (has_wirtinger_fderiv_add
      (has_wirtinger_fderiv_mul (has_fderiv_hermitian_pairing hX hX.deriv) (has_fderiv_hermitian_pairing hV hV))
      (has_wirtinger_fderiv_mul hρ (has_fderiv_hermitian_pairing hV hV.deriv)))
      (has_wirtinger_fderiv_mul (has_fderiv_hermitian_pairing hX hV.deriv) (has_fderiv_hermitian_pairing hV hX)))
      (has_wirtinger_fderiv_mul (has_fderiv_hermitian_pairing hX hV) (has_fderiv_hermitian_pairing hV hX.deriv))) hρ)
      (has_wirtinger_fderiv_mul (has_wirtinger_fderiv_mul (has_wirtinger_fderiv_const 2 z) (has_wirtinger_fderiv_sub
        (has_wirtinger_fderiv_mul hρ (has_fderiv_hermitian_pairing hV hV))
        (has_wirtinger_fderiv_mul (has_fderiv_hermitian_pairing hX hV) (has_fderiv_hermitian_pairing hV hX))))
        (has_fderiv_hermitian_pairing hX hX.deriv)))
      (has_wirtinger_fderiv_mul (has_wirtinger_fderiv_mul hi hi) hi)
  rw [levi_eq_re_dbar_of_dz hEvDeriv hFDeriv2, wirtinger_dz_of_has_fderiv hEvDeriv.self_of_nhds]
  have hRealPart3 : ∀ (L : ℝ) (E : ℂ), (L : ℂ) = E → L = E.re := fun L E h => by rw [← h, Complex.ofReal_re]
  have hn : ∀ w : ℂ, ‖w‖ ^ 2 = (w * (starRingEnd ℂ) w).re := fun w => by rw [Complex.mul_conj']; norm_cast
  have h2 : ∀ w : ℂ, 2 * w.re = (w + (starRingEnd ℂ) w).re := fun w => by rw [Complex.add_conj]; simp
  have h4 : ∀ a b c d : ℂ, a.re + b.re + c.re + d.re = (a + b + c + d).re := fun a b c d => by simp
  rw [hn, hn, h2, h4]
  apply hRealPart3
  push_cast [ofReal_normSq_eq_star_dotProduct2, projective_form_eq_dot_quotient]
  simp only [hpAux5, partner_orientation_spec, star_sub, star_smul, sub_dotProduct, dotProduct_sub, smul_dotProduct, dotProduct_smul,
    smul_eq_mul, map_sub, map_add, map_mul, map_neg, map_inv₀, map_div₀, map_pow, map_ofNat, conj_star_dot_eq_star_dot_swap,
    Complex.star_def, zero_mul, zero_add]
  have h0 : star (X z) ⬝ᵥ X z ≠ 0 := hBaseDerived
  field_simp
  ring

open ArithmeticCore.Hyperbolic2 in
theorem dbar_projection_coeff_sq_le {N : ℕ} (X V : ℂ → ComplexVec N) (z : ℂ) (hX : AnalyticAt ℂ X z)
    (hV : AnalyticAt ℂ V z) (hXNeZero2 : X z ≠ 0) :
    ‖wirtingerDbar (fun t => star (X t) ⬝ᵥ V t / normSq2 (X t)) z 1‖ ^ 2 ≤ projectiveMetricSq (X z) (deriv X z) * projectiveMetricSq (X z) (V z) := by
  have hP : (fun t => star (X t) ⬝ᵥ V t / (normSq2 (X t) : ℂ)) = fun t => partner_orientation_spec X V t * (partner_orientation_spec X X t)⁻¹ := by
    funext t; rw [ofReal_normSq_eq_star_dotProduct2, div_eq_mul_inv]; rfl
  have hBaseDerived := self_pairing_ne_zero hXNeZero2
  have hCombined16 := has_wirtinger_fderiv_mul (has_fderiv_hermitian_pairing hX hV) (has_wirtinger_fderiv_inv (has_fderiv_hermitian_pairing hX hX) hBaseDerived)
  rw [hP, wirtinger_dbar_of_has_fderiv hCombined16]
  have hr : 0 < normSq2 (X z) := normSq_pos14 hXNeZero2
  have hρ : star (X z) ⬝ᵥ X z ≠ 0 := hBaseDerived
  set u := deriv X z - (star (X z) ⬝ᵥ deriv X z / star (X z) ⬝ᵥ X z) • X z with hu
  set w := V z - (star (X z) ⬝ᵥ V z / star (X z) ⬝ᵥ X z) • X z with hw
  set q := partner_orientation_spec (deriv X) V z * (partner_orientation_spec X X z)⁻¹ +
    partner_orientation_spec X V z * (-(partner_orientation_spec X X z ^ 2)⁻¹ * partner_orientation_spec (deriv X) X z) with hq
  have c1 : q * (normSq2 (X z) : ℂ) = star u ⬝ᵥ w := by
    simp only [hq, hu, hw, partner_orientation_spec, ofReal_normSq_eq_star_dotProduct2, star_sub, star_smul, sub_dotProduct, dotProduct_sub,
      smul_dotProduct, dotProduct_smul, smul_eq_mul, map_div₀, conj_star_dot_eq_star_dot_swap, Complex.star_def]
    field_simp
    ring
  have c2 : ((projectiveMetricSq (X z) (deriv X z) * normSq2 (X z) : ℝ) : ℂ) = ((normSq2 u : ℝ) : ℂ) := by
    push_cast [ofReal_normSq_eq_star_dotProduct2, projective_form_eq_dot_quotient]
    simp only [hu, star_sub, star_smul, sub_dotProduct, dotProduct_sub,
      smul_dotProduct, dotProduct_smul, smul_eq_mul, map_div₀, conj_star_dot_eq_star_dot_swap, Complex.star_def]
    field_simp
    ring
  have hNormSqEq : ((projectiveMetricSq (X z) (V z) * normSq2 (X z) : ℝ) : ℂ) = ((normSq2 w : ℝ) : ℂ) := by
    push_cast [ofReal_normSq_eq_star_dotProduct2, projective_form_eq_dot_quotient]
    simp only [hw, star_sub, star_smul, sub_dotProduct, dotProduct_sub,
      smul_dotProduct, dotProduct_smul, smul_eq_mul, map_div₀, conj_star_dot_eq_star_dot_swap, Complex.star_def]
    field_simp
    ring
  have hNormMulEq : ‖q‖ * normSq2 (X z) = ‖star u ⬝ᵥ w‖ := by
    rw [← c1, norm_mul, Complex.norm_real, Real.norm_of_nonneg hr.le]
  have hDerivNormEq : projectiveMetricSq (X z) (deriv X z) * normSq2 (X z) = normSq2 u := by exact_mod_cast c2
  have hMassNormEq : projectiveMetricSq (X z) (V z) * normSq2 (X z) = normSq2 w := by exact_mod_cast hNormSqEq
  have cs := norm_star_dot_sq_le_sq_norm_mul u w
  rw [← hNormMulEq, ← hDerivNormEq, ← hMassNormEq] at cs
  have h5 : ‖q‖ ^ 2 * normSq2 (X z) ^ 2 ≤ (projectiveMetricSq (X z) (deriv X z) * projectiveMetricSq (X z) (V z)) * normSq2 (X z) ^ 2 := by
    nlinarith [cs]
  exact le_of_mul_le_mul_right h5 (by positivity)

end ArithmeticCore.Hyperbolic2.JointInitialConditionStep.ProjectiveWirtingerCalculus
