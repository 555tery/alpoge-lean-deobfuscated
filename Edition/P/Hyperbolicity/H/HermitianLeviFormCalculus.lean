/- Reading edition
Constructs a Hermitian matrix representing the Levi form and proves composition rules and
explicit derivative formulas for the squared Euclidean norm.
-/

import P.Hyperbolicity.A.AnalyticImplicationsForPeriodWeights

noncomputable section

open Complex Filter Topology

namespace ArithmeticCore.Hyperbolic2

variable {n : ℕ}

private def leviPairing (B : ComplexVec n →L[ℝ] ComplexVec n →L[ℝ] ℝ) (u w : ComplexVec n) : ℂ :=
  ((B u w + B (I • u) (I • w) : ℝ) : ℂ) / 4 + I * ((B (I • u) w - B u (I • w) : ℝ) : ℂ) / 4

private theorem complex_smul_eq_re_add_im2 (c : ℂ) (u : ComplexVec n) :
    c • u = c.re • u + c.im • (I • u) := by
  ext i
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Complex.real_smul]
  apply Complex.ext <;> simp; ring

private theorem levi_pairing_add_left (B : ComplexVec n →L[ℝ] ComplexVec n →L[ℝ] ℝ) (u₁ secondVec2 w : ComplexVec n) :
    leviPairing B (u₁ + secondVec2) w = leviPairing B u₁ w + leviPairing B secondVec2 w := by
  simp only [leviPairing, smul_add, map_add, add_apply]
  push_cast; ring

private theorem levi_pairing_add_right (B : ComplexVec n →L[ℝ] ComplexVec n →L[ℝ] ℝ) (u w₁ w₂ : ComplexVec n) :
    leviPairing B u (w₁ + w₂) = leviPairing B u w₁ + leviPairing B u w₂ := by
  simp only [leviPairing, smul_add, map_add]
  push_cast; ring

private theorem levi_pairing_smul_left (B : ComplexVec n →L[ℝ] ComplexVec n →L[ℝ] ℝ) (c : ℂ) (u w : ComplexVec n) :
    leviPairing B (c • u) w = (starRingEnd ℂ) c * leviPairing B u w := by
  have h1 := complex_smul_eq_re_add_im2 c u
  have h2 : I • (c • u) = c.re • (I • u) + (-c.im) • u := by
    rw [h1, smul_add, smul_comm I (c.re : ℝ), smul_comm I (c.im : ℝ), smul_smul, I_mul_I]
    simp [neg_smul]
  rw [leviPairing, leviPairing, h2, h1]
  simp only [map_add, map_smul, add_apply, smul_apply, smul_eq_mul]
  apply Complex.ext <;> simp <;> ring

private theorem levi_pairing_smul_right (B : ComplexVec n →L[ℝ] ComplexVec n →L[ℝ] ℝ) (c : ℂ) (u w : ComplexVec n) :
    leviPairing B u (c • w) = c * leviPairing B u w := by
  have h1 := complex_smul_eq_re_add_im2 c w
  have h2 : I • (c • w) = c.re • (I • w) + (-c.im) • w := by
    rw [h1, smul_add, smul_comm I (c.re : ℝ), smul_comm I (c.im : ℝ), smul_smul, I_mul_I]
    simp [neg_smul]
  rw [leviPairing, leviPairing, h2, h1]
  simp only [map_add, map_smul, smul_eq_mul]
  apply Complex.ext <;> simp <;> ring

private theorem levi_pairing_conj_symm (B : ComplexVec n →L[ℝ] ComplexVec n →L[ℝ] ℝ) (hB : ∀ u w, B u w = B w u)
    (u w : ComplexVec n) : leviPairing B w u = (starRingEnd ℂ) (leviPairing B u w) := by
  simp only [leviPairing]
  rw [hB w u, hB (I • w) (I • u), hB (I • w) u, hB w (I • u)]
  apply Complex.ext <;> simp only [Complex.conj_re, Complex.conj_im] <;> simp
  ring

private theorem levi_pairing_eq_matrix_form (B : ComplexVec n →L[ℝ] ComplexVec n →L[ℝ] ℝ) (v : ComplexVec n) :
    leviPairing B v v = star v ⬝ᵥ (Matrix.of fun j k => leviPairing B (Pi.single j 1) (Pi.single k 1)).mulVec v := by
  have hWitness : v = ∑ j, v j • (Pi.single j 1 : ComplexVec n) := by
    conv_lhs => rw [← Finset.univ_sum_single v]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [← Pi.single_smul', smul_eq_mul, mul_one]
  let L : ComplexVec n →+ ℂ := AddMonoidHom.mk' (fun u => leviPairing B u v) (levi_pairing_add_left B · · v)
  let R : ComplexVec n → ComplexVec n →+ ℂ := fun u => AddMonoidHom.mk' (leviPairing B u) (levi_pairing_add_right B u)
  have hL : leviPairing B v v = ∑ j, (starRingEnd ℂ) (v j) * leviPairing B (Pi.single j 1) v := by
    change L v = _
    conv_lhs => rw [hWitness]
    rw [map_sum]
    exact Finset.sum_congr rfl fun j _ => levi_pairing_smul_left B _ _ _
  have hR : ∀ j, leviPairing B (Pi.single j 1) v = ∑ k, v k * leviPairing B (Pi.single j 1) (Pi.single k 1) := by
    intro j
    change R _ v = _
    conv_lhs => rw [hWitness]
    rw [map_sum]
    exact Finset.sum_congr rfl fun k _ => levi_pairing_smul_right B _ _ _
  rw [hL]
  simp only [dotProduct, Matrix.mulVec, Pi.star_apply, Matrix.of_apply, hR]
  refine Finset.sum_congr rfl fun j _ => ?_
  congr 1
  refine Finset.sum_congr rfl fun k _ => ?_
  ring

private theorem exists_hermitian_levi_matrix (n : ℕ) (f : ComplexVec n → ℝ) (y : ComplexVec n) (hf : ContDiffAt ℝ 2 f y) :
    ∃ H : Matrix (Fin n) (Fin n) ℂ, H.IsHermitian ∧ ∀ v, leviForm2 f y v = (star v ⬝ᵥ H.mulVec v).re := by
  set B := fderiv ℝ (fderiv ℝ f) y with hBDef
  have hsymm : ∀ u w, B u w = B w u := by
    have := hf.isSymmSndFDerivAt (by simp [minSmoothness_of_isRCLikeNormedField])
    exact fun u w => this u w
  refine ⟨Matrix.of fun j k => leviPairing B (Pi.single j 1) (Pi.single k 1), ?_, fun v => ?_⟩
  · ext j k
    simp only [Matrix.conjTranspose_apply, Matrix.of_apply]
    rw [levi_pairing_conj_symm B hsymm]
    simp
  · rw [← levi_pairing_eq_matrix_form]
    simp [leviPairing, leviForm2, hBDef]

private theorem levi_comp_analytic (E F : Type) [NormedAddCommGroup E] [NormedSpace ℂ E]
    [NormedAddCommGroup F] [NormedSpace ℂ F] [CompleteSpace F]
    (f : F → ℝ) (g : E → F) (y v : E) (hf : ContDiffAt ℝ 2 f (g y)) (hg : AnalyticAt ℂ g y) :
    leviForm2 (f ∘ g) y v = leviForm2 f (g y) (fderiv ℂ g y v) := by
  have hfE : ∀ᶠ x in 𝓝 y, DifferentiableAt ℝ f (g x) :=
    hg.continuousAt.eventually ((hf.eventually (by simp)).mono fun p hp =>
      hp.differentiableAt (by norm_num))
  have hg4 : ∀ᶠ x in 𝓝 y, AnalyticAt ℂ g x := hg.eventually_analyticAt
  have hD : fderiv ℝ (f ∘ g) =ᶠ[𝓝 y] fun x =>
      (fderiv ℝ f (g x)).comp ((fderiv ℂ g x).restrictScalars ℝ) := by
    filter_upwards [hfE, hg4] with x hx hgx
    have hgd := hgx.differentiableAt
    rw [fderiv_comp x hx (hgd.restrictScalars ℝ), hgd.fderiv_restrictScalars ℝ]
  have hc : HasFDerivAt (fun x => fderiv ℝ f (g x))
      ((fderiv ℝ (fderiv ℝ f) (g y)).comp ((fderiv ℂ g y).restrictScalars ℝ)) y := by
    have h1 : DifferentiableAt ℝ (fderiv ℝ f) (g y) :=
      (hf.fderiv_right (m := 1) (by norm_num)).differentiableAt (by norm_num)
    exact h1.hasFDerivAt.comp y (hg.differentiableAt.hasFDerivAt.restrictScalars ℝ)
  have hd : HasFDerivAt (fun x => (fderiv ℂ g x).restrictScalars ℝ)
      (((ContinuousLinearMap.restrictScalarsL ℂ E F ℝ ℂ).comp
        (fderiv ℂ (fderiv ℂ g) y)).restrictScalars ℝ) y :=
    (((ContinuousLinearMap.restrictScalarsL ℂ E F ℝ ℂ).hasFDerivAt).comp y
      hg.fderiv.differentiableAt.hasFDerivAt).restrictScalars ℝ
  unfold leviForm2
  rw [hD.fderiv_eq.trans (hc.clm_comp hd).fderiv]
  simp [smul_smul]
  ring

private theorem levi_comp_real (E : Type) [NormedAddCommGroup E] [NormedSpace ℂ E] (χ : ℝ → ℝ)
    (f : E → ℝ) (y v : E) (hf : ContDiffAt ℝ 2 f y) (hχ : ContDiffAt ℝ 2 χ (f y)) :
    leviForm2 (χ ∘ f) y v =
      deriv χ (f y) * leviForm2 f y v + deriv (deriv χ) (f y) * ‖exists_conjugating (fun z => (f z : ℂ)) y v‖ ^ 2 := by
  have hLocal17 : ∀ᶠ x in 𝓝 y, DifferentiableAt ℝ f x :=
    (hf.eventually (by simp)).mono fun x hx => hx.differentiableAt (by norm_num)
  have hEventuallyLower : ∀ᶠ x in 𝓝 y, DifferentiableAt ℝ χ (f x) :=
    hf.continuousAt.eventually ((hχ.eventually (by simp)).mono fun t ht => ht.differentiableAt (by norm_num))
  have heq : fderiv ℝ (χ ∘ f) =ᶠ[𝓝 y] fun x => deriv χ (f x) • fderiv ℝ f x := by
    filter_upwards [hLocal17, hEventuallyLower] with x hx hx'
    exact (hx'.hasDerivAt.comp_hasFDerivAt x hx.hasFDerivAt).fderiv
  have hd : DifferentiableAt ℝ (fderiv ℝ f) y :=
    (hf.fderiv_right (m := 1) (by norm_num)).differentiableAt one_ne_zero
  have hDerivChi : DifferentiableAt ℝ (deriv χ) (f y) := by
    have h1 := (hχ.fderiv_right (m := 1) (by norm_num)).differentiableAt one_ne_zero
    exact h1.clm_apply (differentiableAt_const (1 : ℝ))
  have hc : HasFDerivAt (fun x => deriv χ (f x)) (deriv (deriv χ) (f y) • fderiv ℝ f y) y :=
    hDerivChi.hasDerivAt.comp_hasFDerivAt y (hf.differentiableAt (by norm_num)).hasFDerivAt
  have h2 : fderiv ℝ (fderiv ℝ (χ ∘ f)) y = deriv χ (f y) • fderiv ℝ (fderiv ℝ f) y +
      (deriv (deriv χ) (f y) • fderiv ℝ f y).smulRight (fderiv ℝ f y) := by
    rw [heq.fderiv_eq]
    exact (hc.smul hd.hasFDerivAt).fderiv
  have hDerivAux4 : fderiv ℝ (fun z => (f z : ℂ)) y = ofRealCLM.comp (fderiv ℝ f y) :=
    (ofRealCLM.hasFDerivAt.comp y (hf.differentiableAt (by norm_num)).hasFDerivAt).fderiv
  have hn : ‖exists_conjugating (fun z => (f z : ℂ)) y v‖ ^ 2 =
      ((fderiv ℝ f y v) ^ 2 + (fderiv ℝ f y (I • v)) ^ 2) / 4 := by
    rw [exists_conjugating, hDerivAux4, Complex.sq_norm, Complex.normSq_apply]
    simp
    ring
  rw [hn, leviForm2, leviForm2, h2]
  simp
  ring

private def sqNormDerivative (n : ℕ) : ComplexVec n →L[ℝ] ComplexVec n →L[ℝ] ℝ :=
  ∑ i : Fin n, (2 : ℝ) • ((ContinuousLinearMap.compL ℝ (ComplexVec n) ℂ ℝ).flip
    (ContinuousLinearMap.proj (R := ℝ) i)).comp ((innerSL ℝ (E := ℂ)).comp (ContinuousLinearMap.proj (R := ℝ) i))

private theorem sq_norm_derivative_apply (n : ℕ) (y v : ComplexVec n) :
    sqNormDerivative n y v = ∑ i, 2 * inner ℝ (y i) (v i) := by
  simp [sqNormDerivative]

private theorem hasFDerivAt_sq_norm (n : ℕ) (y : ComplexVec n) : HasFDerivAt normSq2 (sqNormDerivative n y) y := by
  have h : HasFDerivAt (fun z : ComplexVec n => ∑ i, ‖z i‖ ^ 2)
      (∑ i : Fin n, (2 • innerSL ℝ (y i)).comp (ContinuousLinearMap.proj (R := ℝ) i)) y :=
    HasFDerivAt.fun_sum fun i _ => by
      have := (hasStrictFDerivAt_norm_sq (y i)).hasFDerivAt.comp y
        (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin n => ℂ) i).hasFDerivAt
      exact this
  refine (show HasFDerivAt normSq2 _ y from h).congr_fderiv ?_
  ext v
  simp [sqNormDerivative, mul_add]

private theorem levi_and_partial_sq_norm (n : ℕ) (y v : ComplexVec n) :
    leviForm2 normSq2 y v = normSq2 v ∧ exists_conjugating (fun z => (normSq2 z : ℂ)) y v = star y ⬝ᵥ v := by
  have hd : fderiv ℝ normSq2 = sqNormDerivative n := funext fun z => (hasFDerivAt_sq_norm n z).fderiv
  constructor
  · rw [leviForm2, hd, ContinuousLinearMap.fderiv, sq_norm_derivative_apply, sq_norm_derivative_apply, normSq2]
    simp only [real_inner_self_eq_norm_sq, Pi.smul_apply, smul_eq_mul, norm_mul, norm_I, one_mul]
    rw [← Finset.sum_add_distrib, Finset.sum_div]
    refine Finset.sum_congr rfl fun i _ => ?_
    ring
  · have hc : fderiv ℝ (fun z => (normSq2 z : ℂ)) y = ofRealCLM.comp (sqNormDerivative n y) :=
      (ofRealCLM.hasFDerivAt.comp y (hasFDerivAt_sq_norm n y)).fderiv
    rw [exists_conjugating, hc]
    simp only [ContinuousLinearMap.comp_apply, ofRealCLM_apply, sq_norm_derivative_apply, dotProduct,
      Pi.star_apply, Pi.smul_apply, smul_eq_mul, Complex.inner, RCLike.star_def]
    push_cast
    rw [Finset.mul_sum, ← Finset.sum_sub_distrib, Finset.sum_div]
    refine Finset.sum_congr rfl fun i _ => ?_
    apply Complex.ext <;> simp <;> ring

theorem levi_calculus_base : leviFormCalculus :=
  ⟨exists_hermitian_levi_matrix, levi_comp_analytic, levi_comp_real, levi_and_partial_sq_norm⟩

end ArithmeticCore.Hyperbolic2
