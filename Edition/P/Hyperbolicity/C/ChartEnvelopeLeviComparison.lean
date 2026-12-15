/- Reading edition
Combines frame transformations, logarithmic chart corrections and admissible weight
approximation to derive a Levi trace bound for smooth functions touching the corrected
envelope from above.
-/

import P.Hyperbolicity.A.AnalyticImplicationsForPeriodWeights

noncomputable section

open MeasureTheory Metric Set Filter Topology Complex
open scoped ContDiff ComplexOrder

namespace ArithmeticCore.Hyperbolic2

variable {N n : ℕ}

private lemma levi_add_const_mul {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] {f h : E → ℝ} {y : E} (a : ℝ)
    (hf : ContDiffAt ℝ 2 f y) (hh : ContDiffAt ℝ 2 h y) (v : E) :
    leviForm2 (fun z => f z + a * h z) y v = leviForm2 f y v + a * leviForm2 h y v := by
  have hf1 : ∀ᶠ z in 𝓝 y, DifferentiableAt ℝ f z :=
    (hf.eventually (by simp)).mono fun z hz => hz.differentiableAt (by norm_num)
  have hLower : ∀ᶠ z in 𝓝 y, DifferentiableAt ℝ h z :=
    (hh.eventually (by simp)).mono fun z hz => hz.differentiableAt (by norm_num)
  have heq : fderiv ℝ (fun z => f z + a * h z) =ᶠ[𝓝 y] fun z => fderiv ℝ f z + a • fderiv ℝ h z := by
    filter_upwards [hf1, hLower] with z hfz hH3
    rw [fderiv_fun_add hfz (hH3.const_mul a), fderiv_const_mul hH3]
  have hDf2 : DifferentiableAt ℝ (fderiv ℝ f) y :=
    (hf.fderiv_right (m := 1) (by norm_num)).differentiableAt (by norm_num)
  have hDerivAux : DifferentiableAt ℝ (fderiv ℝ h) y :=
    (hh.fderiv_right (m := 1) (by norm_num)).differentiableAt (by norm_num)
  have hScalarAux4 : DifferentiableAt ℝ (fun z => a • fderiv ℝ h z) y := hDerivAux.const_smul a
  unfold leviForm2
  rw [heq.fderiv_eq, fderiv_fun_add hDf2 hScalarAux4, fderiv_fun_const_smul hDerivAux]
  simp only [add_apply, smul_apply, smul_eq_mul]
  ring

private lemma levi_congr_of_eventually_eq {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] {f h : E → ℝ} {y : E}
    (hfh : f =ᶠ[𝓝 y] h) (v : E) : leviForm2 f y v = leviForm2 h y v := by
  unfold leviForm2
  rw [hfh.fderiv.fderiv_eq]

private lemma levi_add_const {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] (f : E → ℝ) (b : ℝ) (y v : E) :
    leviForm2 (fun z => f z + b) y v = leviForm2 f y v := by
  unfold leviForm2
  have : fderiv ℝ (fun z => f z + b) = fderiv ℝ f := funext fun z => fderiv_add_const b
  rw [this]

private lemma cont_diff_gram_det {k : ℕ} : ContDiff ℝ ∞ (blockMinGram : (Fin k → ComplexVec N) → ℝ) := by
  have hE : ∀ a b : Fin k, ContDiff ℝ ∞ fun B : Fin k → ComplexVec N => star (B a) ⬝ᵥ B b := by
    intro a b
    simp only [dotProduct]
    refine ContDiff.sum fun i _ => ?_
    refine ContDiff.mul ?_ ?_
    · have h1 : ContDiff ℝ ∞ fun B : Fin k → ComplexVec N => B a i :=
        (contDiff_apply ℝ ℂ i).comp (contDiff_apply ℝ (ComplexVec N) a)
      exact (Complex.conjCLE.contDiff).comp h1
    · exact (contDiff_apply ℝ ℂ i).comp (contDiff_apply ℝ (ComplexVec N) b)
  have hDet20 : ContDiff ℝ ∞ fun B : Fin k → ComplexVec N => (Matrix.of fun a b => star (B a) ⬝ᵥ B b).det := by
    simp only [Matrix.det_apply]
    refine ContDiff.sum fun σ _ => ?_
    refine ContDiff.const_smul _ ?_
    exact contDiff_prod fun i _ => hE _ _
  exact Complex.reCLM.contDiff.comp hDet20

private lemma cont_diff_sq_norm : ContDiff ℝ ∞ (normSq2 : ComplexVec N → ℝ) := by
  unfold normSq2
  exact ContDiff.sum fun i _ => (contDiff_norm_sq ℝ).comp (contDiff_apply ℝ ℂ i)

private lemma analytic_at_chart_frame {χ : ComplexVec n → ComplexVec N} {U : Set (ComplexVec n)} (hU : IsOpen U)
    (hχ : AnalyticOnNhd ℂ χ U) {t : ComplexVec n} (ht : t ∈ U) : AnalyticAt ℂ (chartFrame2 χ) t := by
  rw [show chartFrame2 χ = fun x i => chartFrame2 χ x i from rfl, analyticAt_pi_iff]
  intro i
  refine Fin.cases ?_ (fun j => ?_) i
  · simpa [chartFrame2] using hχ t ht
  · have h1 : AnalyticAt ℂ (fderiv ℂ χ) t := hχ.fderiv_of_isOpen hU t ht
    have h2 : AnalyticAt ℂ (fun x => (ContinuousLinearMap.apply ℂ (ComplexVec N) (restrictToVar j)) (fderiv ℂ χ x)) t :=
      (ContinuousLinearMap.apply ℂ (ComplexVec N) (restrictToVar j)).analyticAt _ |>.comp h1
    simpa [chartFrame2] using h2

private lemma levi_log_norm_sq_eq_zero (hL : leviFormCalculus) (hG : GramExistenceAndDeterminantChange) {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
    {g : E → ℂ} {y : E} (hg : AnalyticAt ℂ g y) (hy : g y ≠ 0) (v : E) :
    leviForm2 (fun z => Real.log (‖g z‖ ^ 2)) y v = 0 := by
  set G : E → ComplexVec 1 := fun z _ => g z with hGEq2
  have hGAnalytic : AnalyticAt ℂ G y := analyticAt_pi_iff.2 fun _ => hg
  have hNonzero : G y ≠ 0 := fun h => hy (congrFun h 0)
  have hNormSq14 : ContDiff ℝ 2 (normSq2 : ComplexVec 1 → ℝ) :=
    ContDiff.sum fun i _ => (contDiff_norm_sq ℝ).comp (contDiff_apply ℝ ℂ i)
  have hpos : normSq2 (G y) ≠ 0 := by simp [normSq2, G, hy]
  have hcd : ContDiffAt ℝ 2 (fun x => Real.log (normSq2 x)) (G y) := hNormSq14.contDiffAt.log hpos
  have hFun : (fun z => Real.log (‖g z‖ ^ 2)) = (fun x : ComplexVec 1 => Real.log (normSq2 x)) ∘ G := by
    funext z; simp [normSq2, G]
  rw [hFun, hL.2.1 E (ComplexVec 1) (fun x => Real.log (normSq2 x)) G y v hcd hGAnalytic, ((hG 1 0).2 (G y) hNonzero).2 _ |>.1]
  simp only [projectiveMetricSq, normSq2, dotProduct, Fin.sum_univ_one, Pi.star_apply, norm_mul, mul_pow, RCLike.star_def,
    Complex.norm_conj]
  ring

private lemma frame_and_gram_det_change_basis (hG : GramExistenceAndDeterminantChange) (C : Cone N n) {y : ComplexVec N} (D : ComplexVec n →L[ℂ] ComplexVec N)
    (hfr : C.IsFrame2 y (Fin.cons y fun j => D (restrictToVar j))) (M : Matrix (Fin n) (Fin n) ℂ) (hM : M.det ≠ 0) :
    C.IsFrame2 y (Fin.cons y fun j => D (M j)) ∧
      blockMinGram (Fin.cons y fun j => D (M j) : Fin (n + 1) → ComplexVec N) =
        ‖M.det‖ ^ 2 * blockMinGram (Fin.cons y fun j => D (restrictToVar j) : Fin (n + 1) → ComplexVec N) := by
  set B : Fin (n + 1) → ComplexVec N := Fin.cons y fun j => D (restrictToVar j) with hB
  have hDAux6 : ∀ i, D (M i) = ∑ k, M i k • D (restrictToVar k) := by
    intro i
    have : M i = ∑ k, M i k • restrictToVar k := by
      ext l
      simp [restrictToVar, Finset.sum_apply, Pi.single_apply]
    conv_lhs => rw [this]
    simp [map_sum, map_smul]
  let M' : Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ :=
    fun a b => Fin.cases (Fin.cases 1 (fun _ => 0) b) (fun i => Fin.cases 0 (fun k => M i k) b) a
  have hComposite : (Fin.cons y fun j => D (M j) : Fin (n + 1) → ComplexVec N) = fun a => ∑ b, M' a b • B b := by
    funext a
    refine Fin.cases ?_ (fun i => ?_) a
    · simp [M', B, Fin.sum_univ_succ]
    · simp [M', B, Fin.sum_univ_succ, hDAux6]
  have hDet20 : M'.det = M.det := by
    rw [Matrix.det_succ_row_zero, Fin.sum_univ_succ]
    simp only [M', Fin.cases_zero, Fin.cases_succ, Fin.succAbove_zero]
    simp
    congr 1
  obtain ⟨-, hpos, hLin2⟩ := (hG N (n + 1)).1 B
  have hGram15 : blockMinGram (Fin.cons y fun j => D (M j) : Fin (n + 1) → ComplexVec N) = ‖M.det‖ ^ 2 * blockMinGram B := by
    rw [hComposite, hLin2 M', hDet20]
  refine ⟨⟨hfr.1, fun a => ?_, ?_⟩, hGram15⟩
  · refine Fin.cases ?_ (fun i => ?_) a
    · simpa [B] using hfr.2.1 0
    · intro j
      simp only [Fin.cons_succ, hDAux6, dotProduct_sum, dotProduct_smul]
      refine Finset.sum_eq_zero fun k _ => ?_
      have hk : C.IsTangent2 y (D (restrictToVar k)) := by simpa [B] using hfr.2.1 k.succ
      simp [hk j]
  · have hB0 : 0 < blockMinGram B := hpos.2 hfr.2.2
    have hMBound : 0 < ‖M.det‖ ^ 2 := by positivity
    exact ((hG N (n + 1)).1 _).2.1.1 (by rw [hGram15]; positivity)

private lemma envelope_le_of_admissible {C : MetricCone3 N n} {δ D : ℝ} {z : ComplexVec N} (hD : ∀ φ, C.isAdmissibleWeight2 δ φ → -D ≤ φ z)
    {φ : ComplexVec N → ℝ} (hφ : C.isAdmissibleWeight2 δ φ) : C.infimumEnvelope δ z ≤ φ z :=
  csInf_le ⟨-D, by rintro a ⟨ψ, hψ, rfl⟩; exact hD ψ hψ⟩ ⟨φ, hφ, rfl⟩

private lemma neg_le_envelope_of_forall (hS : AdmissibleWeightStability) {C : MetricCone3 N n} {δ D : ℝ} (hn : 0 < n) {z : ComplexVec N}
    (hD : ∀ φ, C.isAdmissibleWeight2 δ φ → -D ≤ φ z) : -D ≤ C.infimumEnvelope δ z := by
  obtain ⟨c, hc⟩ := (hS N n C δ hn).1
  exact le_csInf ⟨_, _, hc, rfl⟩ (by rintro a ⟨ψ, hψ, rfl⟩; exact hD ψ hψ)

private lemma exists_admissible_lt_envelope_add (hS : AdmissibleWeightStability) {C : MetricCone3 N n} {δ : ℝ} (hn : 0 < n) (z : ComplexVec N) {η : ℝ}
    (hη : 0 < η) : ∃ φ, C.isAdmissibleWeight2 δ φ ∧ φ z < C.infimumEnvelope δ z + η := by
  obtain ⟨c, hc⟩ := (hS N n C δ hn).1
  obtain ⟨a, ⟨φ, hφ, rfl⟩, ha⟩ :=
    Real.lt_sInf_add_pos (s := {a | ∃ ψ, C.isAdmissibleWeight2 δ ψ ∧ ψ z = a}) ⟨_, _, hc, rfl⟩ hη
  exact ⟨φ, hφ, ha⟩

private def chartCorrection (δ : ℝ) (χ : ComplexVec n → ComplexVec N) (g : ComplexVec n → ℂ) (s : ComplexVec n) : ℝ :=
  (1 + δ) * Real.log (blockMinGram (chartFrame2 χ s)) - (n + 1 - δ) * Real.log (normSq2 (χ s)) - (1 + δ) * Real.log (‖g s‖ ^ 2)

private lemma cont_diff_at_chart_correction (hG : GramExistenceAndDeterminantChange) {C : Cone N n} {δ : ℝ} {U : Set (ComplexVec n)}
    {χ : ComplexVec n → ComplexVec N} {g : ComplexVec n → ℂ} (hU : IsOpen U) (hχ : AnalyticOnNhd ℂ χ U)
    (hg : AnalyticOnNhd ℂ g U) {s : ComplexVec n} (hs : s ∈ U) (hfr : C.IsFrame2 (χ s) (chartFrame2 χ s)) (hgs : g s ≠ 0) :
    ContDiffAt ℝ ∞ (chartCorrection δ χ g) s := by
  have hIndexJ : ContDiffAt ℝ ∞ (chartFrame2 χ) s :=
    ((analytic_at_chart_frame hU hχ hs).restrictScalars (𝕜 := ℝ)).contDiffAt
  have hX : ContDiffAt ℝ ∞ χ s := ((hχ s hs).restrictScalars (𝕜 := ℝ)).contDiffAt
  have hgAux6 : ContDiffAt ℝ ∞ g s := ((hg s hs).restrictScalars (𝕜 := ℝ)).contDiffAt
  have hGram15 : 0 < blockMinGram (chartFrame2 χ s) := ((hG N (n + 1)).1 _).2.1.2 hfr.2.2
  have hy : χ s ≠ 0 := hfr.1.1
  have hNormSq14 : 0 < normSq2 (χ s) := by
    unfold normSq2
    obtain ⟨i, hi⟩ := Function.ne_iff.1 hy
    exact Finset.sum_pos' (fun j _ => by positivity) ⟨i, Finset.mem_univ _, by have := norm_pos_iff.2 hi; positivity⟩
  unfold chartCorrection
  refine ((contDiffAt_const.mul ((cont_diff_gram_det.contDiffAt.comp s hIndexJ).log hGram15.ne')).sub
    (contDiffAt_const.mul ((cont_diff_sq_norm.contDiffAt.comp s hX).log hNormSq14.ne'))).sub
    (contDiffAt_const.mul (((contDiff_norm_sq ℝ).contDiffAt.comp s hgAux6).log (by simp [hgs])))

private lemma triple_form_fderiv_eq_levi (hL : leviFormCalculus) (hG : GramExistenceAndDeterminantChange) (hF : FormRepresentationInput) {C : MetricCone3 N n} {δ : ℝ} {U : Set (ComplexVec n)}
    {χ : ComplexVec n → ComplexVec N} {g : ComplexVec n → ℂ} (hU : IsOpen U) (hχ : AnalyticOnNhd ℂ χ U)
    (hg : AnalyticOnNhd ℂ g U) (hfr : ∀ t ∈ U, C.IsFrame2 (χ t) (chartFrame2 χ t) ∧ g t ≠ 0)
    {φ : ComplexVec N → ℝ} (hφ : isScaleInvariantSmooth φ) {ψ' : ComplexVec n → ℝ} (hψ' : ContDiff ℝ ∞ ψ') {t₀ : ComplexVec n}
    (ht₀ : t₀ ∈ U) (heq : ∀ᶠ s in 𝓝 t₀, φ (χ s) + chartCorrection δ χ g s = ψ' s) (v : ComplexVec n) :
    C.tripleForm δ φ (χ t₀) (fderiv ℂ χ t₀ v) = leviForm2 ψ' t₀ v := by
  set L : ℂ → ComplexVec n := fun ζ => t₀ + ζ • v with hLDef
  have hLAnalytic : AnalyticAt ℂ L 0 := analyticAt_const.add (analyticAt_id.smul analyticAt_const)
  have hLBound : L 0 = t₀ := by simp [hLDef]
  have hLocal : HasDerivAt L v 0 := by
    have h := ((hasDerivAt_id (0 : ℂ)).smul_const v).const_add t₀
    rw [one_smul] at h
    exact h
  have hFamily : Tendsto L (𝓝 0) (𝓝 t₀) := by
    have := hLAnalytic.continuousAt.tendsto; rwa [hLBound] at this
  have hCompAnalytic : AnalyticAt ℂ (χ ∘ L) 0 := by
    have := hχ t₀ ht₀; rw [← hLBound] at this; exact this.comp hLAnalytic
  have hB2 : AnalyticAt ℂ (chartFrame2 χ ∘ L) 0 := by
    have := analytic_at_chart_frame hU hχ ht₀; rw [← hLBound] at this; exact this.comp hLAnalytic
  have hframes : ∀ᶠ ζ in 𝓝 (0 : ℂ), C.IsFrame2 ((χ ∘ L) ζ) ((chartFrame2 χ ∘ L) ζ) := by
    filter_upwards [hFamily (hU.mem_nhds ht₀)] with ζ hζ using (hfr _ hζ).1
  obtain ⟨-, hLevi⟩ := (hF N n C δ φ hφ).2.2.1 (χ ∘ L) (chartFrame2 χ ∘ L) 0 hCompAnalytic hB2 hframes
  have hXZero : (χ ∘ L) 0 = χ t₀ := by simp [hLBound]
  have hFieldAux : deriv (χ ∘ L) 0 = fderiv ℂ χ t₀ v := by
    have hChiDeriv : HasFDerivAt χ (fderiv ℂ χ t₀) t₀ := (hχ t₀ ht₀).differentiableAt.hasFDerivAt
    exact (hChiDeriv.comp_hasDerivAt_of_eq 0 hLocal hLBound.symm).deriv
  rw [hXZero, hFieldAux] at hLevi
  rw [← hLevi]
  have hloc : (fun ζ => weightedLogGramPotential δ φ ((χ ∘ L) ζ) ((chartFrame2 χ ∘ L) ζ)) =ᶠ[𝓝 0]
      fun ζ => (ψ' ∘ L) ζ + (1 + δ) * Real.log (‖(g ∘ L) ζ‖ ^ 2) := by
    filter_upwards [hFamily heq] with ζ hζ
    simp only [Set.mem_preimage, Set.mem_ofPred_eq] at hζ
    simp only [Function.comp_apply, weightedLogGramPotential] at hζ ⊢
    unfold chartCorrection at hζ
    linarith
  have hgSpec : AnalyticAt ℂ (g ∘ L) 0 := by
    have := hg t₀ ht₀; rw [← hLBound] at this; exact this.comp hLAnalytic
  have hZeroAux7 : (g ∘ L) 0 ≠ 0 := by simpa [hLBound] using (hfr t₀ ht₀).2
  have hPsiContDiff : ContDiffAt ℝ 2 (ψ' ∘ L) 0 :=
    hψ'.contDiffAt.of_le (by norm_num) |>.comp 0 (hLAnalytic.contDiffAt.restrict_scalars ℝ)
  have hLogTwo : ContDiffAt ℝ 2 (fun ζ => Real.log (‖(g ∘ L) ζ‖ ^ 2)) 0 := by
    refine ContDiffAt.log ?_ (by positivity)
    exact (contDiff_norm_sq ℝ).contDiffAt.comp 0 (hgSpec.contDiffAt.restrict_scalars ℝ)
  rw [levi_congr_of_eventually_eq hloc, levi_add_const_mul _ hPsiContDiff hLogTwo, levi_log_norm_sq_eq_zero hL hG hgSpec hZeroAux7, mul_zero, add_zero]
  have hchain := hL.2.1 ℂ (ComplexVec n) ψ' L 0 1 (by rw [hLBound]; exact hψ'.contDiffAt.of_le (by norm_num)) hLAnalytic
  rw [hchain, hLBound, hLocal.hasFDerivAt.fderiv]
  simp

private lemma test_function_bound_of_local_max (hL : leviFormCalculus) (hG : GramExistenceAndDeterminantChange) (hC : ConeGeometry3) (hF : FormRepresentationInput)
    (hS : AdmissibleWeightStability) (hPerturb2 : StrictMinorantOfLocalApproximation) (hE : TensorValuationExtension) {C : MetricCone3 N n} {δ : ℝ} {U : Set (ComplexVec n)}
    {χ : ComplexVec n → ComplexVec N} {g : ComplexVec n → ℂ} {w : ComplexVec n → ℝ} (hn : 0 < n) (hU : IsOpen U)
    (hχ : AnalyticOnNhd ℂ χ U) (hg : AnalyticOnNhd ℂ g U)
    (hfr : ∀ t ∈ U, C.IsFrame2 (χ t) (chartFrame2 χ t) ∧ g t ≠ 0)
    (hw : ∀ t ∈ U, w t = chartCorrection δ χ g t + C.infimumEnvelope δ (χ t)) {t₀ : ComplexVec n} (ht₀ : t₀ ∈ U) {D c : ℝ}
    (hD : ∀ φ, C.isAdmissibleWeight2 δ φ → -D ≤ φ (χ t₀)) (hc : 0 < c)
    (hq : c * (Real.exp D * normSq2 (χ t₀) ^ (n + 1)) ≤ blockMinGram (chartFrame2 χ t₀)) {ψ : ComplexVec n → ℝ}
    (hψ : ContDiff ℝ ∞ ψ) (hmax : IsLocalMax (w - ψ) t₀) : hasMongeAmpereLowerBound c ψ t₀ := by
  intro M hM
  by_contra hlt
  push Not at hlt
  obtain ⟨hLocal24, hg₀⟩ := hfr t₀ ht₀
  set y := χ t₀ with hy
  set ψ' : ComplexVec n → ℝ := fun s => ψ s + (w t₀ - ψ t₀) with hψ'
  have hPsiSmooth : ContDiff ℝ ∞ ψ' := hψ.add contDiff_const
  set Ψ : ComplexVec n → ℝ := fun s => ψ' s - chartCorrection δ χ g s with hΨ
  have hPsi11 : ∀ᶠ s in 𝓝 t₀, ContDiffAt ℝ ∞ Ψ s := by
    filter_upwards [hU.mem_nhds ht₀] with s hs
    exact hPsiSmooth.contDiffAt.sub (cont_diff_at_chart_correction hG hU hχ hg hs (hfr s hs).1 (hfr s hs).2)
  obtain ⟨φ', hPhiSmooth, hPhiSpec14⟩ := hE N n χ t₀ Ψ (hχ t₀ ht₀) hLocal24.2.2 hPsi11
  have hPsiEq3 : Ψ t₀ = C.infimumEnvelope δ y := by
    simp only [hΨ, hψ', hw t₀ ht₀]; ring
  have hPhiEq8 : φ' y = C.infimumEnvelope δ y := by rw [hPhiSpec14.self_of_nhds, hPsiEq3]
  have hW : ∀ᶠ s in 𝓝 t₀, s ∈ U ∧ φ' (χ s) = Ψ s ∧ (w - ψ) s ≤ (w - ψ) t₀ :=
    (show ∀ᶠ s in 𝓝 t₀, s ∈ U from hU.mem_nhds ht₀).and (hPhiSpec14.and hmax)
  have hEvApprox : ∀ᶠ z in 𝓝[C.periodPoints2] y, ∀ η > 0, ∃ φ, C.isAdmissibleWeight2 δ φ ∧ φ z < φ' z + η := by
    have growthLabelVertex := ((hC N n C.toCone).2.2 y hLocal24.1).2.2.2.2 χ t₀ (hχ t₀ ht₀) rfl
      (by filter_upwards [hU.mem_nhds ht₀] with s hs using (hfr s hs).1) _ hW
    filter_upwards [growthLabelVertex, self_mem_nhdsWithin] with z hzs hz η hη
    obtain ⟨s, ⟨hsU, hSurj, hMaximal5⟩, a, rfl⟩ := hzs
    have ha : a ≠ 0 := by rintro rfl; exact hz.1 (zero_smul _ _)
    obtain ⟨φ, hφ, hApprox59⟩ := exists_admissible_lt_envelope_add hS hn (χ s) hη
    refine ⟨φ, hφ, ?_⟩
    rw [hφ.1.2 a (χ s) ha, hPhiSmooth.2 a (χ s) ha, hSurj]
    have h1 := hw s hsU
    have h2 := hw t₀ ht₀
    simp only [Pi.sub_apply] at hMaximal5
    simp only [hΨ, hψ']
    linarith
  have hDet20 : M.det ≠ 0 := by
    intro h0; rw [h0, norm_zero] at hM; norm_num at hM
  obtain ⟨hConeLeft, hConeRight⟩ := frame_and_gram_det_change_basis hG C.toCone (fderiv ℂ χ t₀) hLocal24 M hDet20
  have hsup : C.IsGoodPoint3 δ φ' y := by
    refine ⟨fun j => fderiv ℂ χ t₀ (M j), hConeLeft, ?_, ?_⟩
    · have heq : ∀ᶠ s in 𝓝 t₀, φ' (χ s) + chartCorrection δ χ g s = ψ' s := by
        filter_upwards [hPhiSpec14] with s hs
        rw [hs]; simp only [hΨ]; ring
      calc ∑ j, C.tripleForm δ φ' y (fderiv ℂ χ t₀ (M j)) = ∑ j, leviForm2 ψ t₀ (M j) := by
            refine Finset.sum_congr rfl fun j _ => ?_
            rw [triple_form_fderiv_eq_levi hL hG hF hU hχ hg hfr hPhiSmooth hPsiSmooth ht₀ heq (M j)]
            exact levi_add_const ψ (w t₀ - ψ t₀) t₀ (M j)
        _ < n := hlt
    · have hG₀ : 0 < blockMinGram (chartFrame2 χ t₀) := ((hG N (n + 1)).1 _).2.1.2 hLocal24.2.2
      have hgr : blockMinGram (Fin.cons y fun j => fderiv ℂ χ t₀ (M j) : Fin (n + 1) → ComplexVec N) =
          ‖M.det‖ ^ 2 * blockMinGram (chartFrame2 χ t₀) := hConeRight
      rw [hgr, hPhiEq8]
      have hP : 0 ≤ normSq2 y ^ (n + 1) := pow_nonneg (Finset.sum_nonneg fun i _ => sq_nonneg _) _
      have hExp : Real.exp (-C.infimumEnvelope δ y) ≤ Real.exp D :=
        Real.exp_le_exp.2 (by linarith [neg_le_envelope_of_forall hS hn hD])
      have h1 : Real.exp (-C.infimumEnvelope δ y) * normSq2 y ^ (n + 1) ≤ Real.exp D * normSq2 y ^ (n + 1) :=
        mul_le_mul_of_nonneg_right hExp hP
      have h2 : c * (Real.exp D * normSq2 y ^ (n + 1)) < c * (‖M.det‖ ^ 2 * blockMinGram (chartFrame2 χ t₀)) := by
        nlinarith
      linarith [lt_of_mul_lt_mul_left h2 hc.le]
  obtain ⟨φ, hφ, hApprox59⟩ := hPerturb2 N n C δ φ' y hn hPhiSmooth hsup hEvApprox
  have := envelope_le_of_admissible hD hφ
  linarith

theorem right_comparison_condition : ChartEnvelopeViscosityStep := by
  intro hL hG hC hF hS hPerturb2 hE N n C δ U χ g w hn hU hχ hg hw
  have hfr : ∀ t ∈ U, C.IsFrame2 (χ t) (chartFrame2 χ t) ∧ g t ≠ 0 := fun t ht => ⟨(hw t ht).1, (hw t ht).2.1⟩
  have hw' : ∀ t ∈ U, w t = chartCorrection δ χ g t + C.infimumEnvelope δ (χ t) := by
    intro t ht; rw [(hw t ht).2.2.1]; simp only [weightedLogGramPotential, chartCorrection]; ring
  have hcont : ∀ t ∈ U, ContinuousAt (chartCorrection δ χ g) t := fun t ht =>
    (cont_diff_at_chart_correction hG hU hχ hg ht (hfr t ht).1 (hfr t ht).2).continuousAt
  have hBounded3 : ∀ t ∈ U, ∃ D, ∀ᶠ s in 𝓝 t, s ∈ U ∧ ∀ φ, C.isAdmissibleWeight2 δ φ → -D ≤ φ (χ s) := by
    intro t ht
    obtain ⟨D, hD⟩ := (hw t ht).2.2.2
    exact ⟨D, (show ∀ᶠ s in 𝓝 t, s ∈ U from hU.mem_nhds ht).and hD⟩
  refine ⟨⟨?_, ?_⟩, ?_⟩
  · intro t ht a ha
    obtain ⟨D, hD⟩ := hBounded3 t ht
    obtain ⟨φ, hφ, hApprox59⟩ := exists_admissible_lt_envelope_add hS hn (χ t) (sub_pos.2 ha)
    have hCharpolyRoot : χ t ≠ 0 := (hfr t ht).1.1.1
    have hφc : ContinuousAt (fun s => φ (χ s)) t :=
      (hφ.1.1.continuousOn.continuousAt (isOpen_compl_singleton.mem_nhds hCharpolyRoot)).comp (hχ t ht).continuousAt
    have hk : chartCorrection δ χ g t + φ (χ t) < a := by rw [hw' t ht] at hApprox59; linarith
    have hEvApprox := ((hcont t ht).add hφc).eventually (eventually_lt_nhds hk)
    refine Filter.Eventually.filter_mono nhdsWithin_le_nhds ?_
    filter_upwards [hEvApprox, hD] with s hs hsMem16
    simp only [Pi.add_apply] at hs
    rw [hw' s hsMem16.1]
    linarith [envelope_le_of_admissible hsMem16.2 hφ]
  · intro t ht
    obtain ⟨D, hD⟩ := hBounded3 t ht
    refine ⟨chartCorrection δ χ g t - 1 - D, ?_⟩
    filter_upwards [hD, (hcont t ht).eventually (eventually_gt_nhds (sub_one_lt (chartCorrection δ χ g t)))]
      with s hsMem16 hs
    rw [hw' s hsMem16.1]
    linarith [neg_le_envelope_of_forall hS hn hsMem16.2]
  · intro t ht
    obtain ⟨D, hD⟩ := hBounded3 t ht
    have hG₀ : 0 < blockMinGram (chartFrame2 χ t) := ((hG N (n + 1)).1 _).2.1.2 (hfr t ht).1.2.2
    have hNormSq14 : 0 < normSq2 (χ t) := by
      unfold normSq2
      obtain ⟨i, hi⟩ := Function.ne_iff.1 (hfr t ht).1.1.1
      exact Finset.sum_pos' (fun j _ => by positivity) ⟨i, Finset.mem_univ _, by have := norm_pos_iff.2 hi; positivity⟩
    set c := blockMinGram (chartFrame2 χ t) / (2 * (Real.exp D * normSq2 (χ t) ^ (n + 1))) with hcEq
    have hc : 0 < c := by positivity
    have hqt : 0 < blockMinGram (chartFrame2 χ t) - c * (Real.exp D * normSq2 (χ t) ^ (n + 1)) := by
      have hGenCond : c * (Real.exp D * normSq2 (χ t) ^ (n + 1)) = blockMinGram (chartFrame2 χ t) / 2 := by
        rw [hcEq]; field_simp
      linarith
    have hqc : ContinuousAt (fun s => blockMinGram (chartFrame2 χ s) - c * (Real.exp D * normSq2 (χ s) ^ (n + 1))) t :=
      (cont_diff_gram_det.continuous.continuousAt.comp (analytic_at_chart_frame hU hχ ht).continuousAt).sub
        (continuousAt_const.mul (continuousAt_const.mul
          ((cont_diff_sq_norm.continuous.continuousAt.comp (hχ t ht).continuousAt).pow _)))
    obtain ⟨r, hr, hball⟩ := Metric.mem_nhds_iff.1 (hD.and (hqc.eventually (eventually_gt_nhds hqt)))
    refine ⟨r, hr, c, hc, ?_⟩
    intro s hs ψ hψ hmax
    obtain ⟨⟨hsU, hsMem16⟩, hsq⟩ := hball hs
    exact test_function_bound_of_local_max hL hG hC hF hS hPerturb2 hE hn hU hχ hg hfr hw' hsU hsMem16 hc (by simp at hsq; linarith)
      hψ hmax

end ArithmeticCore.Hyperbolic2
