/- Reading edition
Constructs a smooth logarithmic correction in analytic coordinates, identifies the
corrected Levi form with the triple form, and derives a local maximum comparison.
-/

import P.Hyperbolicity.P.ProofStepInterfaceProps

noncomputable section

open MeasureTheory Metric Set Filter Topology Complex
open scoped ContDiff ComplexOrder

namespace ArithmeticCore.Hyperbolic2.Log2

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

private lemma levi_congr_of_eventuallyEq {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] {f h : E → ℝ} {y : E}
    (hfh : f =ᶠ[𝓝 y] h) (v : E) : leviForm2 f y v = leviForm2 h y v := by
  unfold leviForm2
  rw [hfh.fderiv.fderiv_eq]

private lemma levi_add_const {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] (f : E → ℝ) (b : ℝ) (y v : E) :
    leviForm2 (fun z => f z + b) y v = leviForm2 f y v := by
  unfold leviForm2
  have : fderiv ℝ (fun z => f z + b) = fderiv ℝ f := funext fun z => fderiv_add_const b
  rw [this]

private lemma contDiff_gram_det {k : ℕ} : ContDiff ℝ ∞ (blockMinGram : (Fin k → ComplexVec N) → ℝ) := by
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

private lemma cont_diff_sq_norm3 : ContDiff ℝ ∞ (normSq2 : ComplexVec N → ℝ) := by
  unfold normSq2
  exact ContDiff.sum fun i _ => (contDiff_norm_sq ℝ).comp (contDiff_apply ℝ ℂ i)

private lemma analyticAt_chart_frame {χ : ComplexVec n → ComplexVec N} {U : Set (ComplexVec n)} (hU : IsOpen U)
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
  have hSmooth25 : ContDiff ℝ 2 (normSq2 : ComplexVec 1 → ℝ) :=
    ContDiff.sum fun i _ => (contDiff_norm_sq ℝ).comp (contDiff_apply ℝ ℂ i)
  have hpos : normSq2 (G y) ≠ 0 := by simp [normSq2, G, hy]
  have hcd : ContDiffAt ℝ 2 (fun x => Real.log (normSq2 x)) (G y) := hSmooth25.contDiffAt.log hpos
  have hFun : (fun z => Real.log (‖g z‖ ^ 2)) = (fun x : ComplexVec 1 => Real.log (normSq2 x)) ∘ G := by
    funext z; simp [normSq2, G]
  rw [hFun, hL.2.1 E (ComplexVec 1) (fun x => Real.log (normSq2 x)) G y v hcd hGAnalytic, ((hG 1 0).2 (G y) hNonzero).2 _ |>.1]
  simp only [projectiveMetricSq, normSq2, dotProduct, Fin.sum_univ_one, Pi.star_apply, norm_mul, mul_pow, RCLike.star_def,
    Complex.norm_conj]
  ring


private lemma analytic_at_mv_polynomial_eval4 {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] {f : E → ComplexVec N} {x : E}
    (hf : AnalyticAt ℂ f x) (p : MvPolynomial (Fin N) ℂ) : AnalyticAt ℂ (fun s => MvPolynomial.eval (f s) p) x := by
  induction p using MvPolynomial.induction_on with
  | C a => simpa using analyticAt_const
  | add p q hp hq =>
    simp only [map_add]
    exact hp.add hq
  | mul_X p i hp =>
    simp only [map_mul, MvPolynomial.eval_X]
    exact hp.mul (analyticAt_pi_iff.1 hf i)

private lemma row_combination_sum_smul {R P m : ℕ} (σ : Fin R → Fin P → MvPolynomial (Fin N) ℂ) (y : ComplexVec N)
    (a : Fin m → ℂ) (c : Fin m → ComplexVec R) : evalFieldCombination σ y (∑ k, a k • c k) = ∑ k, a k • evalFieldCombination σ y (c k) := by
  funext l
  simp only [evalFieldCombination, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun i _ => by ring

private lemma analytic_at_value_frame (C : Pair N n) {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
    {X : E → ComplexVec N} {c : E → Fin n → ComplexVec C.R} {x : E} (hX : AnalyticAt ℂ X x) (hc : AnalyticAt ℂ c x) :
    AnalyticAt ℂ (fun s => C.valueFrame (X s) (c s)) x := by
  rw [analyticAt_pi_iff]
  intro b
  rw [analyticAt_pi_iff]
  intro a
  refine Fin.cases ?_ (fun j => ?_) b
  · simpa [Pair.valueFrame] using analytic_at_mv_polynomial_eval4 hX (C.euler a)
  · simp only [Pair.valueFrame, Fin.cons_succ, evalFieldCombination]
    refine Finset.analyticAt_fun_sum _ fun i _ => ?_
    exact (analyticAt_pi_iff.1 (analyticAt_pi_iff.1 hc j) i).mul (analytic_at_mv_polynomial_eval4 hX _)

private lemma value_frame_change_basis (hG : GramExistenceAndDeterminantChange) (C : Pair N n) {y : ComplexVec N} {c : Fin n → ComplexVec C.R}
    (D : ComplexVec n →L[ℂ] ComplexVec N) (hc : C.IsPolyBasis y c) (hD : ∀ j, evalFieldCombination C.field y (c j) = D (restrictToVar j))
    (M : Matrix (Fin n) (Fin n) ℂ) (hM : M.det ≠ 0) :
    C.IsPolyBasis y (fun j => ∑ k, M j k • c k) ∧ (∀ j, evalFieldCombination C.field y (∑ k, M j k • c k) = D (M j)) ∧
      blockMinGram (C.valueFrame y fun j => ∑ k, M j k • c k) = ‖M.det‖ ^ 2 * blockMinGram (C.valueFrame y c) := by
  have hDAux6 : ∀ i, D (M i) = ∑ k, M i k • D (restrictToVar k) := by
    intro i
    have : M i = ∑ k, M i k • restrictToVar k := by
      ext l
      simp [restrictToVar, Finset.sum_apply, Pi.single_apply]
    conv_lhs => rw [this]
    simp [map_sum, map_smul]
  let M' : Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ :=
    fun a b => Fin.cases (Fin.cases 1 (fun _ => 0) b) (fun i => Fin.cases 0 (fun k => M i k) b) a
  have hComposite : C.valueFrame y (fun j => ∑ k, M j k • c k) = fun a => ∑ b, M' a b • C.valueFrame y c b := by
    funext a
    refine Fin.cases ?_ (fun i => ?_) a
    · simp [M', Pair.valueFrame, Fin.sum_univ_succ]
    · simp [M', Pair.valueFrame, Fin.sum_univ_succ, row_combination_sum_smul]
  have hDet20 : M'.det = M.det := by
    rw [Matrix.det_succ_row_zero, Fin.sum_univ_succ]
    simp only [M', Fin.cases_zero, Fin.cases_succ, Fin.succAbove_zero]
    simp
    congr 1
  obtain ⟨-, hpos, hLin2⟩ := (hG C.P (n + 1)).1 (C.valueFrame y c)
  have hGram12 : blockMinGram (C.valueFrame y fun j => ∑ k, M j k • c k) = ‖M.det‖ ^ 2 * blockMinGram (C.valueFrame y c) := by
    rw [hComposite, hLin2 M', hDet20]
  refine ⟨⟨hc.1, ?_⟩, fun j => ?_, hGram12⟩
  · have h0 : 0 < blockMinGram (C.valueFrame y c) := hpos.2 hc.2
    have hMBound : 0 < ‖M.det‖ ^ 2 := by positivity
    exact ((hG C.P (n + 1)).1 _).2.1.1 (by rw [hGram12]; positivity)
  · rw [row_combination_sum_smul, hDAux6]
    simp only [hD]

private lemma envelope_le_admissible {C : MetricCone3 N n} {δ D : ℝ} {z : ComplexVec N} (hD : ∀ φ, C.isAdmissibleWeight2 δ φ → -D ≤ φ z)
    {φ : ComplexVec N → ℝ} (hφ : C.isAdmissibleWeight2 δ φ) : C.infimumEnvelope δ z ≤ φ z :=
  csInf_le ⟨-D, by rintro a ⟨ψ, hψ, rfl⟩; exact hD ψ hψ⟩ ⟨φ, hφ, rfl⟩

private lemma lower_bound_le_envelope (hS : AdmissibleWeightStability) {C : MetricCone3 N n} {δ D : ℝ} (hn : 0 < n) {z : ComplexVec N}
    (hD : ∀ φ, C.isAdmissibleWeight2 δ φ → -D ≤ φ z) : -D ≤ C.infimumEnvelope δ z := by
  obtain ⟨c, hc⟩ := (hS N n C δ hn).1
  exact le_csInf ⟨_, _, hc, rfl⟩ (by rintro a ⟨ψ, hψ, rfl⟩; exact hD ψ hψ)

private lemma exists_admissible_near_envelope (hS : AdmissibleWeightStability) {C : MetricCone3 N n} {δ : ℝ} (hn : 0 < n) (z : ComplexVec N) {η : ℝ}
    (hη : 0 < η) : ∃ φ, C.isAdmissibleWeight2 δ φ ∧ φ z < C.infimumEnvelope δ z + η := by
  obtain ⟨c, hc⟩ := (hS N n C δ hn).1
  obtain ⟨a, ⟨φ, hφ, rfl⟩, ha⟩ :=
    Real.lt_sInf_add_pos (s := {a | ∃ ψ, C.isAdmissibleWeight2 δ ψ ∧ ψ z = a}) ⟨_, _, hc, rfl⟩ hη
  exact ⟨φ, hφ, ha⟩


private def chartLogCorrection (C : Pair N n) (δ : ℝ) (χ : ComplexVec n → ComplexVec N) (c : ComplexVec n → Fin n → ComplexVec C.R)
    (g : ComplexVec n → ℂ) (s : ComplexVec n) : ℝ :=
  (1 + δ) * Real.log (blockMinGram (C.valueFrame (χ s) (c s))) - ((n + 1) * (C.k + 1) - δ) * Real.log (normSq2 (χ s)) -
    (1 + δ) * Real.log (‖g s‖ ^ 2)

private lemma sq_norm_pos_of_ne_zero {y : ComplexVec N} (hy : y ≠ 0) : 0 < normSq2 y := by
  unfold normSq2
  obtain ⟨i, hi⟩ := Function.ne_iff.1 hy
  exact Finset.sum_pos' (fun j _ => by positivity) ⟨i, Finset.mem_univ _, by have := norm_pos_iff.2 hi; positivity⟩

private lemma contDiffAt_chart_log_correction (hG : GramExistenceAndDeterminantChange) {C : Pair N n} {δ : ℝ} {U : Set (ComplexVec n)}
    {χ : ComplexVec n → ComplexVec N} {c : ComplexVec n → Fin n → ComplexVec C.R} {g : ComplexVec n → ℂ} (hχ : AnalyticOnNhd ℂ χ U)
    (hc : AnalyticOnNhd ℂ c U) (hg : AnalyticOnNhd ℂ g U) {s : ComplexVec n} (hs : s ∈ U)
    (hb : C.IsPolyBasis (χ s) (c s)) (hgs : g s ≠ 0) : ContDiffAt ℝ ∞ (chartLogCorrection C δ χ c g) s := by
  have hV : ContDiffAt ℝ ∞ (fun s => C.valueFrame (χ s) (c s)) s :=
    ((analytic_at_value_frame C (hχ s hs) (hc s hs)).restrictScalars (𝕜 := ℝ)).contDiffAt
  have hX : ContDiffAt ℝ ∞ χ s := ((hχ s hs).restrictScalars (𝕜 := ℝ)).contDiffAt
  have hgAux6 : ContDiffAt ℝ ∞ g s := ((hg s hs).restrictScalars (𝕜 := ℝ)).contDiffAt
  have hGram12 : 0 < blockMinGram (C.valueFrame (χ s) (c s)) := ((hG C.P (n + 1)).1 _).2.1.2 hb.2
  have hSmooth25 : 0 < normSq2 (χ s) := sq_norm_pos_of_ne_zero hb.1.1
  unfold chartLogCorrection
  exact ((contDiffAt_const.mul ((contDiff_gram_det.contDiffAt.comp s hV).log hGram12.ne')).sub
    (contDiffAt_const.mul ((cont_diff_sq_norm3.contDiffAt.comp s hX).log hSmooth25.ne'))).sub
    (contDiffAt_const.mul (((contDiff_norm_sq ℝ).contDiffAt.comp s hgAux6).log (by simp [hgs])))

private lemma triple_form_eq_corrected_levi (hL : leviFormCalculus) (hG : GramExistenceAndDeterminantChange) (hF : FormRepresentationInput) {C : MetricCone3 N n} {δ : ℝ}
    {U : Set (ComplexVec n)} {χ : ComplexVec n → ComplexVec N} {c : ComplexVec n → Fin n → ComplexVec C.R} {g : ComplexVec n → ℂ}
    (hU : IsOpen U) (hχ : AnalyticOnNhd ℂ χ U) (hc : AnalyticOnNhd ℂ c U) (hg : AnalyticOnNhd ℂ g U)
    (hfr : ∀ t ∈ U, C.IsPolyBasis (χ t) (c t) ∧ g t ≠ 0) {φ : ComplexVec N → ℝ} (hφ : isScaleInvariantSmooth φ)
    {ψ' : ComplexVec n → ℝ} (hψ' : ContDiff ℝ ∞ ψ') {t₀ : ComplexVec n} (ht₀ : t₀ ∈ U)
    (heq : ∀ᶠ s in 𝓝 t₀, φ (χ s) + chartLogCorrection C.toPair δ χ c g s = ψ' s) (v : ComplexVec n) :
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
  have hcLarge : AnalyticAt ℂ (c ∘ L) 0 := by
    have := hc t₀ ht₀; rw [← hLBound] at this; exact this.comp hLAnalytic
  have hEventually10 : ∀ᶠ ζ in 𝓝 (0 : ℂ), C.IsPolyBasis ((χ ∘ L) ζ) ((c ∘ L) ζ) := by
    filter_upwards [hFamily (hU.mem_nhds ht₀)] with ζ hζ using (hfr _ hζ).1
  obtain ⟨-, hLevi⟩ := (hF N n C δ φ hφ).2.2.1 (χ ∘ L) (c ∘ L) 0 hCompAnalytic hcLarge hEventually10
  have hXZero : (χ ∘ L) 0 = χ t₀ := by simp [hLBound]
  have hFieldAux : deriv (χ ∘ L) 0 = fderiv ℂ χ t₀ v := by
    have hChiDeriv : HasFDerivAt χ (fderiv ℂ χ t₀) t₀ := (hχ t₀ ht₀).differentiableAt.hasFDerivAt
    exact (hChiDeriv.comp_hasDerivAt_of_eq 0 hLocal hLBound.symm).deriv
  rw [hXZero, hFieldAux] at hLevi
  rw [← hLevi]
  have hloc : (fun ζ => C.weightedLogGramPotential δ φ ((χ ∘ L) ζ) ((c ∘ L) ζ)) =ᶠ[𝓝 0]
      fun ζ => (ψ' ∘ L) ζ + (1 + δ) * Real.log (‖(g ∘ L) ζ‖ ^ 2) := by
    filter_upwards [hFamily heq] with ζ hζ
    simp only [Set.mem_preimage, Set.mem_ofPred_eq] at hζ
    simp only [Function.comp_apply, Pair.weightedLogGramPotential] at hζ ⊢
    unfold chartLogCorrection at hζ
    linarith
  have hgSpec : AnalyticAt ℂ (g ∘ L) 0 := by
    have := hg t₀ ht₀; rw [← hLBound] at this; exact this.comp hLAnalytic
  have hZeroAux7 : (g ∘ L) 0 ≠ 0 := by simpa [hLBound] using (hfr t₀ ht₀).2
  have hPsiContDiff : ContDiffAt ℝ 2 (ψ' ∘ L) 0 :=
    hψ'.contDiffAt.of_le (by norm_num) |>.comp 0 (hLAnalytic.contDiffAt.restrict_scalars ℝ)
  have hLogTwo : ContDiffAt ℝ 2 (fun ζ => Real.log (‖(g ∘ L) ζ‖ ^ 2)) 0 := by
    refine ContDiffAt.log ?_ (by positivity)
    exact (contDiff_norm_sq ℝ).contDiffAt.comp 0 (hgSpec.contDiffAt.restrict_scalars ℝ)
  rw [levi_congr_of_eventuallyEq hloc, levi_add_const_mul _ hPsiContDiff hLogTwo, levi_log_norm_sq_eq_zero hL hG hgSpec hZeroAux7, mul_zero, add_zero]
  have hchain := hL.2.1 ℂ (ComplexVec n) ψ' L 0 1 (by rw [hLBound]; exact hψ'.contDiffAt.of_le (by norm_num)) hLAnalytic
  rw [hchain, hLBound, hLocal.hasFDerivAt.fderiv]
  simp

private lemma comparison_at_local_max (hL : leviFormCalculus) (hG : GramExistenceAndDeterminantChange) (hC : ConeGeometry3) (hE : TensorValuationExtension) (hF : FormRepresentationInput)
    (hS : AdmissibleWeightStability) (hApproxExists2 : StrictMinorantOfLocalApproximation) {C : MetricCone3 N n} {δ : ℝ} {U : Set (ComplexVec n)} {χ : ComplexVec n → ComplexVec N}
    {c : ComplexVec n → Fin n → ComplexVec C.R} {g : ComplexVec n → ℂ} {w : ComplexVec n → ℝ} (hn : 0 < n) (hU : IsOpen U)
    (hχ : AnalyticOnNhd ℂ χ U) (hc : AnalyticOnNhd ℂ c U) (hg : AnalyticOnNhd ℂ g U)
    (hfr : ∀ t ∈ U, C.IsFrame2 (χ t) (chartFrame2 χ t) ∧ C.IsPolyBasis (χ t) (c t) ∧
      (∀ j, evalFieldCombination C.field (χ t) (c t j) = fderiv ℂ χ t (restrictToVar j)) ∧ g t ≠ 0)
    (hw : ∀ t ∈ U, w t = chartLogCorrection C.toPair δ χ c g t + C.infimumEnvelope δ (χ t)) {t₀ : ComplexVec n} (ht₀ : t₀ ∈ U)
    {D κ : ℝ} (hD : ∀ φ, C.isAdmissibleWeight2 δ φ → -D ≤ φ (χ t₀)) (hκ : 0 < κ)
    (hq : κ * (Real.exp D * normSq2 (χ t₀) ^ ((n + 1) * (C.k + 1))) ≤ blockMinGram (C.valueFrame (χ t₀) (c t₀)))
    {ψ : ComplexVec n → ℝ} (hψ : ContDiff ℝ ∞ ψ) (hmax : IsLocalMax (w - ψ) t₀) : hasMongeAmpereLowerBound κ ψ t₀ := by
  intro M hM
  by_contra hlt
  push Not at hlt
  obtain ⟨hLocal24, hb₀, hDAux, -⟩ := hfr t₀ ht₀
  have hbg : ∀ t ∈ U, C.IsPolyBasis (χ t) (c t) ∧ g t ≠ 0 := fun t ht => ⟨(hfr t ht).2.1, (hfr t ht).2.2.2⟩
  set y := χ t₀ with hy
  set ψ' : ComplexVec n → ℝ := fun s => ψ s + (w t₀ - ψ t₀) with hψ'
  have hPsiSmooth : ContDiff ℝ ∞ ψ' := hψ.add contDiff_const
  set Ψ : ComplexVec n → ℝ := fun s => ψ' s - chartLogCorrection C.toPair δ χ c g s with hΨ
  have hPsi11 : ∀ᶠ s in 𝓝 t₀, ContDiffAt ℝ ∞ Ψ s := by
    filter_upwards [hU.mem_nhds ht₀] with s hs
    exact hPsiSmooth.contDiffAt.sub (contDiffAt_chart_log_correction hG hχ hc hg hs (hbg s hs).1 (hbg s hs).2)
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
    obtain ⟨φ, hφ, hApprox59⟩ := exists_admissible_near_envelope hS hn (χ s) hη
    refine ⟨φ, hφ, ?_⟩
    rw [hφ.1.2 a (χ s) ha, hPhiSmooth.2 a (χ s) ha, hSurj]
    have h1 := hw s hsU
    have h2 := hw t₀ ht₀
    simp only [Pi.sub_apply] at hMaximal5
    simp only [hΨ, hψ']
    linarith
  have hDet20 : M.det ≠ 0 := by
    intro h0; rw [h0, norm_zero] at hM; norm_num at hM
  obtain ⟨hValueChange, hFrameChange, hDetChange⟩ := value_frame_change_basis hG C.toPair (fderiv ℂ χ t₀) hb₀ hDAux M hDet20
  have hsup : C.IsGoodPoint3 δ φ' y := by
    refine ⟨fun j => ∑ k, M j k • c t₀ k, hValueChange, ?_, ?_⟩
    · have heq : ∀ᶠ s in 𝓝 t₀, φ' (χ s) + chartLogCorrection C.toPair δ χ c g s = ψ' s := by
        filter_upwards [hPhiSpec14] with s hs
        rw [hs]; simp only [hΨ]; ring
      calc ∑ j, C.tripleForm δ φ' y (evalFieldCombination C.field y (∑ k, M j k • c t₀ k)) = ∑ j, leviForm2 ψ t₀ (M j) := by
            refine Finset.sum_congr rfl fun j _ => ?_
            rw [hFrameChange j, triple_form_eq_corrected_levi hL hG hF hU hχ hc hg hbg hPhiSmooth hPsiSmooth ht₀ heq (M j)]
            exact levi_add_const ψ (w t₀ - ψ t₀) t₀ (M j)
        _ < n := hlt
    · rw [hDetChange, hPhiEq8]
      have hP : 0 ≤ normSq2 y ^ ((n + 1) * (C.k + 1)) := pow_nonneg (Finset.sum_nonneg fun i _ => sq_nonneg _) _
      have hExp : Real.exp (-C.infimumEnvelope δ y) ≤ Real.exp D :=
        Real.exp_le_exp.2 (by linarith [lower_bound_le_envelope hS hn hD])
      have h1 : Real.exp (-C.infimumEnvelope δ y) * normSq2 y ^ ((n + 1) * (C.k + 1)) ≤
          Real.exp D * normSq2 y ^ ((n + 1) * (C.k + 1)) :=
        mul_le_mul_of_nonneg_right hExp hP
      have h2 : κ * (Real.exp D * normSq2 y ^ ((n + 1) * (C.k + 1))) <
          κ * (‖M.det‖ ^ 2 * blockMinGram (C.valueFrame y (c t₀))) := by
        have hG₀ : 0 < blockMinGram (C.valueFrame y (c t₀)) := ((hG C.P (n + 1)).1 _).2.1.2 hb₀.2
        have h3 := mul_lt_mul_of_pos_right hM hG₀
        rw [← mul_assoc]
        linarith
      linarith [lt_of_mul_lt_mul_left h2 hκ.le]
  obtain ⟨φ, hφ, hApprox59⟩ := hApproxExists2 N n C δ φ' y hn hPhiSmooth hsup hEvApprox
  have := envelope_le_admissible hD hφ
  linarith

theorem right_comparison_condition : ConsequenceOfTensorExtensionAndBound := by
  intro hL hG hC hE hF hS hApproxExists2 N n C δ U χ c g w hn hU hχ hc hg hw
  have hfr : ∀ t ∈ U, C.IsFrame2 (χ t) (chartFrame2 χ t) ∧ C.IsPolyBasis (χ t) (c t) ∧
      (∀ j, evalFieldCombination C.field (χ t) (c t j) = fderiv ℂ χ t (restrictToVar j)) ∧ g t ≠ 0 :=
    fun t ht => ⟨(hw t ht).1, (hw t ht).2.1, (hw t ht).2.2.1, (hw t ht).2.2.2.1⟩
  have hw' : ∀ t ∈ U, w t = chartLogCorrection C.toPair δ χ c g t + C.infimumEnvelope δ (χ t) := by
    intro t ht; rw [(hw t ht).2.2.2.2.1]; simp only [Pair.weightedLogGramPotential, chartLogCorrection]; ring
  have hcont : ∀ t ∈ U, ContinuousAt (chartLogCorrection C.toPair δ χ c g) t := fun t ht =>
    (contDiffAt_chart_log_correction hG hχ hc hg ht (hfr t ht).2.1 (hfr t ht).2.2.2).continuousAt
  have hBounded3 : ∀ t ∈ U, ∃ D, ∀ᶠ s in 𝓝 t, s ∈ U ∧ ∀ φ, C.isAdmissibleWeight2 δ φ → -D ≤ φ (χ s) := by
    intro t ht
    obtain ⟨D, hD⟩ := (hw t ht).2.2.2.2.2
    exact ⟨D, (show ∀ᶠ s in 𝓝 t, s ∈ U from hU.mem_nhds ht).and hD⟩
  refine ⟨⟨?_, ?_⟩, ?_⟩
  · intro t ht a ha
    obtain ⟨D, hD⟩ := hBounded3 t ht
    obtain ⟨φ, hφ, hApprox59⟩ := exists_admissible_near_envelope hS hn (χ t) (sub_pos.2 ha)
    have hCharpolyRoot : χ t ≠ 0 := (hfr t ht).1.1.1
    have hφc : ContinuousAt (fun s => φ (χ s)) t :=
      (hφ.1.1.continuousOn.continuousAt (isOpen_compl_singleton.mem_nhds hCharpolyRoot)).comp (hχ t ht).continuousAt
    have hk : chartLogCorrection C.toPair δ χ c g t + φ (χ t) < a := by rw [hw' t ht] at hApprox59; linarith
    have hEvApprox := ((hcont t ht).add hφc).eventually (eventually_lt_nhds hk)
    refine Filter.Eventually.filter_mono nhdsWithin_le_nhds ?_
    filter_upwards [hEvApprox, hD] with s hs hSMem9
    simp only [Pi.add_apply] at hs
    rw [hw' s hSMem9.1]
    linarith [envelope_le_admissible hSMem9.2 hφ]
  · intro t ht
    obtain ⟨D, hD⟩ := hBounded3 t ht
    refine ⟨chartLogCorrection C.toPair δ χ c g t - 1 - D, ?_⟩
    filter_upwards [hD, (hcont t ht).eventually (eventually_gt_nhds (sub_one_lt (chartLogCorrection C.toPair δ χ c g t)))]
      with s hSMem9 hs
    rw [hw' s hSMem9.1]
    linarith [lower_bound_le_envelope hS hn hSMem9.2]
  · intro t ht
    obtain ⟨D, hD⟩ := hBounded3 t ht
    have hG₀ : 0 < blockMinGram (C.valueFrame (χ t) (c t)) := ((hG C.P (n + 1)).1 _).2.1.2 (hfr t ht).2.1.2
    have hSmooth25 : 0 < normSq2 (χ t) := sq_norm_pos_of_ne_zero (hfr t ht).1.1.1
    set κ := blockMinGram (C.valueFrame (χ t) (c t)) / (2 * (Real.exp D * normSq2 (χ t) ^ ((n + 1) * (C.k + 1)))) with hKappa4
    have hκ : 0 < κ := by positivity
    have hqt : 0 < blockMinGram (C.valueFrame (χ t) (c t)) - κ * (Real.exp D * normSq2 (χ t) ^ ((n + 1) * (C.k + 1))) := by
      have hKappaBound6 : κ * (Real.exp D * normSq2 (χ t) ^ ((n + 1) * (C.k + 1))) = blockMinGram (C.valueFrame (χ t) (c t)) / 2 := by
        rw [hKappa4]; field_simp
      linarith
    have hqc : ContinuousAt (fun s => blockMinGram (C.valueFrame (χ s) (c s)) -
        κ * (Real.exp D * normSq2 (χ s) ^ ((n + 1) * (C.k + 1)))) t :=
      (contDiff_gram_det.continuous.continuousAt.comp (analytic_at_value_frame C.toPair (hχ t ht) (hc t ht)).continuousAt).sub
        (continuousAt_const.mul (continuousAt_const.mul
          ((cont_diff_sq_norm3.continuous.continuousAt.comp (hχ t ht).continuousAt).pow _)))
    obtain ⟨r, hr, hball⟩ := Metric.mem_nhds_iff.1 (hD.and (hqc.eventually (eventually_gt_nhds hqt)))
    refine ⟨r, hr, κ, hκ, ?_⟩
    intro s hs ψ hψ hmax
    obtain ⟨⟨hsU, hSMem9⟩, hsq⟩ := hball hs
    exact comparison_at_local_max hL hG hC hE hF hS hApproxExists2 hn hU hχ hc hg hfr hw' hsU hSMem9 hκ
      (by simp at hsq; linarith) hψ hmax

end ArithmeticCore.Hyperbolic2.Log2
