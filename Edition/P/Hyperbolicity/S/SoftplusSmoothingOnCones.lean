/- Reading edition
Derives derivative and error bounds for scaled softplus, then combines differential
identities and compactness estimates to establish a smoothing step on cones.
-/

import P.Hyperbolicity.P.ProofStepInterfaceProps

noncomputable section

open MeasureTheory Metric Set Filter Topology Complex
open scoped ContDiff ComplexOrder

namespace ArithmeticCore.Hyperbolic2.Log2

private def softplus (w s : ℝ) : ℝ := w * Real.log (1 + Real.exp (s / w))

private def logistic (w s : ℝ) : ℝ := Real.exp (s / w) / (1 + Real.exp (s / w))

private lemma contDiff_softplus (w : ℝ) : ContDiff ℝ ∞ (softplus w) :=
  contDiff_const.mul ((contDiff_const.add (contDiff_id.div_const w).exp).log fun s => by positivity)

private lemma hasDerivAt_exp_div (w s : ℝ) :
    HasDerivAt (fun s => Real.exp (s / w)) (Real.exp (s / w) * (1 / w)) s :=
  ((hasDerivAt_id s).div_const w).exp

private lemma deriv_softplus {w : ℝ} (hw : w ≠ 0) : deriv (softplus w) = logistic w := by
  funext s
  have h := (((hasDerivAt_exp_div w s).const_add 1).log (by positivity)).const_mul w
  rw [show softplus w = fun s => w * Real.log (1 + Real.exp (s / w)) from rfl, h.deriv, logistic]
  field_simp

private lemma deriv_logistic {w : ℝ} (hw : w ≠ 0) (s : ℝ) :
    deriv (logistic w) s = logistic w s * (1 - logistic w s) / w := by
  have h := (hasDerivAt_exp_div w s).div ((hasDerivAt_exp_div w s).const_add 1) (by positivity)
  have h' : HasDerivAt (fun s => Real.exp (s / w) / (1 + Real.exp (s / w)))
      ((Real.exp (s / w) * (1 / w) * (1 + Real.exp (s / w)) - Real.exp (s / w) * (Real.exp (s / w) * (1 / w))) /
        (1 + Real.exp (s / w)) ^ 2) s := h
  rw [show logistic w = fun s => Real.exp (s / w) / (1 + Real.exp (s / w)) from rfl,
    h'.deriv]
  have : (0 : ℝ) < 1 + Real.exp (s / w) := by positivity
  field_simp

private lemma logistic_pos (w s : ℝ) : 0 < logistic w s := by
  unfold logistic; positivity

private lemma logistic_lt_one (w s : ℝ) : logistic w s < 1 := by
  unfold logistic
  rw [div_lt_one (by positivity)]
  linarith

private lemma softplus_nonneg {w : ℝ} (hw : 0 ≤ w) (s : ℝ) : 0 ≤ softplus w s :=
  mul_nonneg hw (Real.log_nonneg (by linarith [Real.exp_pos (s / w)]))

private lemma sub_softplus_nonpos {w : ℝ} (hw : 0 < w) (s : ℝ) : s - softplus w s ≤ 0 := by
  unfold softplus
  have h : s / w ≤ Real.log (1 + Real.exp (s / w)) := by
    have := Real.log_le_log (Real.exp_pos (s / w)) (by linarith : Real.exp (s / w) ≤ 1 + Real.exp (s / w))
    rwa [Real.log_exp] at this
  have := mul_le_mul_of_nonneg_left h hw.le
  rw [mul_div_cancel₀ s hw.ne'] at this
  linarith

private lemma softplus_le_of_logistic_le_half {w s : ℝ} (hw : 0 < w) (h : logistic w s ≤ 1 / 2) :
    softplus w s ≤ w * Real.log 2 := by
  unfold logistic at h
  unfold softplus
  have hp : (0 : ℝ) < 1 + Real.exp (s / w) := by positivity
  rw [div_le_iff₀ hp] at h
  exact mul_le_mul_of_nonneg_left (Real.log_le_log hp (by linarith)) hw.le

private lemma one_le_exp_of_half_le_logistic {w s : ℝ} (h : 1 / 2 ≤ logistic w s) : 1 ≤ Real.exp (s / w) := by
  unfold logistic at h
  have hp : (0 : ℝ) < 1 + Real.exp (s / w) := by positivity
  rw [le_div_iff₀ hp] at h
  linarith

private lemma nonneg_of_half_le_logistic {w s : ℝ} (hw : 0 < w) (h : 1 / 2 ≤ logistic w s) : 0 ≤ s := by
  have h1 := one_le_exp_of_half_le_logistic h
  have h2 : 0 ≤ s / w := by
    have := Real.log_nonneg h1
    rwa [Real.log_exp] at this
  have := mul_nonneg hw.le h2
  rwa [mul_div_cancel₀ s hw.ne'] at this

private lemma sub_softplus_ge_neg_log_two {w s : ℝ} (hw : 0 < w) (h : 1 / 2 ≤ logistic w s) :
    -(w * Real.log 2) ≤ s - softplus w s := by
  have h1 := one_le_exp_of_half_le_logistic h
  unfold softplus
  have h2 : Real.log (1 + Real.exp (s / w)) ≤ Real.log 2 + s / w := by
    have h3 : Real.log (2 * Real.exp (s / w)) = Real.log 2 + s / w := by
      rw [Real.log_mul (by norm_num) (Real.exp_pos _).ne', Real.log_exp]
    rw [← h3]
    exact Real.log_le_log (by positivity) (by linarith)
  have := mul_le_mul_of_nonneg_left h2 hw.le
  rw [mul_add, mul_div_cancel₀ s hw.ne'] at this
  linarith

private lemma abs_lt_of_logistic_between {w s ε : ℝ} (hw : 0 < w) (hε : 0 < ε) (h₁ : ε < logistic w s)
    (h₂ : logistic w s < 1 - ε) : |s| < w * Real.log (1 / ε) := by
  unfold logistic at h₁ h₂
  set e := Real.exp (s / w) with he
  have he0 : 0 < e := Real.exp_pos _
  have hp : (0 : ℝ) < 1 + e := by positivity
  rw [lt_div_iff₀ hp] at h₁
  rw [div_lt_iff₀ hp] at h₂
  have hLeOne : ε < 1 / 2 := by nlinarith
  have hInd2 : e < 1 / ε := by rw [lt_div_iff₀ hε]; nlinarith
  have hlo : ε < e := by nlinarith
  have hs : s = w * Real.log e := by rw [he, Real.log_exp, mul_div_cancel₀ s hw.ne']
  have hLBound2 : Real.log e < Real.log (1 / ε) := Real.log_lt_log he0 hInd2
  have hL2 : -Real.log (1 / ε) < Real.log e := by
    rw [one_div, Real.log_inv, neg_neg]; exact Real.log_lt_log hε hlo
  rw [hs, abs_lt]
  constructor <;> nlinarith

private lemma second_fderiv_sub {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] {f h : E → ℝ} {y : E}
    (hf : ContDiffAt ℝ 2 f y) (hh : ContDiffAt ℝ 2 h y) :
    fderiv ℝ (fderiv ℝ (f - h)) y = fderiv ℝ (fderiv ℝ f) y - fderiv ℝ (fderiv ℝ h) y := by
  have hFderivEq3 : fderiv ℝ (f - h) =ᶠ[𝓝 y] fderiv ℝ f - fderiv ℝ h := by
    filter_upwards [hf.eventually (by simp), hh.eventually (by simp)] with z hfz hH3
    exact fderiv_sub (hfz.differentiableAt (by norm_num)) (hH3.differentiableAt (by norm_num))
  rw [hFderivEq3.fderiv_eq]
  exact fderiv_sub ((hf.fderiv_right (m := 1) (by norm_num)).differentiableAt one_ne_zero)
    ((hh.fderiv_right (m := 1) (by norm_num)).differentiableAt one_ne_zero)

private lemma second_fderiv_add {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] {f h : E → ℝ} {y : E}
    (hf : ContDiffAt ℝ 2 f y) (hh : ContDiffAt ℝ 2 h y) :
    fderiv ℝ (fderiv ℝ (f + h)) y = fderiv ℝ (fderiv ℝ f) y + fderiv ℝ (fderiv ℝ h) y := by
  have hFderivEq3 : fderiv ℝ (f + h) =ᶠ[𝓝 y] fderiv ℝ f + fderiv ℝ h := by
    filter_upwards [hf.eventually (by simp), hh.eventually (by simp)] with z hfz hH3
    exact fderiv_add (hfz.differentiableAt (by norm_num)) (hH3.differentiableAt (by norm_num))
  rw [hFderivEq3.fderiv_eq]
  exact fderiv_add ((hf.fderiv_right (m := 1) (by norm_num)).differentiableAt one_ne_zero)
    ((hh.fderiv_right (m := 1) (by norm_num)).differentiableAt one_ne_zero)

private lemma levi_form_sub {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] {f h : E → ℝ} {y : E}
    (hf : ContDiffAt ℝ 2 f y) (hh : ContDiffAt ℝ 2 h y) (v : E) :
    leviForm2 (f - h) y v = leviForm2 f y v - leviForm2 h y v := by
  simp only [leviForm2, second_fderiv_sub hf hh]
  simp only [FunLike.coe_sub, Pi.sub_apply]
  ring

private lemma levi_add {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] {f h : E → ℝ} {y : E}
    (hf : ContDiffAt ℝ 2 f y) (hh : ContDiffAt ℝ 2 h y) (v : E) :
    leviForm2 (f + h) y v = leviForm2 f y v + leviForm2 h y v := by
  simp only [leviForm2, second_fderiv_add hf hh]
  simp only [FunLike.coe_add, Pi.add_apply]
  ring

private lemma continuousOn_complex_diff_norm_sq {N : ℕ} {t : ComplexVec N → ℝ} (ht : ContDiffOn ℝ ∞ t {0}ᶜ)
    {v : ComplexVec N → ComplexVec N} (hWitness : Continuous v) :
    ContinuousOn (fun y => ‖exists_conjugating (fun z => (t z : ℂ)) y (v y)‖ ^ 2) {0}ᶜ := by
  have hT : ContDiffOn ℝ ∞ (fun z => (t z : ℂ)) {0}ᶜ := ofRealCLM.contDiff.comp_contDiffOn ht
  have hD := hT.continuousOn_fderiv_of_isOpen isOpen_compl_singleton (by simp)
  have h1 := hD.clm_apply hWitness.continuousOn
  have h2 := hD.clm_apply (hWitness.const_smul I).continuousOn
  simp only [exists_conjugating]
  exact ((h1.sub (continuousOn_const.mul h2)).div_const 2).norm.pow 2

private lemma continuous_sq_norm {N : ℕ} : Continuous (normSq2 : ComplexVec N → ℝ) :=
  continuous_finsetSum _ fun i _ => (continuous_apply i).norm.pow 2

private lemma exists_nonzero_complex_diff_of_span {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] {t : E → ℝ} {y : E}
    (ht : DifferentiableAt ℝ t y) {s : Set E} {V : E} (hV : V ∈ Submodule.span ℂ s)
    (hNonzero : fderiv ℝ t y V ≠ 0) : ∃ v ∈ s, exists_conjugating (fun z => (t z : ℂ)) y v ≠ 0 := by
  set D := fderiv ℝ t y with hD
  have hd : fderiv ℝ (fun z => (t z : ℂ)) y = ofRealCLM.comp D :=
    (ofRealCLM.hasFDerivAt.comp y ht.hasFDerivAt).fderiv
  have hDerivAux4 : ∀ v, exists_conjugating (fun z => (t z : ℂ)) y v = ((D v : ℂ) - I * (D (I • v) : ℂ)) / 2 := by
    intro v; simp only [exists_conjugating, hd, ContinuousLinearMap.comp_apply, ofRealCLM_apply]
  have hSmulCompat : ∀ (c : ℂ) (v : E), c • v = c.re • v + c.im • (I • v) := by
    intro c v
    conv_lhs => rw [← Complex.re_add_im c]
    rw [add_smul, mul_smul, Complex.coe_smul, Complex.coe_smul]
  let W : Submodule ℂ E :=
    { carrier := {v | D v = 0 ∧ D (I • v) = 0}
      add_mem' := fun {a b} ha hb => by
        simp only [mem_ofPred_eq, map_add, smul_add, ha.1, hb.1, ha.2, hb.2, add_zero, and_self]
      zero_mem' := by simp
      smul_mem' := fun c v hWitness => by
        have hConeMeasurable : I • I • v = -v := by rw [smul_smul, I_mul_I, neg_one_smul]
        refine ⟨?_, ?_⟩
        · show D (c • v) = 0
          rw [hSmulCompat, map_add, map_smul D c.re v, map_smul D c.im (I • v), hWitness.1, hWitness.2]; simp
        · show D (I • c • v) = 0
          rw [show I • c • v = c • I • v from smul_comm I c v, hSmulCompat c (I • v), map_add, map_smul D c.re (I • v),
            map_smul D c.im (I • I • v), hConeMeasurable, map_neg, hWitness.1, hWitness.2]; simp }
  by_contra h
  push Not at h
  have hsAux3 : s ⊆ W := fun v hWitness => by
    have h0 := h v hWitness
    rw [hDerivAux4] at h0
    have h1 : (D v : ℂ) - I * (D (I • v) : ℂ) = 0 := by
      rcases div_eq_zero_iff.mp h0 with h | h
      · exact h
      · norm_num at h
    have hTailBound := congrArg Complex.re h1
    have hMapAux4 := congrArg Complex.im h1
    simp at hTailBound hMapAux4
    exact ⟨hTailBound, hMapAux4⟩
  exact hNonzero (Submodule.span_le.mpr hsAux3 hV).1

private lemma uniform_pos_near_zero_set {X : Type} [TopologicalSpace X] {S : Set X} (hS : IsCompact S)
    {t P : X → ℝ} (ht : ContinuousOn t S) (hP : ContinuousOn P S) (hP0 : ∀ y ∈ S, 0 ≤ P y)
    (hpos : ∀ y ∈ S, t y = 0 → 0 < P y) : ∃ τ > 0, ∃ m > 0, ∀ y ∈ S, |t y| < τ → m ≤ P y := by
  rcases S.eq_empty_or_nonempty with rfl | hNonzero
  · exact ⟨1, one_pos, 1, one_pos, fun y hy => absurd hy (notMem_empty y)⟩
  obtain ⟨x, hx, hMin2⟩ := hS.exists_isMinOn hNonzero (ht.abs.add hP)
  have hx0 : 0 < |t x| + P x := by
    rcases eq_or_ne (t x) 0 with h | h
    · rw [h, abs_zero, zero_add]; exact hpos x hx h
    · have := abs_pos.mpr h; linarith [hP0 x hx]
  refine ⟨(|t x| + P x) / 2, by positivity, (|t x| + P x) / 2, by positivity, fun y hy hNormLt9 => ?_⟩
  have := isMinOn_iff.mp hMin2 y hy
  simp only [Pi.add_apply] at this
  linarith [abs_nonneg (t y)]

private lemma exists_unit_cone_representative {N n : ℕ} (C : Cone N n)
    (hC : ∀ y ∈ C.periodPoints2, ∀ c : ℂ, c ≠ 0 → c • y ∈ C.periodPoints2) {y : ComplexVec N} (hy : y ∈ C.periodPoints2) :
    ∃ c : ℂ, c ≠ 0 ∧ ∃ y' ∈ {z ∈ C.periodPoints2 | normSq2 z = 1}, y = c • y' := by
  have hy0 : y ≠ 0 := hy.1
  have hpos : 0 < normSq2 y := by
    obtain ⟨i, hi⟩ := Function.ne_iff.mp hy0
    exact Finset.sum_pos' (fun j _ => by positivity) ⟨i, Finset.mem_univ _, pow_pos (norm_pos_iff.mpr hi) 2⟩
  set r := Real.sqrt (normSq2 y) with hr
  have hr0 : 0 < r := Real.sqrt_pos.mpr hpos
  have hc : (r : ℂ) ≠ 0 := by exact_mod_cast hr0.ne'
  refine ⟨r, hc, (r : ℂ)⁻¹ • y, ⟨hC y hy _ (inv_ne_zero hc), ?_⟩, (smul_inv_smul₀ hc y).symm⟩
  have hn : ∀ i, ‖((r : ℂ)⁻¹ • y) i‖ ^ 2 = r⁻¹ ^ 2 * ‖y i‖ ^ 2 := by
    intro i
    rw [Pi.smul_apply, smul_eq_mul, norm_mul, norm_inv, Complex.norm_of_nonneg hr0.le, mul_pow]
  simp only [normSq2, hn, ← Finset.mul_sum]
  change r⁻¹ ^ 2 * normSq2 y = 1
  rw [inv_pow, hr, Real.sq_sqrt hpos.le, inv_mul_cancel₀ hpos.ne']

private lemma smooth_invariant_add {N : ℕ} {f h : ComplexVec N → ℝ} (hf : isScaleInvariantSmooth f) (hh : isScaleInvariantSmooth h) :
    isScaleInvariantSmooth (f + h) :=
  ⟨hf.1.add hh.1, fun c y hc => by simp only [Pi.add_apply, hf.2 c y hc, hh.2 c y hc]⟩

private lemma smooth_invariant_sub {N : ℕ} {f h : ComplexVec N → ℝ} (hf : isScaleInvariantSmooth f) (hh : isScaleInvariantSmooth h) :
    isScaleInvariantSmooth (f - h) :=
  ⟨hf.1.sub hh.1, fun c y hc => by simp only [Pi.sub_apply, hf.2 c y hc, hh.2 c y hc]⟩

theorem softplus_smoothing_step : ConsequenceOfInitialIdempotenceAndForms := by
  intro hAnalytic13 hInitial4 hIdem3 hAddStep formHeight2 hLocalEstimates N n C δ φ ψ η hn hη hφ hψ hEvalNeZero8
  obtain ⟨hPhiMem3, hPhi4⟩ := hφ
  have hConeData := hIdem3 N n C.toCone
  have hNeZero : ∀ y ∈ C.periodPoints2, y ≠ 0 := fun y hy => hy.1
  have hopen : IsOpen ({0}ᶜ : Set (ComplexVec N)) := isOpen_compl_singleton
  have h2 : (2 : WithTop ℕ∞) ≤ ∞ := WithTop.coe_le_coe.mpr le_top
  have hSmoothOffZero : ∀ {f : ComplexVec N → ℝ}, isScaleInvariantSmooth f → ∀ {y : ComplexVec N}, y ≠ 0 → ContDiffAt ℝ 2 f y :=
    fun hf y hy => (hf.1.contDiffAt (hopen.mem_nhds hy)).of_le h2
  set S : Set (ComplexVec N) := {y ∈ C.periodPoints2 | normSq2 y = 1} with hS4
  have hCompactS : IsCompact S := hConeData.1
  have hSubsetPeriodPoints : S ⊆ C.periodPoints2 := fun y hy => hy.1
  have hS0 : S ⊆ {0}ᶜ := fun y hy => hNeZero y hy.1
  obtain ⟨ε₁, hε₁, hLinearAux⟩ := (hLocalEstimates N n C δ hn).2.2.2 φ hPhiMem3 S hSubsetPeriodPoints hCompactS (fun y hy => hPhi4 y hy.1)
  have hOnS := hLinearAux.self_of_nhdsSet
  have hdc : ContinuousOn (fun y => ψ y - φ y) S :=
    (hψ.1.continuousOn.mono hS0).sub (hPhiMem3.1.continuousOn.mono hS0)
  set K : Set (ComplexVec N) := S ∩ (fun y => ψ y - φ y) ⁻¹' Iic (η / 2) with hKDef
  have hCompactK : IsCompact K :=
    hCompactS.of_isClosed_subset (hdc.preimage_isClosed_of_isClosed hCompactS.isClosed isClosed_Iic) inter_subset_left
  have hKSub2 : K ⊆ C.periodPoints2 := fun y hy => hy.1.1
  obtain ⟨ε₂, hε₂, hSmul6⟩ := (hLocalEstimates N n C δ hn).2.2.2 ψ hψ K hKSub2 hCompactK (fun y hy => hEvalNeZero8 y hy.1.1 (by
    have := hy.2
    simp only [mem_preimage, mem_Iic] at this
    linarith))
  have hOnK := hSmul6.self_of_nhdsSet
  set η₁ := min (ε₂ / 2) (η / 4) with hEtaOneDef
  have hη₁ : 0 < η₁ := lt_min (by positivity) (by positivity)
  have hEtaLeHalf : η₁ ≤ ε₂ / 2 := min_le_left _ _
  have hEtaLeQuarter : η₁ ≤ η / 4 := min_le_right _ _
  obtain ⟨g, hInv2, hApproxOnCone, hApproxBound10⟩ := hAddStep N n C.toCone (ψ - φ) (smooth_invariant_sub hψ hPhiMem3) η₁ hη₁
  set ψ₁ := ψ + g with hPsiOneDef2
  have hPsiOneSmooth : isScaleInvariantSmooth ψ₁ := smooth_invariant_add hψ hInv2
  set t := φ - ψ₁ with htDef2
  have hInvPow2 : isScaleInvariantSmooth t := smooth_invariant_sub hPhiMem3 hPsiOneSmooth
  have htv : ∀ z, t z = φ z - ψ z - g z := fun z => by
    simp only [htDef2, hPsiOneDef2, Pi.sub_apply, Pi.add_apply]; ring
  obtain ⟨b₁, hb₁⟩ := (formHeight2 N n C δ φ hPhiMem3).2.1
  obtain ⟨b₂, hb₂⟩ := (formHeight2 N n C δ ψ₁ hPsiOneSmooth).2.1
  set B := |b₁| + |b₂| with hBDef
  have hB : 0 ≤ B := by positivity
  have hFormNonneg : ∀ y ∈ C.periodPoints2, ∀ V, 0 ≤ projectiveMetricSq y V := fun y hy V => (((hInitial4 N 0).2 y (hNeZero y hy)).2 V).2.1
  have hlt : ∀ y ∈ C.periodPoints2, ∀ V, |leviForm2 φ y V - leviForm2 ψ₁ y V| ≤ B * projectiveMetricSq y V := by
    intro y hy V
    have h1 := (hb₁ y hy).2 V
    have h2 := (hb₂ y hy).2 V
    have hf := hFormNonneg y hy V
    calc |leviForm2 φ y V - leviForm2 ψ₁ y V| ≤ |leviForm2 φ y V| + |leviForm2 ψ₁ y V| := abs_sub _ _
      _ ≤ b₁ * projectiveMetricSq y V + b₂ * projectiveMetricSq y V := add_le_add h1.2.1 h2.2.1
      _ ≤ |b₁| * projectiveMetricSq y V + |b₂| * projectiveMetricSq y V :=
          add_le_add (mul_le_mul_of_nonneg_right (le_abs_self _) hf)
            (mul_le_mul_of_nonneg_right (le_abs_self _) hf)
      _ = B * projectiveMetricSq y V := by rw [hBDef]; ring
  obtain ⟨R, e, σ, -, hσ⟩ := hConeData.2.1
  set extensionCandidates : Fin R → ComplexVec N → ComplexVec N := fun i y l => MvPolynomial.eval y (σ i l) with hcAux3
  have hCandidatesAdmissible : ∀ y ∈ C.periodPoints2, ∀ i, C.IsTangent2 y (extensionCandidates i y) :=
    fun y hy i => (hσ y hy _).2 (Submodule.subset_span ⟨i, rfl⟩)
  have hCandidatesContinuous : ∀ i, Continuous (extensionCandidates i) := fun i => continuous_pi fun l => MvPolynomial.continuous_eval _
  set P : ComplexVec N → ℝ := fun y => ∑ i, ‖exists_conjugating (fun z => (t z : ℂ)) y (extensionCandidates i y)‖ ^ 2 with hPEq
  have hPc : ContinuousOn P S :=
    (continuousOn_finsetSum _ fun i _ => continuousOn_complex_diff_norm_sq hInvPow2.1 (hCandidatesContinuous i)).mono hS0
  have hP0 : ∀ y, 0 ≤ P y := fun y => Finset.sum_nonneg fun i _ => by positivity
  have hProdPos : ∀ y ∈ S, t y = 0 → 0 < P y := by
    intro y hy hNormLt9
    have hy0 := hNeZero y hy.1
    obtain ⟨V, hWeightEq3, hV⟩ := hApproxBound10 y hy.1 (by
      simp only [Pi.sub_apply]
      linarith [htv y])
    have hfg : (ψ - φ) + g = fun z => -t z := by
      funext z; simp only [Pi.add_apply, Pi.sub_apply, htv z]; ring
    rw [hfg, show (fun z => -t z) = -t from rfl, fderiv_neg] at hV
    have hV' : fderiv ℝ t y V ≠ 0 := by
      intro h0; apply hV; simp [h0]
    have hdiff : DifferentiableAt ℝ t y := (hSmoothOffZero hInvPow2 hy0).differentiableAt (by norm_num)
    obtain ⟨v, ⟨i, rfl⟩, hWitness⟩ := exists_nonzero_complex_diff_of_span hdiff ((hσ y hy.1 V).1 hWeightEq3) hV'
    exact Finset.sum_pos' (fun j _ => by positivity) ⟨i, Finset.mem_univ _, pow_pos (norm_pos_iff.mpr hWitness) 2⟩
  obtain ⟨τ₀, hTauHalf, m, hm, hPm⟩ := uniform_pos_near_zero_set hCompactS (hInvPow2.1.continuousOn.mono hS0) hPc
    (fun y _ => hP0 y) hProdPos
  obtain ⟨F, hF⟩ : ∃ F, ∀ y ∈ S, ∑ i, projectiveMetricSq y (extensionCandidates i y) ≤ F := by
    obtain ⟨F, hF⟩ := hCompactS.exists_bound_of_continuousOn (f := fun y => ∑ i, normSq2 (extensionCandidates i y))
      (continuous_finsetSum _ fun i _ => continuous_sq_norm.comp (hCandidatesContinuous i)).continuousOn
    refine ⟨F, fun y hy => ?_⟩
    calc ∑ i, projectiveMetricSq y (extensionCandidates i y) ≤ ∑ i, normSq2 (extensionCandidates i y) := Finset.sum_le_sum fun i _ => by
          have := (((hInitial4 N 0).2 y (hNeZero y hy.1)).2 (extensionCandidates i y)).2.2.1
          rwa [hy.2, div_one] at this
      _ ≤ F := le_trans (le_abs_self _) (by simpa [Real.norm_eq_abs] using hF y hy)
  set ε₃ := min ε₁ ε₂ with hEpsThreeDef
  have hEpsLe : 0 < ε₃ := lt_min hε₁ hε₂
  have hEpsThreeLeOne : ε₃ ≤ ε₁ := min_le_left _ _
  have hEpsThreeLeTwo : ε₃ ≤ ε₂ := min_le_right _ _
  set ε := min (1 / 4) (ε₃ / (2 * (B + 1))) with hEpsDef
  have hε : 0 < ε := lt_min (by norm_num) (by positivity)
  have hEpsLeQuarter : ε ≤ 1 / 4 := min_le_left _ _
  have hEpsBound15 : ε * B ≤ ε₃ / 2 := by
    have h : ε ≤ ε₃ / (2 * (B + 1)) := min_le_right _ _
    have h' : ε₃ / (2 * (B + 1)) * B ≤ ε₃ / 2 := by
      rw [div_mul_eq_mul_div, div_le_div_iff₀ (by positivity) (by norm_num)]
      linarith
    exact le_trans (mul_le_mul_of_nonneg_right h hB) h'
  set L := Real.log (1 / ε) with hLDef
  have hL : 0 ≤ L := Real.log_nonneg (by rw [le_div_iff₀ hε]; linarith)
  set F' := max F 0 with hFPrimeDef
  have hF' : 0 ≤ F' := le_max_right _ _
  set w := min (min (ε₃ / 4) (τ₀ / (2 * (L + 1)))) (ε * m / (4 * (B * F' + 1))) with hwDef
  have hw : 0 < w := lt_min (lt_min (by positivity) (by positivity)) (by positivity)
  have hwSpec2 : w ≤ ε₃ / 4 := le_trans (min_le_left _ _) (min_le_left _ _)
  have hTauEq3 : w * L < τ₀ := by
    have h : w ≤ τ₀ / (2 * (L + 1)) := le_trans (min_le_left _ _) (min_le_right _ _)
    have h' : w * (2 * (L + 1)) ≤ τ₀ := by rwa [le_div_iff₀ (by positivity)] at h
    linarith [mul_nonneg hw.le hL]
  have hw2 : B * F' < ε / (2 * w) * m := by
    have h : w ≤ ε * m / (4 * (B * F' + 1)) := min_le_right _ _
    have h' : w * (4 * (B * F' + 1)) ≤ ε * m := by rwa [le_div_iff₀ (by positivity)] at h
    rw [div_mul_eq_mul_div, lt_div_iff₀ (by positivity)]
    linarith [mul_nonneg (mul_nonneg hB hF') hw.le]
  have hLogTwoLeOne : Real.log 2 ≤ 1 := by have := Real.log_two_lt_d9; linarith
  have hMulLogTwoLe2 : w * Real.log 2 ≤ w := by simpa using mul_le_mul_of_nonneg_left hLogTwoLeOne hw.le
  have hκ : ContDiff ℝ ∞ (softplus w) := contDiff_softplus w
  set χ : ComplexVec N → ℝ := φ - softplus w ∘ t with hChiDef
  have hFormula6 : ∀ z, χ z = φ z - softplus w (t z) := fun z => rfl
  have hChi3 : isScaleInvariantSmooth χ := ⟨hPhiMem3.1.sub (hκ.comp_contDiffOn hInvPow2.1), fun c y hc => by
    rw [hFormula6, hFormula6, hPhiMem3.2 c y hc, hInvPow2.2 c y hc]⟩
  have hLevi : ∀ y, y ≠ 0 → ∀ V, leviForm2 χ y V = leviForm2 φ y V - logistic w (t y) * (leviForm2 φ y V - leviForm2 ψ₁ y V) -
      logistic w (t y) * (1 - logistic w (t y)) / w * ‖exists_conjugating (fun z => (t z : ℂ)) y V‖ ^ 2 := by
    intro y hy V
    have hCeilBound : ContDiffAt ℝ 2 (softplus w) (t y) := hκ.contDiffAt.of_le h2
    have h1 : leviForm2 χ y V = leviForm2 φ y V - leviForm2 (softplus w ∘ t) y V :=
      levi_form_sub (hSmoothOffZero hPhiMem3 hy) (hCeilBound.comp y (hSmoothOffZero hInvPow2 hy)) V
    have h2' := hAnalytic13.2.2.1 (ComplexVec N) (softplus w) t y V (hSmoothOffZero hInvPow2 hy) hCeilBound
    have h3 : leviForm2 t y V = leviForm2 φ y V - leviForm2 ψ₁ y V := levi_form_sub (hSmoothOffZero hPhiMem3 hy) (hSmoothOffZero hPsiOneSmooth hy) V
    rw [deriv_softplus hw.ne', deriv_logistic hw.ne', h3] at h2'
    rw [h1, h2']
    ring
  have hEvalEq6 : ∀ y, y ≠ 0 → ∀ V, C.tripleForm δ χ y V = (1 - logistic w (t y)) * C.tripleForm δ φ y V +
      logistic w (t y) * C.tripleForm δ ψ₁ y V -
      logistic w (t y) * (1 - logistic w (t y)) / w * ‖exists_conjugating (fun z => (t z : ℂ)) y V‖ ^ 2 := by
    intro y hy V
    simp only [MetricCone3.tripleForm]
    rw [hLevi y hy V]
    ring
  have hChiOnS : ∀ y ∈ S, C.IsGoodPoint3 δ χ y := by
    intro y hy
    have hy0 := hNeZero y hy.1
    have hLamNonneg := logistic_pos w (t y)
    have hOneLeLam := logistic_lt_one w (t y)
    set lam := logistic w (t y) with hLamBound
    have hk : 0 ≤ lam * (1 - lam) / w := div_nonneg (mul_nonneg hLamNonneg.le (by linarith)) hw.le
    rcases le_or_gt lam ε with hA | hA
    · refine hOnS y hy hy.1 χ ?_ ?_
      · have := softplus_le_of_logistic_le_half hw (s := t y) (by linarith)
        rw [hFormula6]
        linarith
      · intro V _
        rw [hLevi y hy0 V]
        have hf := hFormNonneg y hy.1 V
        have hd := (abs_le.mp (hlt y hy.1 V)).1
        have hq : 0 ≤ lam * (1 - lam) / w * ‖exists_conjugating (fun z => (t z : ℂ)) y V‖ ^ 2 := by positivity
        have h1 : lam * (B * projectiveMetricSq y V) ≤ ε₁ * projectiveMetricSq y V := by
          calc lam * (B * projectiveMetricSq y V) ≤ ε * (B * projectiveMetricSq y V) := mul_le_mul_of_nonneg_right hA (by positivity)
            _ = (ε * B) * projectiveMetricSq y V := by ring
            _ ≤ (ε₃ / 2) * projectiveMetricSq y V := mul_le_mul_of_nonneg_right hEpsBound15 hf
            _ ≤ ε₁ * projectiveMetricSq y V := mul_le_mul_of_nonneg_right (by linarith) hf
        linarith [mul_le_mul_of_nonneg_left hd hLamNonneg.le]
    rcases le_or_gt (1 - ε) lam with hB' | hB'
    · have hPos12 : 0 ≤ t y := nonneg_of_half_le_logistic hw (by linarith)
      have hg := abs_le.mp (hApproxOnCone y hy0).1
      have hyAux : y ∈ K := ⟨hy, by
        simp only [mem_preimage, mem_Iic]
        linarith [htv y]⟩
      refine hOnK y hyAux hy.1 χ ?_ ?_
      · have := sub_softplus_ge_neg_log_two hw (s := t y) (by linarith)
        rw [hFormula6]
        linarith [htv y]
      · intro V _
        rw [hLevi y hy0 V]
        have hf := hFormNonneg y hy.1 V
        have hd := (abs_le.mp (hlt y hy.1 V)).2
        have hq : 0 ≤ lam * (1 - lam) / w * ‖exists_conjugating (fun z => (t z : ℂ)) y V‖ ^ 2 := by positivity
        have hFormAdd : leviForm2 ψ₁ y V = leviForm2 ψ y V + leviForm2 g y V := levi_add (hSmoothOffZero hψ hy0) (hSmoothOffZero hInv2 hy0) V
        have hgl := (abs_le.mp ((hApproxOnCone y hy0).2 V)).2
        have h1 : (1 - lam) * (B * projectiveMetricSq y V) ≤ (ε₂ / 2) * projectiveMetricSq y V := by
          calc (1 - lam) * (B * projectiveMetricSq y V) ≤ ε * (B * projectiveMetricSq y V) :=
                mul_le_mul_of_nonneg_right (by linarith) (by positivity)
            _ = (ε * B) * projectiveMetricSq y V := by ring
            _ ≤ (ε₃ / 2) * projectiveMetricSq y V := mul_le_mul_of_nonneg_right hEpsBound15 hf
            _ ≤ (ε₂ / 2) * projectiveMetricSq y V := mul_le_mul_of_nonneg_right (by linarith) hf
        have h3 : η₁ * projectiveMetricSq y V ≤ (ε₂ / 2) * projectiveMetricSq y V := mul_le_mul_of_nonneg_right hEtaLeHalf hf
        linarith [mul_le_mul_of_nonneg_left hd (by linarith : (0 : ℝ) ≤ 1 - lam)]
    have habs : |t y| < w * L := abs_lt_of_logistic_between hw hε hA hB'
    have hPy : m ≤ P y := hPm y hy (by linarith)
    have hScale21 : ε / (2 * w) ≤ lam * (1 - lam) / w := by
      rw [div_le_div_iff₀ (by positivity) hw]
      have : ε / 2 ≤ lam * (1 - lam) := by nlinarith
      linarith [mul_le_mul_of_nonneg_right this hw.le]
    have hSumEstimate4 : ∀ i, C.tripleForm δ χ y (extensionCandidates i y) ≤
        B * projectiveMetricSq y (extensionCandidates i y) - lam * (1 - lam) / w * ‖exists_conjugating (fun z => (t z : ℂ)) y (extensionCandidates i y)‖ ^ 2 := by
      intro i
      rw [hEvalEq6 y hy0]
      have hf := hFormNonneg y hy.1 (extensionCandidates i y)
      have h1 := (abs_le.mp ((hb₁ y hy.1).2 (extensionCandidates i y)).1).2
      have h2 := (abs_le.mp ((hb₂ y hy.1).2 (extensionCandidates i y)).1).2
      have hFirst : b₁ * projectiveMetricSq y (extensionCandidates i y) ≤ |b₁| * projectiveMetricSq y (extensionCandidates i y) :=
        mul_le_mul_of_nonneg_right (le_abs_self _) hf
      have h2' : b₂ * projectiveMetricSq y (extensionCandidates i y) ≤ |b₂| * projectiveMetricSq y (extensionCandidates i y) :=
        mul_le_mul_of_nonneg_right (le_abs_self _) hf
      have hb1 : 0 ≤ |b₁| * projectiveMetricSq y (extensionCandidates i y) := by positivity
      have hb2 : 0 ≤ |b₂| * projectiveMetricSq y (extensionCandidates i y) := by positivity
      linarith [mul_le_mul_of_nonneg_left (h1.trans hFirst) (by linarith : (0 : ℝ) ≤ 1 - lam),
        mul_le_mul_of_nonneg_left (h2.trans h2') hLamNonneg.le, mul_nonneg hLamNonneg.le hb1,
        mul_le_mul_of_nonneg_right hOneLeLam.le hb2]
    have hsum : ∑ i, C.tripleForm δ χ y (extensionCandidates i y) < ∑ _i : Fin R, (0 : ℝ) := by
      rw [Finset.sum_const_zero]
      calc ∑ i, C.tripleForm δ χ y (extensionCandidates i y)
          ≤ ∑ i, (B * projectiveMetricSq y (extensionCandidates i y) -
              lam * (1 - lam) / w * ‖exists_conjugating (fun z => (t z : ℂ)) y (extensionCandidates i y)‖ ^ 2) :=
            Finset.sum_le_sum fun i _ => hSumEstimate4 i
        _ = B * ∑ i, projectiveMetricSq y (extensionCandidates i y) - lam * (1 - lam) / w * P y := by
            rw [Finset.sum_sub_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
        _ ≤ B * F' - ε / (2 * w) * m := by
            have hOneLeF : ∑ i, projectiveMetricSq y (extensionCandidates i y) ≤ F' := (hF y hy).trans (le_max_left _ _)
            have := mul_le_mul hScale21 hPy hm.le hk
            linarith [mul_le_mul_of_nonneg_left hOneLeF hB]
        _ < 0 := by linarith
    obtain ⟨i, -, hi⟩ := Finset.exists_lt_of_sum_lt hsum
    exact ((hLocalEstimates N n C δ hn).2.2.1 χ hChi3 y hy.1).2.2 (extensionCandidates i y) (hCandidatesAdmissible y hy.1 i) hi
  have hChiCondition : C.isAdmissibleWeight2 δ χ := by
    refine ⟨hChi3, fun y hy => ?_⟩
    obtain ⟨c, hc, y', hy', rfl⟩ := exists_unit_cone_representative C.toCone (fun z hz c hc => ((hConeData.2.2 z hz).1 c hc).1) hy
    exact ((hLocalEstimates N n C δ hn).2.2.1 χ hChi3 y' hy'.1).1 c hc (hChiOnS y' hy')
  refine ⟨χ, hChiCondition, fun y hy => ⟨?_, ?_⟩⟩
  · rw [hFormula6]
    linarith [softplus_nonneg hw.le (t y)]
  · rw [hFormula6]
    have h1 := sub_softplus_nonpos hw (t y)
    have hg := abs_le.mp (hApproxOnCone y (hNeZero y hy)).1
    linarith [htv y]

end ArithmeticCore.Hyperbolic2.Log2
