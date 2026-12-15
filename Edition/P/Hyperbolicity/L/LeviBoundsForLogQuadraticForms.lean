/- Reading edition
Uses uniform estimates for inverse quadratic forms on compact sets to bound the Levi form
of logarithmic matrix weights along analytic curves from below.
-/

import P.Hyperbolicity.A.AnalyticImplicationsForPeriodWeights
import P.Hyperbolicity.L.LeviFormSecondOrderCalculus
import P.Hyperbolicity.H.HermitianQuadraticFormIdentities
import P.Hyperbolicity.S.SmoothMatrixCalculusAndPositivity

noncomputable section

open Metric Set Filter Topology Complex Matrix
open scoped ContDiff ComplexOrder

namespace ArithmeticCore.Hyperbolic2

open LeviFormCalculus HermitianQuadraticFormFacts SmoothMatrixCalculusAndPositivity

private theorem abs_real_quadratic_form_le {k : ℕ} (M : Fin k → Fin k → ℂ) (l : ComplexVec k) :
    |realQuadraticForm (Matrix.of M) l| ≤ (k : ℝ) ^ 2 * ‖l‖ ^ 2 * ‖M‖ := by
  unfold realQuadraticForm
  refine (Complex.abs_re_le_norm _).trans ?_
  simp only [dotProduct, mulVec, Matrix.of_apply, Pi.star_apply]
  calc ‖∑ i, star (l i) * ∑ j, M i j * l j‖ ≤ ∑ _i : Fin k, ∑ _j : Fin k, ‖l‖ * (‖M‖ * ‖l‖) := by
        refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ => ?_)
        rw [norm_mul, norm_star, ← Finset.mul_sum]
        gcongr
        · exact norm_le_pi_norm l i
        · refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun j _ => ?_)
          rw [norm_mul]
          gcongr
          · exact (norm_le_pi_norm (M i) j).trans (norm_le_pi_norm M i)
          · exact norm_le_pi_norm l j
    _ = (k : ℝ) ^ 2 * ‖l‖ ^ 2 * ‖M‖ := by simp [Finset.sum_const, Finset.card_univ]; ring

private theorem sup_norm_sq_le_norm_sq4 {k : ℕ} (W : ComplexVec k) : ‖W‖ ^ 2 ≤ normSq2 W := by
  have h0 : 0 ≤ normSq2 W := Finset.sum_nonneg fun i _ => by positivity
  have h : ‖W‖ ≤ Real.sqrt (normSq2 W) := by
    refine (pi_norm_le_iff_of_nonneg (Real.sqrt_nonneg _)).2 fun i => ?_
    refine Real.le_sqrt_of_sq_le ?_
    exact Finset.single_le_sum (f := fun i => ‖W i‖ ^ 2) (fun i _ => by positivity) (Finset.mem_univ i)
  calc ‖W‖ ^ 2 ≤ Real.sqrt (normSq2 W) ^ 2 := by gcongr
    _ = normSq2 W := Real.sq_sqrt h0

private theorem exists_pos_lower_bound_on_compact2 {α : Type*} [TopologicalSpace α] {K : Set α} {f : α → ℝ} (hK : IsCompact K)
    (hf : ContinuousOn f K) (hpos : ∀ x ∈ K, 0 < f x) : ∃ m > 0, ∀ x ∈ K, m ≤ f x := by
  rcases K.eq_empty_or_nonempty with rfl | hNonzero
  · exact ⟨1, one_pos, by simp⟩
  · obtain ⟨x₀, hx₀, hMin2⟩ := hK.exists_isMinOn hNonzero hf
    exact ⟨f x₀, hpos x₀ hx₀, fun x hx => hMin2 hx⟩

private theorem exists_sq_norm_bound_on_compact {N : ℕ} {S : Set (ComplexVec N)} (hS : IsCompact S) :
    ∃ D ≥ 0, ∀ s ∈ S, normSq2 s ≤ D := by
  obtain ⟨C, hC⟩ := hS.exists_bound_of_continuousOn (contDiff_normSq5 (n := 0)).continuous.continuousOn
  exact ⟨max C 0, le_max_right _ _, fun s hs => ((le_abs_self _).trans (hC s hs)).trans (le_max_left _ _)⟩

private theorem star_dot_self_eq_sq_norm {k : ℕ} (x : ComplexVec k) : star x ⬝ᵥ x = (normSq2 x : ℂ) := by
  simp only [dotProduct, Pi.star_apply, Complex.star_def, Complex.conj_mul', normSq2]
  push_cast
  rfl

private theorem analyticAt_star_dot {k : ℕ} (w : ComplexVec k) {f : ℂ → ComplexVec k} {z : ℂ} (hf : AnalyticAt ℂ f z) :
    AnalyticAt ℂ (fun t => star w ⬝ᵥ f t) z := by
  simp only [dotProduct]
  exact Finset.analyticAt_fun_sum _ fun i _ =>
    analyticAt_const.mul (((ContinuousLinearMap.proj i : ComplexVec k →L[ℂ] ℂ).analyticAt _).comp hf)

private theorem has_deriv_at_star_dot_product {k : ℕ} (w : ComplexVec k) {f : ℂ → ComplexVec k} {f' : ComplexVec k} {z : ℂ}
    (hf : HasDerivAt f f' z) : HasDerivAt (fun t => star w ⬝ᵥ f t) (star w ⬝ᵥ f') z := by
  simp only [dotProduct]
  exact HasDerivAt.fun_sum fun i _ => (hasDerivAt_pi.1 hf i).const_mul _

private def quadraticFormEval2 {k : ℕ} (l : ComplexVec k) : (Fin k → Fin k → ℂ) →L[ℝ] ℝ :=
  LinearMap.toContinuousLinearMap
    { toFun := fun M => realQuadraticForm (Matrix.of M) l
      map_add' := fun M M' => by
        simp only [realQuadraticForm]
        rw [show Matrix.of (M + M') = Matrix.of M + Matrix.of M' from rfl, Matrix.add_mulVec, dotProduct_add,
          Complex.add_re]
      map_smul' := fun r M => by
        simp only [realQuadraticForm, RingHom.id_apply]
        rw [show Matrix.of (r • M) = r • Matrix.of M from rfl]
        rw [Matrix.smul_mulVec, dotProduct_smul, Complex.smul_re, smul_eq_mul] }

private theorem quadratic_form_eval_apply {k : ℕ} (l : ComplexVec k) (M : Fin k → Fin k → ℂ) :
    quadraticFormEval2 l M = realQuadraticForm (Matrix.of M) l := rfl

private theorem norm_quadratic_form_eval_le {k : ℕ} (l : ComplexVec k) :
    ‖quadraticFormEval2 l‖ ≤ (k : ℝ) ^ 2 * ‖l‖ ^ 2 :=
  ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun M => by
    rw [Real.norm_eq_abs, quadratic_form_eval_apply]; exact abs_real_quadratic_form_le M l

private theorem log_inverse_form_levi_upper_bound (hL : leviFormCalculus) {N R : ℕ} {c : ComplexVec N → Fin R → Fin R → ℂ}
    {S : Set (ComplexVec N)} (hc : ContDiffOn ℝ ∞ c {0}ᶜ) (hS : IsCompact S) (h0 : (0 : ComplexVec N) ∉ S)
    (hpos : ∀ y ∈ S, (Matrix.of (c y)).PosDef) :
    ∃ M ≥ 0, ∀ s ∈ S, ∀ l : ComplexVec R, l ≠ 0 →
      ContDiffAt ℝ 2 (fun y => Real.log (realQuadraticForm (Matrix.of (c y))⁻¹ l)) s ∧
      ∀ W, leviForm2 (fun y => Real.log (realQuadraticForm (Matrix.of (c y))⁻¹ l)) s W ≤ M * normSq2 W := by
  classical
  let U : Set (ComplexVec N) := {0}ᶜ ∩ (fun y => (Matrix.of (c y)).det) ⁻¹' {0}ᶜ
  have hU : IsOpen U :=
    (contDiffOn_matrix_det hc).continuousOn.isOpen_inter_preimage isOpen_compl_singleton isOpen_compl_singleton
  have hSU : S ⊆ U := fun y hy => ⟨fun h => h0 (h ▸ hy), (hpos y hy).det_pos.ne'⟩
  let baseDim : ComplexVec N → Fin R → Fin R → ℂ := fun y i j => (Matrix.of (c y))⁻¹ i j
  have hD : ContDiffOn ℝ ∞ baseDim U := contDiffOn_matrix_inv (hc.mono fun y hy => hy.1) fun y hy => hy.2
  have hData5 : ∀ y ∈ U, ContDiffAt ℝ ∞ baseDim y := fun y hy => hD.contDiffAt (hU.mem_nhds hy)
  have hBoundD : ContinuousOn (fun y => fderiv ℝ (fderiv ℝ baseDim) y) U :=
    (hD.fderiv_of_isOpen hU (m := 1) (by norm_cast)).continuousOn_fderiv_of_isOpen hU le_rfl
  obtain ⟨B, hB⟩ := hS.exists_bound_of_continuousOn (hBoundD.mono hSU)
  have hcont : ContinuousOn (fun p : ComplexVec N × ComplexVec R => realQuadraticForm (Matrix.of (baseDim p.1)) p.2)
      (S ×ˢ sphere (0 : ComplexVec R) 1) := fun p hp =>
    (contDiffAt_hermForm2 (n := 0) (((hData5 p.1 (hSU hp.1)).of_le (by norm_cast)).comp p
      contDiffAt_fst) contDiffAt_snd).continuousAt.continuousWithinAt
  obtain ⟨m, hm, hMaxBound2⟩ := exists_pos_lower_bound_on_compact2 (hS.prod (isCompact_sphere 0 1)) hcont fun p hp =>
    hermitian_form_pos_of_pos_def (hpos p.1 hp.1).inv (by
      intro h; have := hp.2; rw [mem_sphere_zero_iff_norm, h, norm_zero] at this; exact zero_ne_one this)
  have hLow4 : ∀ s ∈ S, ∀ l : ComplexVec R, l ≠ 0 → m * ‖l‖ ^ 2 ≤ realQuadraticForm (Matrix.of (baseDim s)) l := by
    intro s hs l hl
    have hn : 0 < ‖l‖ := norm_pos_iff.2 hl
    have hu : ((‖l‖⁻¹ : ℝ) : ℂ) • l ∈ sphere (0 : ComplexVec R) 1 := by
      rw [mem_sphere_zero_iff_norm, norm_smul, Complex.norm_real, Real.norm_eq_abs,
        abs_of_pos (inv_pos.2 hn), inv_mul_cancel₀ hn.ne']
    have hl' : l = ((‖l‖ : ℝ) : ℂ) • ((‖l‖⁻¹ : ℝ) : ℂ) • l := by
      rw [smul_smul, ← Complex.ofReal_mul, mul_inv_cancel₀ hn.ne', Complex.ofReal_one, one_smul]
    have := hMaxBound2 (s, _) ⟨hs, hu⟩
    rw [hl', hermitian_form_smul3, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hn, ← hl']
    rw [mul_comm m]
    exact mul_le_mul_of_nonneg_left this (by positivity)
  refine ⟨(R : ℝ) ^ 2 * max B 0 / m, by positivity, fun s hs l hl => ?_⟩
  let p : ComplexVec N → ℝ := fun y => quadraticFormEval2 l (baseDim y)
  have hDs : ContDiffAt ℝ 2 baseDim s := (hData5 s (hSU hs)).of_le (by norm_cast)
  have hp2 : ContDiffAt ℝ 2 p s := (quadraticFormEval2 l).contDiff.contDiffAt.comp s hDs
  have hps : 0 < p s := hermitian_form_pos_of_pos_def (hpos s hs).inv hl
  have hlog : ContDiffAt ℝ 2 Real.log (p s) := Real.contDiffAt_log.2 hps.ne'
  refine ⟨hlog.comp s hp2, fun W => ?_⟩
  have hEvalEq6 := hL.2.2.1 (ComplexVec N) Real.log p s W hp2 hlog
  have h2 : deriv (deriv Real.log) (p s) = -((p s) ^ 2)⁻¹ := by
    rw [Real.deriv_log']; exact deriv_inv
  show leviForm2 (Real.log ∘ p) s W ≤ _
  rw [hEvalEq6, Real.deriv_log, h2]
  have hComp2 : leviForm2 p s W ≤ (R : ℝ) ^ 2 * ‖l‖ ^ 2 * max B 0 * ‖W‖ ^ 2 := by
    refine (le_abs_self _).trans ((abs_levi_comp_clm_le (quadraticFormEval2 l) hDs W).trans ?_)
    gcongr
    · exact norm_quadratic_form_eval_le l
    · exact (hB s hs).trans (le_max_left _ _)
  have hnl : 0 < ‖l‖ := norm_pos_iff.2 hl
  have hLow : m * ‖l‖ ^ 2 ≤ p s := hLow4 s hs l hl
  have hW := sup_norm_sq_le_norm_sq4 W
  have hneg : -((p s) ^ 2)⁻¹ * ‖exists_conjugating (fun z => (p z : ℂ)) s W‖ ^ 2 ≤ 0 := by
    have : 0 ≤ ((p s) ^ 2)⁻¹ * ‖exists_conjugating (fun z => (p z : ℂ)) s W‖ ^ 2 := by positivity
    linarith
  have key : (p s)⁻¹ * leviForm2 p s W ≤ (R : ℝ) ^ 2 * max B 0 / m * ‖W‖ ^ 2 := by
    rw [inv_mul_le_iff₀ hps]
    refine hComp2.trans ?_
    have : (R : ℝ) ^ 2 * ‖l‖ ^ 2 * max B 0 * ‖W‖ ^ 2 = (m * ‖l‖ ^ 2) * ((R : ℝ) ^ 2 * max B 0 / m * ‖W‖ ^ 2) := by
      field_simp
    rw [this]
    gcongr
  have hNonneg53 : 0 ≤ (R : ℝ) ^ 2 * max B 0 / m := by positivity
  nlinarith [mul_le_mul_of_nonneg_left hW hNonneg53]

private theorem log_form_levi_lower_of_hermitian (hL : leviFormCalculus) (hG : GramExistenceAndDeterminantChange) {N R : ℕ}
    {c : ComplexVec N → Fin R → Fin R → ℂ} {S : Set (ComplexVec N)} (hc : ContDiffOn ℝ ∞ c {0}ᶜ)
    (hhom : ∀ (a : ℂ) y, a ≠ 0 → c (a • y) = c y) (hS : IsCompact S) (h0 : (0 : ComplexVec N) ∉ S)
    (hpos : ∀ y ∈ S, (Matrix.of (c y)).PosDef) (hHermitian2 : ∀ y, (Matrix.of (c y)).IsHermitian) :
    ∃ b ≥ 0, ∀ (X : ℂ → ComplexVec N) (η : ℂ → ComplexVec R) (z : ℂ), AnalyticAt ℂ X z → AnalyticAt ℂ η z →
      η z ≠ 0 → (∃ a : ℂ, a • X z ∈ S) →
        -b * projectiveMetricSq (X z) (deriv X z) ≤ leviForm2 (fun t => Real.log (realQuadraticForm (Matrix.of (c (X t))) (η t))) z 1 := by
  classical
  obtain ⟨M, hNonneg53, hM⟩ := log_inverse_form_levi_upper_bound hL hc hS h0 hpos
  obtain ⟨Db, hD0Coeff, hUpperBound2⟩ := exists_sq_norm_bound_on_compact hS
  refine ⟨M * Db, mul_nonneg hNonneg53 hD0Coeff, fun X η z hX hη hEtaNe5 ⟨a, ha⟩ => ?_⟩
  have ha0 : a ≠ 0 := by rintro rfl; exact h0 (by simpa using ha)
  have hx₀ : X z ≠ 0 := by intro h; exact h0 (by simpa [h] using ha)
  have hcs : c (a • X z) = c (X z) := hhom a (X z) ha0
  have hnpos : 0 < normSq2 (X z) := by
    obtain ⟨i, hi⟩ := Function.ne_iff.mp hx₀
    exact Finset.sum_pos' (fun i _ => by positivity) ⟨i, Finset.mem_univ i, pow_pos (norm_pos_iff.2 (by simpa using hi)) 2⟩
  have hnx : (normSq2 (X z) : ℂ) ≠ 0 := by exact_mod_cast hnpos.ne'
  set κ : ℂ := star (X z) ⬝ᵥ deriv X z / (normSq2 (X z) : ℂ) with hκ
  let φ : ℂ → ℂ := fun t => star (X z) ⬝ᵥ X t / (normSq2 (X z) : ℂ)
  have hCompEq10 : φ z = 1 := by simp only [φ, star_dot_self_eq_sq_norm]; exact div_self hnx
  have hφ : AnalyticAt ℂ φ z := (analyticAt_star_dot _ hX).div analyticAt_const hnx
  let Y : ℂ → ComplexVec N := fun t => (a / φ t) • X t
  have hY : AnalyticAt ℂ Y z := (analyticAt_const.div hφ (by rw [hCompEq10]; exact one_ne_zero)).smul hX
  have hNegQuotNe : Y z = a • X z := by simp only [Y, hCompEq10, div_one]
  have hDiff5 : HasDerivAt φ κ z := (has_deriv_at_star_dot_product _ hX.differentiableAt.hasDerivAt).div_const _
  have projHeight_factorial : HasDerivAt (fun t => a / φ t) (-(a * κ)) z := by
    have := (hDiff5.inv (by rw [hCompEq10]; exact one_ne_zero)).const_mul a
    simp only [div_eq_mul_inv]
    convert this using 1
    rw [hCompEq10]; ring
  have hYBound7 : deriv Y z = a • (deriv X z - κ • X z) := by
    refine (projHeight_factorial.smul hX.differentiableAt.hasDerivAt).deriv.trans ?_
    rw [hCompEq10, div_one, smul_sub, smul_smul, neg_smul, sub_eq_add_neg]
  have hNormSqDeriv : normSq2 (deriv Y z) = normSq2 (a • X z) * projectiveMetricSq (X z) (deriv X z) := by
    rw [hYBound7]; exact normSq_smul_projection_eq hx₀ _ a
  set s := a • X z with hs
  set C₀ := Matrix.of (c s) with hC0Eq2
  have hC₀ : C₀.PosDef := hpos s ha
  set ℓ := C₀ *ᵥ η z with hEllDef
  set q₀ := realQuadraticForm C₀ (η z) with hq0Def
  have hq₀ : 0 < q₀ := hermitian_form_pos_of_pos_def hC₀ hEtaNe5
  have hDotEq : star ℓ ⬝ᵥ η z = (q₀ : ℂ) := star_mul_vec_dot_product_eq_hermitian_form hC₀.isHermitian _
  have hℓ : ℓ ≠ 0 := by
    intro h
    have h' := hDotEq
    rw [h, star_zero, zero_dotProduct] at h'
    exact hq₀.ne' (by exact_mod_cast h'.symm)
  have hQuadricEq : realQuadraticForm C₀⁻¹ ℓ = q₀ := quadForm_inv_mulVec_eq hC₀ _
  obtain ⟨hK2, hKUpper⟩ := hM s ha ℓ hℓ
  set K : ComplexVec N → ℝ := fun y => Real.log (realQuadraticForm (Matrix.of (c y))⁻¹ ℓ) with hK
  let L : ℂ → ComplexVec 1 := fun t _ => star ℓ ⬝ᵥ η t
  have hNormSqL : ∀ t, normSq2 (L t) = ‖star ℓ ⬝ᵥ η t‖ ^ 2 := fun t => by simp [normSq2, L]
  have hDotAnalytic : AnalyticAt ℂ (fun t => star ℓ ⬝ᵥ η t) z := analyticAt_star_dot _ hη
  have hLAnalytic : AnalyticAt ℂ L z := analyticAt_pi_iff.2 fun _ => hDotAnalytic
  have hLinearAux2 : L z ≠ 0 := by
    intro h
    have := congrFun h 0
    simp only [L, hDotEq, Pi.zero_apply] at this
    exact hq₀.ne' (by exact_mod_cast this)
  have hNormSqNe : normSq2 (L z) ≠ 0 := by rw [hNormSqL, hDotEq]; exact pow_ne_zero 2 (norm_ne_zero_iff.2 (by exact_mod_cast hq₀.ne'))
  have hX2 : ContDiffAt ℝ 2 X z := hX.contDiffAt.restrict_scalars ℝ
  have hEtaSmall2 : ContDiffAt ℝ 2 η z := hη.contDiffAt.restrict_scalars ℝ
  have hYAux : ContDiffAt ℝ 2 Y z := hY.contDiffAt.restrict_scalars ℝ
  have hL2 : ContDiffAt ℝ 2 L z := hLAnalytic.contDiffAt.restrict_scalars ℝ
  have hConstLe : ContDiffAt ℝ 2 (fun t => c (X t)) z :=
    ((hc.contDiffAt (isOpen_compl_singleton.mem_nhds hx₀)).of_le (by norm_cast)).comp z hX2
  have hTwoLe7 := contDiffAt_hermForm2 hConstLe hEtaSmall2
  have huZ : realQuadraticForm (Matrix.of (c (X z))) (η z) = q₀ := by rw [hq0Def, hC0Eq2, hcs]
  have hu2 : ContDiffAt ℝ 2 (fun t => Real.log (realQuadraticForm (Matrix.of (c (X t))) (η t))) z :=
    (Real.contDiffAt_log.2 (by rw [huZ]; exact hq₀.ne')).comp z hTwoLe7
  have hLogSmooth : ContDiffAt ℝ 2 (fun w : ComplexVec 1 => Real.log (normSq2 w)) (L z) :=
    (Real.contDiffAt_log.2 hNormSqNe).comp _ contDiff_normSq5.contDiffAt
  have hv₁ : ContDiffAt ℝ 2 (fun t => Real.log (normSq2 (L t))) z := hLogSmooth.comp z hL2
  have hKSmooth : ContDiffAt ℝ 2 K (Y z) := by rw [hNegQuotNe]; exact hK2
  have hKY : ContDiffAt ℝ 2 (fun t => K (Y t)) z := hKSmooth.comp z hYAux
  have hLaplacianZero : leviForm2 (fun t => Real.log (normSq2 (L t))) z 1 = 0 := by
    have h := hL.2.1 ℂ (ComplexVec 1) (fun w => Real.log (normSq2 w)) L z 1 hLogSmooth hLAnalytic
    rw [show (fun t => Real.log (normSq2 (L t))) = (fun w : ComplexVec 1 => Real.log (normSq2 w)) ∘ L from rfl, h,
      (((hG 1 0).2 (L z) hLinearAux2).2 _).1, transverseRatio_dim_one_eq_zero]
  have hComposition2 : leviForm2 (fun t => K (Y t)) z 1 = leviForm2 K s (deriv Y z) := by
    have h := hL.2.1 ℂ (ComplexVec N) K Y z 1 hKSmooth hY
    rw [show (fun t => K (Y t)) = K ∘ Y from rfl, h, hNegQuotNe, fderiv_apply_one_eq_deriv]
  have hsub := leviForm_sub hv₁ hKY 1
  beta_reduce at hsub
  have hPs : ∀ᶠ y in 𝓝 s, (Matrix.of (c y)).PosDef :=
    eventually_posDef_of_continuousAt (hc.continuousOn.continuousAt (isOpen_compl_singleton.mem_nhds
      (fun h => h0 (h ▸ ha)))) hHermitian2 hC₀
  have hYProp3 : Tendsto Y (𝓝 z) (𝓝 s) := hNegQuotNe ▸ hY.continuousAt
  have hPhiNe3 : ∀ᶠ t in 𝓝 z, φ t ≠ 0 := hφ.continuousAt.eventually_ne (by rw [hCompEq10]; exact one_ne_zero)
  have hDetNe5 : ∀ᶠ t in 𝓝 z, star ℓ ⬝ᵥ η t ≠ 0 :=
    hDotAnalytic.continuousAt.eventually_ne (by rw [hDotEq]; exact_mod_cast hq₀.ne')
  have hle : ∀ᶠ t in 𝓝 z, Real.log (normSq2 (L t)) - K (Y t) ≤
      Real.log (realQuadraticForm (Matrix.of (c (X t))) (η t)) := by
    filter_upwards [hYProp3.eventually hPs, hPhiNe3, hDetNe5] with t hPosDef8 hφt hdt
    have hct : c (X t) = c (Y t) := (hhom (a / φ t) (X t) (div_ne_zero ha0 hφt)).symm
    have hQuadPos := norm_star_dot_sq_le_form_mul_inv_form hPosDef8 ℓ (η t)
    have hpAux2 : 0 < realQuadraticForm (Matrix.of (c (Y t)))⁻¹ ℓ := hermitian_form_pos_of_pos_def hPosDef8.inv hℓ
    have hn : 0 < ‖star ℓ ⬝ᵥ η t‖ ^ 2 := by have := norm_pos_iff.2 hdt; positivity
    simp only [hK]
    rw [hct, hNormSqL, ← Real.log_div hn.ne' hpAux2.ne']
    exact Real.log_le_log (div_pos hn hpAux2) ((div_le_iff₀ hpAux2).2 hQuadPos)
  have heq : Real.log (normSq2 (L z)) - K (Y z) = Real.log (realQuadraticForm (Matrix.of (c (X z))) (η z)) := by
    simp only [hK]
    rw [hNormSqL, hDotEq, hNegQuotNe, ← hC0Eq2, hQuadricEq, huZ, Complex.norm_real, Real.norm_of_nonneg hq₀.le,
      Real.log_pow]
    push_cast; ring
  have hcmp := levi_le_of_touching_below hu2 (hv₁.sub hKY) hle heq 1
  have hFormNonneg : 0 ≤ projectiveMetricSq (X z) (deriv X z) := (((hG N 0).2 (X z) hx₀).2 _).2.1
  have hD3 : normSq2 s ≤ Db := hUpperBound2 s ha
  have hKW := hKUpper (deriv Y z)
  rw [hsub, hLaplacianZero, hComposition2] at hcmp
  rw [hNormSqDeriv] at hKW
  nlinarith [mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hD3 hNonneg53) hFormNonneg]

theorem log_quadratic_form_levi_lower_bound : LogQuadraticLeviLowerBoundStep := by
  unfold LogQuadraticLeviLowerBoundStep LogHermitianFormLeviLowerBound
  intro hL hG N R c S hc hhom hS h0 hpos
  have hij : ∀ i j, ContDiffOn ℝ ∞ (fun y => c y i j) {0}ᶜ := fun i j =>
    contDiffOn_pi.1 (contDiffOn_pi.1 hc i) j
  obtain ⟨b, hb, hBetaAux⟩ := log_form_levi_lower_of_hermitian (c := fun y i j => (c y i j + star (c y j i)) / 2)
    hL hG (contDiffOn_pi.2 fun i => contDiffOn_pi.2 fun j => ((hij i j).add (Complex.conjCLE.contDiff.comp_contDiffOn (hij j i))).div_const 2)
    (fun a y ha => by simp only [hhom a y ha]) hS h0
    (fun y hy => by
      convert hpos y hy using 2
      ext i j
      have := (hpos y hy).isHermitian.apply i j
      simp only [Matrix.of_apply] at this ⊢
      rw [this]; ring)
    (fun y => Matrix.IsHermitian.ext fun i j => by
      simp only [Matrix.of_apply, star_div₀, star_add, star_star, star_ofNat]; ring)
  refine ⟨b, hb, fun X η z hX hη hEtaNe5 hSContains => ?_⟩
  have hq : ∀ t, realQuadraticForm (Matrix.of fun i j => (c (X t) i j + star (c (X t) j i)) / 2) (η t) =
      realQuadraticForm (Matrix.of (c (X t))) (η t) := fun t => quadForm_hermitianPart_eq _ _
  simpa only [hq] using hBetaAux X η z hX hη hEtaNe5 hSContains

end ArithmeticCore.Hyperbolic2
