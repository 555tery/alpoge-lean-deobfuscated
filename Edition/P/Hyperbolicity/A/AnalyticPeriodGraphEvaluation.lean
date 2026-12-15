/- Reading edition
Combines density of polynomial nonvanishing with analyticity of polynomial evaluations,
decay functions and minor pairings along local period graphs.
-/

import P.Hyperbolicity.A.AnalyticImplicationsForPeriodWeights

noncomputable section

open Metric Set Filter Topology

namespace ArithmeticCore.Hyperbolic2

private lemma dense_eval_ne_zero_of_ne_zero {n : ℕ} {h : MvPolynomial (Fin n) ℂ} (hh : h ≠ 0) :
    Dense {ξ : ComplexVec n | MvPolynomial.eval ξ h ≠ 0} := by
  rw [dense_iff_inter_open]
  intro O hO ⟨z, hz⟩
  by_contra hempty
  have hZeroTerm : (fun ξ : ComplexVec n => MvPolynomial.eval ξ h) =ᶠ[𝓝 z] 0 := by
    filter_upwards [hO.mem_nhds hz] with ξ hξ
    by_contra hNonzero
    exact hempty ⟨ξ, hξ, hNonzero⟩
  have imported_bound_spec := (AnalyticOnNhd.eval_mvPolynomial h).eqOn_zero_of_preconnected_of_eventuallyEq_zero
    isPreconnected_univ (mem_univ z) hZeroTerm
  exact hh (MvPolynomial.funext fun ξ => by simpa using imported_bound_spec (mem_univ ξ))

private lemma norm_sq_pos_of_ne_zero4 {k : ℕ} {y : ComplexVec k} (hy : y ≠ 0) : 0 < normSq2 y := by
  obtain ⟨i, hi⟩ := Function.ne_iff.1 hy
  exact Finset.sum_pos' (fun j _ => by positivity)
    ⟨i, Finset.mem_univ _, pow_pos (norm_pos_iff.2 (by simpa using hi)) 2⟩

private lemma analytic_on_nhd_eval_params_vars {n : ℕ} {U : Set (ComplexVec n)} {t : ComplexVec n → ℂ} (ht : AnalyticOnNhd ℂ t U)
    (S : Polynomial (MvPolynomial (Fin n) ℂ)) : AnalyticOnNhd ℂ (fun ξ => evalAt4 S (ξ, t ξ)) U := by
  intro ξ hξ
  simp only [evalAt4, Polynomial.eval₂_eq_sum_range]
  exact Finset.analyticAt_fun_sum _ fun k _ =>
    ((AnalyticOnNhd.eval_mvPolynomial _) ξ (mem_univ ξ)).mul ((ht ξ hξ).pow k)

private lemma analytic_on_nhd_normalized_coordinate {n : ℕ} (Z : PeriodRepresentation n) {U : Set (ComplexVec n)} {t : ComplexVec n → ℂ}
    (hDataZ : ∀ ξ ∈ U, (ξ, t ξ) ∈ Z.periodPoints2) (ht : AnalyticOnNhd ℂ t U) {ι : Type}
    (S : ι → Polynomial (MvPolynomial (Fin n) ℂ)) (e : ℕ) (i : ι) :
    AnalyticOnNhd ℂ (fun ξ => Z.ratio_const_of_sq_eq S e (ξ, t ξ) i) U := fun ξ hξ =>
  (analytic_on_nhd_eval_params_vars ht (S i) ξ hξ).div
    (((AnalyticOnNhd.eval_mvPolynomial Z.additional_joint_input_proof) ξ (mem_univ ξ)).pow e) (pow_ne_zero _ (hDataZ ξ hξ).2)

private lemma analytic_at_multilinear_contraction {n M k : ℕ} {x : ComplexVec n} (l : Fin M → (Fin k → Fin M) → ℂ)
    {y : ComplexVec n → ComplexVec M} {B : ComplexVec n → Fin k → ComplexVec M} (hy : ∀ i, AnalyticAt ℂ (fun ξ => y ξ i) x)
    (hB : ∀ a i, AnalyticAt ℂ (fun ξ => B ξ a i) x) : AnalyticAt ℂ (fun ξ => partner_orientation_spec l (y ξ) (B ξ)) x := by
  simp only [partner_orientation_spec, columnMinor, Matrix.det_apply', Matrix.of_apply]
  refine Finset.analyticAt_fun_sum _ fun i _ => Finset.analyticAt_fun_sum _ fun α _ =>
    analyticAt_const.mul ((hy i).mul (Finset.analyticAt_fun_sum _ fun σ _ =>
      analyticAt_const.mul (Finset.analyticAt_fun_prod _ fun j _ => hB _ _)))

theorem analytic_graph_evaluation_step : PeriodWeightExistenceStep := by
  intro hThetaType hInitial4 _ hValuationLe hLocalEstimates hDiscr3 hDiscrAux M n C Z u δ hn hδ hD hSetAux
  obtain ⟨K, hK⟩ := hValuationLe (M + 1) n C
  let C' : MetricCone3 (M + 1) n := ⟨C, K, hK⟩
  let frame : ComplexVec n × ℂ → Fin (n + 1) → ComplexVec (M + 1) := fun p a => Z.ratio_const_of_sq_eq (u.num a) u.e p
  let P : ComplexVec n × ℂ → ℂ := fun p => partner_orientation_spec u.coeff (u.trivialAbelianVariety p) (frame p)
  let w : ComplexVec n × ℂ → ℝ := fun p =>
    weightedLogGramPotential δ (C'.infimumEnvelope δ) (u.trivialAbelianVariety p) (frame p) - (1 + δ) * Real.log (‖P p‖ ^ 2)
  obtain ⟨c, hc⟩ := (hLocalEstimates (M + 1) n C' δ hn).1
  obtain ⟨B, hB⟩ := u.compare
  have hScaleBound8 : ∀ y, C'.infimumEnvelope δ y ≤ max c 0 := by
    intro y
    show sInf _ ≤ _
    by_cases hb : BddBelow {a | ∃ ψ, C'.isAdmissibleWeight2 δ ψ ∧ ψ y = a}
    · exact (csInf_le hb ⟨fun _ => c, hc, rfl⟩).trans (le_max_left _ _)
    · rw [Real.sInf_of_not_bddBelow hb]
      exact le_max_right _ _
  have hPAux : ∀ p ∈ Z.periodPoints2, 0 < normSq2 (u.trivialAbelianVariety p) ∧ 0 < blockMinGram (frame p) ∧ 0 < B ∧ 0 < ‖P p‖ ^ 2 := by
    intro p hp
    have hfr := u.frame p hp
    have hY : 0 < normSq2 (u.trivialAbelianVariety p) := norm_sq_pos_of_ne_zero4 hfr.1.1
    have hG : 0 < blockMinGram (frame p) := (((hInitial4 (M + 1) (n + 1)).1 (frame p)).2.1).2 hfr.2.2
    have hX : 0 < 1 + normSq2 p.1 := by
      have : 0 ≤ normSq2 p.1 := Finset.sum_nonneg fun _ _ => by positivity
      linarith
    have hcmp : normSq2 (u.trivialAbelianVariety p) * blockMinGram (frame p) ≤ B * (‖P p‖ ^ 2 * (1 + normSq2 p.1)) := (hB p hp).1
    have hProdBound := lt_of_lt_of_le (mul_pos hY hG) hcmp
    have hQ : 0 ≤ ‖P p‖ ^ 2 * (1 + normSq2 p.1) := by positivity
    have hBPos : 0 < B := by
      by_contra hB5
      rw [not_lt] at hB5
      nlinarith [mul_le_mul_of_nonneg_right hB5 hQ]
    refine ⟨hY, hG, hBPos, ?_⟩
    by_contra hP
    have h0 : ‖P p‖ ^ 2 = 0 := le_antisymm (not_lt.1 hP) (by positivity)
    rw [h0, zero_mul, mul_zero] at hProdBound
    exact lt_irrefl _ hProdBound
  refine ⟨w, (1 + δ) * Real.log B + max c 0, ?_, ?_⟩
  · intro U t hUt
    obtain ⟨hU, htd, htp⟩ := hUt
    have hPowAux4 : AnalyticOnNhd ℂ t U := ((hThetaType n U hU).1 t htd).1
    have hfi : ∀ a i, AnalyticOnNhd ℂ (fun ξ => Z.ratio_const_of_sq_eq (u.num a) u.e (ξ, t ξ) i) U :=
      fun a i => analytic_on_nhd_normalized_coordinate Z htp hPowAux4 (u.num a) u.e i
    let χ : ComplexVec n → ComplexVec (M + 1) := fun ξ => u.trivialAbelianVariety (ξ, t ξ)
    have hχ : AnalyticOnNhd ℂ χ U := AnalyticOnNhd.pi fun i => hfi 0 i
    have hInitial : ∀ ξ ∈ U, chartFrame2 χ ξ = frame (ξ, t ξ) := u.derivRatio2 U t ⟨hU, htd, htp⟩
    have hg : AnalyticOnNhd ℂ (fun ξ => P (ξ, t ξ)) U := fun ξ hξ =>
      analytic_at_multilinear_contraction u.coeff (fun i => hfi 0 i ξ hξ) (fun a i => hfi a i ξ hξ)
    refine hDiscrAux (M + 1) n C' δ U χ (fun ξ => P (ξ, t ξ)) (fun ξ => w (ξ, t ξ)) hn hU hχ hg ?_
    intro s hs
    refine ⟨by rw [hInitial s hs]; exact u.frame _ (htp s hs), ?_, by simp only [w]; rw [hInitial s hs], ?_⟩
    · intro h0
      have := (hPAux _ (htp s hs)).2.2.2
      simp only [h0, norm_zero] at this
      norm_num at this
    · obtain ⟨D, hDerivZero5⟩ := hD (s, t s) (htp s hs)
      obtain ⟨W, hDomainAux, hOpenW, hsAux3⟩ := _root_.eventually_nhds_iff.1 hDerivZero5
      refine ⟨D, ?_⟩
      have hSo : IsOpen (U ∩ χ ⁻¹' W) := hχ.continuousOn.isOpen_inter_preimage hU hOpenW
      filter_upwards [hSo.mem_nhds ⟨hs, hsAux3⟩] with r hr φ hφ
      obtain ⟨δ', hDeltaPos5, hDeltaPos⟩ := (((hLocalEstimates (M + 1) n C' δ hn).2.1 φ hφ).filter_mono nhdsWithin_le_nhds |>.and
        (self_mem_nhdsWithin : Ioi δ ∈ 𝓝[>] δ)).exists
      obtain ⟨h, hhNonneg2, hh⟩ := hSetAux δ' hDeltaPos
      have hGrowth9 : ∀ r' ∈ (U ∩ χ ⁻¹' W) ∩ {ξ | MvPolynomial.eval ξ h ≠ 0}, -D ≤ φ (χ r') := by
        rintro r' ⟨⟨hPointData, hrBound4⟩, hNearby⟩
        exact hDiscr3 (M + 1) n C' δ' φ (χ r') D (by linarith) hDeltaPos5
          (u.frame _ (htp r' hPointData)).1 (hDomainAux _ hrBound4) (hh _ (htp r' hPointData) hNearby)
      have hClosed4 : r ∈ closure ((U ∩ χ ⁻¹' W) ∩ {ξ | MvPolynomial.eval ξ h ≠ 0}) :=
        (dense_eval_ne_zero_of_ne_zero hhNonneg2).open_subset_closure_inter hSo hr
      have hcont : ContinuousWithinAt (fun ξ => φ (χ ξ)) (U ∩ χ ⁻¹' W) r :=
        (hφ.1.1.continuousOn.comp (hχ.continuousOn.mono inter_subset_left)
          fun ξ hξ => (u.frame _ (htp ξ hξ.1)).1.1) r hr
      have := mem_closure_iff_nhdsWithin_neBot.1 hClosed4
      exact ge_of_tendsto (hcont.tendsto.mono_left (nhdsWithin_mono _ inter_subset_left))
        (eventually_nhdsWithin_of_forall hGrowth9)
  · intro p hp
    obtain ⟨hY, hG, hBPos, hP⟩ := hPAux p hp
    have hX : 0 < 1 + normSq2 p.1 := by
      have : 0 ≤ normSq2 p.1 := Finset.sum_nonneg fun _ _ => by positivity
      linarith
    have hcmp : normSq2 (u.trivialAbelianVariety p) * blockMinGram (frame p) ≤ B * (‖P p‖ ^ 2 * (1 + normSq2 p.1)) := (hB p hp).1
    have hlog := Real.log_le_log (mul_pos hY hG) hcmp
    rw [Real.log_mul hY.ne' hG.ne', Real.log_mul hBPos.ne' (mul_pos hP hX).ne',
      Real.log_mul hP.ne' hX.ne'] at hlog
    have key := mul_le_mul_of_nonneg_left hlog (by linarith : (0 : ℝ) ≤ 1 + δ)
    have he := hScaleBound8 (u.trivialAbelianVariety p)
    simp only [w, weightedLogGramPotential]
    push_cast
    linarith

end ArithmeticCore.Hyperbolic2
