/- Reading edition
Proves density of polynomial nonvanishing sets and establishes analyticity of polynomial
evaluations and decay coordinates along analytic graphs.
-/

import P.Hyperbolicity.P.ProofStepInterfaceProps

noncomputable section

open Metric Set Filter Topology

namespace ArithmeticCore.Hyperbolic2.Log2

private lemma dense_polynomial_ne_zero {n : ℕ} {h : MvPolynomial (Fin n) ℂ} (hh : h ≠ 0) :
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

private lemma sq_norm_pos_of_ne_zero3 {k : ℕ} {y : ComplexVec k} (hy : y ≠ 0) : 0 < normSq2 y := by
  obtain ⟨i, hi⟩ := Function.ne_iff.1 hy
  exact Finset.sum_pos' (fun j _ => by positivity)
    ⟨i, Finset.mem_univ _, pow_pos (norm_pos_iff.2 (by simpa using hi)) 2⟩

private lemma analyticOnNhd_eval_graph {n : ℕ} {U : Set (ComplexVec n)} {t : ComplexVec n → ℂ} (ht : AnalyticOnNhd ℂ t U)
    (S : Polynomial (MvPolynomial (Fin n) ℂ)) : AnalyticOnNhd ℂ (fun ξ => evalAt4 S (ξ, t ξ)) U := by
  intro ξ hξ
  simp only [evalAt4, Polynomial.eval₂_eq_sum_range]
  exact Finset.analyticAt_fun_sum _ fun k _ =>
    ((AnalyticOnNhd.eval_mvPolynomial _) ξ (mem_univ ξ)).mul ((ht ξ hξ).pow k)

private lemma analyticOnNhd_decay_graph {n : ℕ} (Z : PeriodRepresentation n) {U : Set (ComplexVec n)} {t : ComplexVec n → ℂ}
    (hDataZ : ∀ ξ ∈ U, (ξ, t ξ) ∈ Z.periodPoints2) (ht : AnalyticOnNhd ℂ t U) {ι : Type}
    (S : ι → Polynomial (MvPolynomial (Fin n) ℂ)) (e : ℕ) (i : ι) :
    AnalyticOnNhd ℂ (fun ξ => Z.ratio_const_of_sq_eq S e (ξ, t ξ) i) U := fun ξ hξ =>
  (analyticOnNhd_eval_graph ht (S i) ξ hξ).div
    (((AnalyticOnNhd.eval_mvPolynomial Z.additional_joint_input_proof) ξ (mem_univ ξ)).pow e) (pow_ne_zero _ (hDataZ ξ hξ).2)

private lemma analytic_at_mv_polynomial_eval5 {m N : ℕ} {x : ComplexVec m} {χ : ComplexVec m → ComplexVec N} (hχ : AnalyticAt ℂ χ x)
    (q : MvPolynomial (Fin N) ℂ) : AnalyticAt ℂ (fun ξ => MvPolynomial.eval (χ ξ) q) x :=
  (AnalyticOnNhd.eval_mvPolynomial q (χ x) (mem_univ _)).comp hχ

private lemma analytic_at_value_frame_apply {N n m : ℕ} (C : Pair N n) {x : ComplexVec m} {χ : ComplexVec m → ComplexVec N}
    {b : ComplexVec m → Fin n → ComplexVec C.R} (hχ : AnalyticAt ℂ χ x) (hb : ∀ j r, AnalyticAt ℂ (fun ξ => b ξ j r) x)
    (a : Fin (n + 1)) (i : Fin C.P) : AnalyticAt ℂ (fun ξ => C.valueFrame (χ ξ) (b ξ) a i) x := by
  cases a using Fin.cases with
  | zero => simpa only [Pair.valueFrame, Fin.cons_zero] using analytic_at_mv_polynomial_eval5 hχ (C.euler i)
  | succ j =>
    simp only [Pair.valueFrame, Fin.cons_succ, evalFieldCombination]
    exact Finset.analyticAt_fun_sum _ fun r _ => (hb j r).mul (analytic_at_mv_polynomial_eval5 hχ _)

private lemma analytic_at_weighted_minor_form2 {n M k P : ℕ} {x : ComplexVec n} (l : Fin M → (Fin k → Fin P) → ℂ)
    {y : ComplexVec n → ComplexVec M} {B : ComplexVec n → Fin k → ComplexVec P} (hy : ∀ i, AnalyticAt ℂ (fun ξ => y ξ i) x)
    (hB : ∀ a i, AnalyticAt ℂ (fun ξ => B ξ a i) x) : AnalyticAt ℂ (fun ξ => partner_orientation_spec l (y ξ) (B ξ)) x := by
  simp only [partner_orientation_spec, columnMinor, Matrix.det_apply', Matrix.of_apply]
  refine Finset.analyticAt_fun_sum _ fun i _ => Finset.analyticAt_fun_sum _ fun α _ =>
    analyticAt_const.mul ((hy i).mul (Finset.analyticAt_fun_sum _ fun σ _ =>
      analyticAt_const.mul (Finset.analyticAt_fun_prod _ fun j _ => hB _ _)))

theorem analytic_graph_evaluation_step : ConclusionOfPointwiseAndPotentialBounds := by
  intro hThetaType hInitial4 _ hPairing2 hValuationLe hLocalEstimates hDiscr3 hDiscrAux M n C Z u δ hn hδ hD hSetAux
  obtain ⟨K, hK⟩ := hValuationLe (M + 1) n C
  let C' : MetricCone3 (M + 1) n := ⟨C, K, hK⟩
  let y : ComplexVec n × ℂ → ComplexVec (M + 1) := Z.ratio_const_of_sq_eq u.num 1
  let c : ComplexVec n × ℂ → Fin n → ComplexVec C.R := fun p j => Z.ratio_const_of_sq_eq (u.lift j) 1 p
  let P : ComplexVec n × ℂ → ℂ := fun p => partner_orientation_spec u.coeff (y p) (C.valueFrame (y p) (c p))
  let w : ComplexVec n × ℂ → ℝ := fun p =>
    C.weightedLogGramPotential δ (C'.infimumEnvelope δ) (y p) (c p) - (1 + δ) * Real.log (‖P p‖ ^ 2)
  obtain ⟨a, ha⟩ := (hLocalEstimates (M + 1) n C' δ hn).1
  obtain ⟨B, hB⟩ := u.compare
  have hScaleBound8 : ∀ x, C'.infimumEnvelope δ x ≤ max a 0 := by
    intro x
    show sInf _ ≤ _
    by_cases hb : BddBelow {a | ∃ ψ, C'.isAdmissibleWeight2 δ ψ ∧ ψ x = a}
    · exact (csInf_le hb ⟨fun _ => a, ha, rfl⟩).trans (le_max_left _ _)
    · rw [Real.sInf_of_not_bddBelow hb]
      exact le_max_right _ _
  have hPAux : ∀ p ∈ Z.periodPoints2, 0 < normSq2 (y p) ∧ 0 < blockMinGram (C.valueFrame (y p) (c p)) ∧ 0 < B ∧ 0 < ‖P p‖ ^ 2 := by
    intro p hp
    have hb := u.basis p hp
    have hY : 0 < normSq2 (y p) := sq_norm_pos_of_ne_zero3 hb.1.1.1
    have hG : 0 < blockMinGram (C.valueFrame (y p) (c p)) := (((hInitial4 C.P (n + 1)).1 _).2.1).2 hb.2.2
    have hX : 0 < 1 + normSq2 p.1 := by
      have : 0 ≤ normSq2 p.1 := Finset.sum_nonneg fun _ _ => by positivity
      linarith
    have hcmp : normSq2 (y p) * blockMinGram (C.valueFrame (y p) (c p)) ≤ B * (‖P p‖ ^ 2 * (1 + normSq2 p.1)) := (hB p hp _ rfl).1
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
  refine ⟨w, (1 + δ) * Real.log B + max a 0, ?_, ?_⟩
  · intro U t hUt
    obtain ⟨hU, htd, htp⟩ := hUt
    have hPowAux4 : AnalyticOnNhd ℂ t U := ((hThetaType n U hU).1 t htd).1
    let χ : ComplexVec n → ComplexVec (M + 1) := fun ξ => y (ξ, t ξ)
    let b : ComplexVec n → Fin n → ComplexVec C.R := fun ξ => c (ξ, t ξ)
    have hχ : AnalyticOnNhd ℂ χ U := AnalyticOnNhd.pi fun i => analyticOnNhd_decay_graph Z htp hPowAux4 u.num 1 i
    have hbj : ∀ j r, AnalyticOnNhd ℂ (fun ξ => b ξ j r) U := fun j r =>
      analyticOnNhd_decay_graph Z htp hPowAux4 (u.lift j) 1 r
    have hb : AnalyticOnNhd ℂ b U := AnalyticOnNhd.pi fun j => AnalyticOnNhd.pi fun r => hbj j r
    have hInitial : ∀ ξ ∈ U, ∀ j, fderiv ℂ χ ξ (restrictToVar j) = evalFieldCombination C.field (χ ξ) (b ξ j) :=
      u.derivRatio2 U t ⟨hU, htd, htp⟩
    have hg : AnalyticOnNhd ℂ (fun ξ => P (ξ, t ξ)) U := fun ξ hξ =>
      analytic_at_weighted_minor_form2 u.coeff (fun i => analyticOnNhd_decay_graph Z htp hPowAux4 u.num 1 i ξ hξ)
        (analytic_at_value_frame_apply C (hχ ξ hξ) fun j r => hbj j r ξ hξ)
    refine hDiscrAux (M + 1) n C' δ U χ b (fun ξ => P (ξ, t ξ)) (fun ξ => w (ξ, t ξ)) hn hU hχ hb hg ?_
    intro s hs
    have hbs := u.basis _ (htp s hs)
    have hframe : chartFrame2 χ s = Fin.cons (χ s) fun j => evalFieldCombination C.field (χ s) (b s j) := by
      simp only [chartFrame2, hInitial s hs]
    refine ⟨?_, hbs.2, fun j => (hInitial s hs j).symm, ?_, rfl, ?_⟩
    · rw [hframe]
      exact ((hPairing2 (M + 1) n C (χ s) hbs.1.1).2.1 (b s) hbs.2).2.1 hbs.1
    · intro h0
      change P (s, t s) = 0 at h0
      have h2 := (hPAux _ (htp s hs)).2.2.2
      rw [h0, norm_zero] at h2
      norm_num at h2
    · obtain ⟨D, hDerivZero5⟩ := hD (s, t s) (htp s hs)
      obtain ⟨v, hWitness⟩ := ((hPairing2 (M + 1) n C (χ s) hbs.1.1).2.2.1 hbs.1).2
      have hUs : U ∈ 𝓝 s := hU.mem_nhds hs
      have hχs : Tendsto χ (𝓝 s) (𝓝[C.periodPoints2] (χ s)) :=
        tendsto_nhdsWithin_iff.2 ⟨(hχ s hs).continuousAt.tendsto,
          Filter.mem_of_superset hUs fun r hr => (u.basis _ (htp r hr)).1.1⟩
      have hRealization : ∀ᶠ r in 𝓝 s, r ∈ U ∧ C.hasTangentGrowthBound (χ r) D ∧ C.SlopeInequality2 (χ r) v :=
        Filter.Eventually.and hUs (((hχ s hs).continuousAt.tendsto.eventually hDerivZero5).and (hχs.eventually hWitness))
      obtain ⟨O, hPRelation, hOo, hsMem⟩ := _root_.eventually_nhds_iff.1 hRealization
      refine ⟨D + v, ?_⟩
      filter_upwards [hOo.mem_nhds hsMem] with r hr φ hφ
      obtain ⟨δ', hDeltaPos5, hDeltaPos⟩ := (((hLocalEstimates (M + 1) n C' δ hn).2.1 φ hφ).filter_mono nhdsWithin_le_nhds |>.and
        (self_mem_nhdsWithin : Ioi δ ∈ 𝓝[>] δ)).exists
      obtain ⟨h, hhNonneg2, hh⟩ := hSetAux δ' hDeltaPos
      have hGrowth9 : ∀ r' ∈ O ∩ {ξ | MvPolynomial.eval ξ h ≠ 0}, -(D + v) ≤ φ (χ r') := by
        rintro r' ⟨hValRLeOne, hNearby⟩
        obtain ⟨hPointData, hDAux5, hvAux2⟩ := hPRelation r' hValRLeOne
        have := hDiscr3 (M + 1) n C' δ' φ (χ r') D v (by linarith) hDeltaPos5
          (u.basis _ (htp r' hPointData)).1 hDAux5 (hh _ (htp r' hPointData) hNearby) hvAux2
        linarith
      have hClosed4 : r ∈ closure (O ∩ {ξ | MvPolynomial.eval ξ h ≠ 0}) :=
        (dense_polynomial_ne_zero hhNonneg2).open_subset_closure_inter hOo hr
      have hcont : ContinuousWithinAt (fun ξ => φ (χ ξ)) O r :=
        (hφ.1.1.continuousOn.comp (hχ.continuousOn.mono fun ξ hξ => (hPRelation ξ hξ).1)
          fun ξ hξ => (u.basis _ (htp ξ (hPRelation ξ hξ).1)).1.1.1) r hr
      have := mem_closure_iff_nhdsWithin_neBot.1 hClosed4
      exact ge_of_tendsto (hcont.tendsto.mono_left (nhdsWithin_mono _ inter_subset_left))
        (eventually_nhdsWithin_of_forall hGrowth9)
  · intro p hp
    obtain ⟨hY, hG, hBPos, hP⟩ := hPAux p hp
    have hX : 0 < 1 + normSq2 p.1 := by
      have : 0 ≤ normSq2 p.1 := Finset.sum_nonneg fun _ _ => by positivity
      linarith
    have hcmp : normSq2 (y p) * blockMinGram (C.valueFrame (y p) (c p)) ≤ B * (‖P p‖ ^ 2 * (1 + normSq2 p.1)) := (hB p hp _ rfl).1
    have hlog := Real.log_le_log (mul_pos hY hG) hcmp
    rw [Real.log_mul hY.ne' hG.ne', Real.log_mul hBPos.ne' (mul_pos hP hX).ne',
      Real.log_mul hP.ne' hX.ne'] at hlog
    have key := mul_le_mul_of_nonneg_left hlog (by linarith : (0 : ℝ) ≤ 1 + δ)
    have he := hScaleBound8 (y p)
    simp only [w, Pair.weightedLogGramPotential]
    push_cast
    linarith

end ArithmeticCore.Hyperbolic2.Log2
