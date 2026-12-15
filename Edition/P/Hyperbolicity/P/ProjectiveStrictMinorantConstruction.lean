/- Reading edition
Combines projective distance estimates and approximate finite minima of admissible weights
to construct a strict minorant from local approximation hypotheses.
-/

import P.Hyperbolicity.A.AnalyticImplicationsForPeriodWeights

noncomputable section

open MeasureTheory Metric Set Filter Topology Complex WithLp
open scoped ContDiff ComplexOrder

namespace ArithmeticCore.Hyperbolic2

variable {N n : ℕ}

private lemma levi_form_congr_of_eventually_eq3 {f g : ComplexVec N → ℝ} {y : ComplexVec N} (h : f =ᶠ[𝓝 y] g) (v : ComplexVec N) :
    leviForm2 f y v = leviForm2 g y v := by
  have h' : fderiv ℝ f =ᶠ[𝓝 y] fderiv ℝ g := h.eventuallyEq_nhds.mono fun z hz => hz.fderiv_eq
  simp only [leviForm2, h'.fderiv_eq]

private lemma levi_form_add4 {f g : ComplexVec N → ℝ} {y : ComplexVec N} (hf : ContDiffAt ℝ 2 f y) (hg : ContDiffAt ℝ 2 g y)
    (v : ComplexVec N) : leviForm2 (fun z => f z + g z) y v = leviForm2 f y v + leviForm2 g y v := by
  have hf1 : ∀ᶠ z in 𝓝 y, DifferentiableAt ℝ f z :=
    (hf.eventually (by simp)).mono fun z hz => hz.differentiableAt (by norm_num)
  have hg1 : ∀ᶠ z in 𝓝 y, DifferentiableAt ℝ g z :=
    (hg.eventually (by simp)).mono fun z hz => hz.differentiableAt (by norm_num)
  have h : fderiv ℝ (fun z => f z + g z) =ᶠ[𝓝 y] fun z => fderiv ℝ f z + fderiv ℝ g z :=
    (hf1.and hg1).mono fun z hz => fderiv_add hz.1 hz.2
  have hf2 : DifferentiableAt ℝ (fderiv ℝ f) y :=
    (hf.fderiv_right (m := 1) (by norm_num)).differentiableAt (by norm_num)
  have hg2 : DifferentiableAt ℝ (fderiv ℝ g) y :=
    (hg.fderiv_right (m := 1) (by norm_num)).differentiableAt (by norm_num)
  have e : fderiv ℝ (fun z => fderiv ℝ f z + fderiv ℝ g z) y = fderiv ℝ (fderiv ℝ f) y + fderiv ℝ (fderiv ℝ g) y :=
    (hf2.hasFDerivAt.add hg2.hasFDerivAt).fderiv
  simp only [leviForm2, h.fderiv_eq, e, FunLike.coe_add, Pi.add_apply]
  ring

private lemma levi_form_const_mul3 {f : ComplexVec N → ℝ} {y : ComplexVec N} (hf : ContDiffAt ℝ 2 f y) (a : ℝ) (v : ComplexVec N) :
    leviForm2 (fun z => a * f z) y v = a * leviForm2 f y v := by
  have hf1 : ∀ᶠ z in 𝓝 y, DifferentiableAt ℝ f z :=
    (hf.eventually (by simp)).mono fun z hz => hz.differentiableAt (by norm_num)
  have h : fderiv ℝ (fun z => a * f z) =ᶠ[𝓝 y] fun z => a • fderiv ℝ f z :=
    hf1.mono fun z hz => fderiv_const_mul hz a
  have hf2 : DifferentiableAt ℝ (fderiv ℝ f) y :=
    (hf.fderiv_right (m := 1) (by norm_num)).differentiableAt (by norm_num)
  have e : fderiv ℝ (fun z => a • fderiv ℝ f z) y = a • fderiv ℝ (fderiv ℝ f) y :=
    (hf2.hasFDerivAt.const_smul a).fderiv
  simp only [leviForm2, h.fderiv_eq, e, FunLike.coe_smul, Pi.smul_apply, smul_eq_mul]
  ring

private lemma levi_form_add_const (f : ComplexVec N → ℝ) (y : ComplexVec N) (a : ℝ) (v : ComplexVec N) :
    leviForm2 (fun z => f z + a) y v = leviForm2 f y v := by
  have h : fderiv ℝ (fun z => f z + a) = fderiv ℝ f := funext fun x => fderiv_add_const a
  simp only [leviForm2, h]

private def chordalDistanceSq (y z : ComplexVec N) : ℝ :=
  1 - ‖inner ℂ (toLp 2 y) (toLp 2 z)‖ ^ 2 / (‖toLp 2 z‖ ^ 2 * ‖toLp 2 y‖ ^ 2)

private lemma norm_sq_eq_to_lp_norm_sq (z : ComplexVec N) : normSq2 z = ‖toLp 2 z‖ ^ 2 := by
  simp [normSq2, EuclideanSpace.norm_sq_eq]

private lemma norm_sq_smul3 (c : ℂ) (z : ComplexVec N) : normSq2 (c • z) = ‖c‖ ^ 2 * normSq2 z := by
  simp [normSq2, mul_pow, Finset.mul_sum]

private lemma chordal_distance_sq_smul_right (y z : ComplexVec N) {c : ℂ} (hc : c ≠ 0) : chordalDistanceSq y (c • z) = chordalDistanceSq y z := by
  have hc' : ‖c‖ ^ 2 ≠ 0 := pow_ne_zero 2 (norm_ne_zero_iff.2 hc)
  simp only [chordalDistanceSq, toLp_smul, inner_smul_right, norm_smul, norm_mul, mul_pow, mul_assoc]
  rw [mul_div_mul_left _ _ hc']

private lemma chordal_distance_sq_self {y : ComplexVec N} (hy : y ≠ 0) : chordalDistanceSq y y = 0 := by
  have hY : toLp 2 y ≠ 0 := by simpa using hy
  have h : ‖toLp 2 y‖ ≠ 0 := norm_ne_zero_iff.2 hY
  have hn : ‖inner ℂ (toLp 2 y) (toLp 2 y)‖ = ‖toLp 2 y‖ ^ 2 := by
    rw [inner_self_eq_norm_sq_to_K]; simp
  rw [chordalDistanceSq, hn, show (‖toLp 2 y‖ ^ 2) ^ 2 = ‖toLp 2 y‖ ^ 2 * ‖toLp 2 y‖ ^ 2 by ring,
    div_self (mul_ne_zero (pow_ne_zero 2 h) (pow_ne_zero 2 h)), sub_self]

private lemma chordal_distance_sq_nonneg (y z : ComplexVec N) : 0 ≤ chordalDistanceSq y z := by
  have h := norm_inner_le_norm (𝕜 := ℂ) (toLp 2 y) (toLp 2 z)
  have h2 : ‖inner ℂ (toLp 2 y) (toLp 2 z)‖ ^ 2 ≤ ‖toLp 2 z‖ ^ 2 * ‖toLp 2 y‖ ^ 2 := by
    rw [← mul_pow, mul_comm]; exact pow_le_pow_left₀ (norm_nonneg _) h 2
  rw [chordalDistanceSq, sub_nonneg]
  exact div_le_one_of_le₀ h2 (by positivity)

private lemma cont_diff_on_chordal_distance_sq (y : ComplexVec N) : ContDiffOn ℝ ∞ (chordalDistanceSq y) {0}ᶜ := by
  by_cases hy : y = 0
  · subst hy
    have h0 : chordalDistanceSq (0 : ComplexVec N) = fun _ => 1 := by funext z; simp [chordalDistanceSq]
    rw [h0]
    exact contDiffOn_const
  have hY : ‖toLp 2 y‖ ≠ 0 := norm_ne_zero_iff.2 (by simpa using hy)
  have h1 : ContDiff ℝ ∞ (fun z : ComplexVec N => toLp 2 z) := PiLp.contDiff_toLp
  have h2 : ContDiff ℝ ∞ (fun z : ComplexVec N => inner ℂ (toLp 2 y) (toLp 2 z)) := contDiff_const.inner ℂ h1
  have h3 : ContDiff ℝ ∞ (fun z : ComplexVec N => ‖inner ℂ (toLp 2 y) (toLp 2 z)‖ ^ 2) := (contDiff_norm_sq ℂ).comp h2
  have h4 : ContDiff ℝ ∞ (fun z : ComplexVec N => ‖toLp 2 z‖ ^ 2 * ‖toLp 2 y‖ ^ 2) :=
    ((contDiff_norm_sq ℂ).comp h1).mul contDiff_const
  refine contDiffOn_const.sub (h3.contDiffOn.div h4.contDiffOn fun z hz => ?_)
  have hDataZ : ‖toLp 2 z‖ ≠ 0 := norm_ne_zero_iff.2 (by simpa using hz)
  positivity

private lemma exists_smul_sub_norm_sq_le {y z : ComplexVec N} (hy : y ≠ 0) (hz : chordalDistanceSq y z ≤ 1 / 2) :
    ∃ c : ℂ, c ≠ 0 ∧ ‖c • z - y‖ ^ 2 ≤ 2 * normSq2 y * chordalDistanceSq y z := by
  set Y : EuclideanSpace ℂ (Fin N) := toLp 2 y with hYDef
  set Z : EuclideanSpace ℂ (Fin N) := toLp 2 z with hZDef
  set p := inner ℂ Y Z with hpDef
  have hY : 0 < ‖Y‖ := norm_pos_iff.2 (by simpa [hYDef] using hy)
  have hq : 1 / 2 ≤ ‖p‖ ^ 2 / (‖Z‖ ^ 2 * ‖Y‖ ^ 2) := by
    simp only [chordalDistanceSq] at hz; linarith
  have hDataZ : 0 < ‖Z‖ := by
    rcases (norm_nonneg Z).lt_or_eq with h | h
    · exact h
    · rw [← h] at hq; simp at hq; linarith
  have hP : 0 < ‖p‖ := by
    rcases (norm_nonneg p).lt_or_eq with h | h
    · exact h
    · rw [← h] at hq; simp at hq; linarith
  have hp : p ≠ 0 := norm_pos_iff.1 hP
  set c : ℂ := ((‖Y‖ ^ 2 : ℝ) : ℂ) / p with hCDef14
  have hc : c ≠ 0 := div_ne_zero (by exact_mod_cast (pow_pos hY 2).ne') hp
  refine ⟨c, hc, ?_⟩
  have hsup : ‖c • z - y‖ ≤ ‖c • Z - Y‖ := by
    refine (pi_norm_le_iff_of_nonneg (norm_nonneg _)).2 fun i => ?_
    have := PiLp.norm_apply_le (c • Z - Y) i
    simpa [hYDef, hZDef] using this
  have hNormC : ‖c‖ = ‖Y‖ ^ 2 / ‖p‖ := by
    rw [hCDef14, norm_div, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (pow_pos hY 2)]
  have hinner : RCLike.re (inner ℂ (c • Z) Y) = ‖Y‖ ^ 2 := by
    rw [inner_smul_left, ← inner_conj_symm, ← map_mul, hCDef14, div_mul_cancel₀ _ hp]
    norm_cast
  have hExp : ‖c • Z - Y‖ ^ 2 = ‖Y‖ ^ 2 * ‖Y‖ ^ 2 * ‖Z‖ ^ 2 / ‖p‖ ^ 2 - ‖Y‖ ^ 2 := by
    rw [@norm_sub_sq ℂ, hinner, norm_smul, hNormC]
    field_simp
    ring
  have hSqAux : normSq2 y = ‖Y‖ ^ 2 := norm_sq_eq_to_lp_norm_sq y
  rw [hSqAux]
  set q := ‖p‖ ^ 2 / (‖Z‖ ^ 2 * ‖Y‖ ^ 2) with hqDef2
  have hs : chordalDistanceSq y z = 1 - q := rfl
  have hqLower : q ≤ 1 := by linarith [chordal_distance_sq_nonneg y z]
  have hQPos2 : 0 < q := by linarith
  have hAux : ‖Y‖ ^ 2 * ‖Y‖ ^ 2 * ‖Z‖ ^ 2 / ‖p‖ ^ 2 - ‖Y‖ ^ 2 = ‖Y‖ ^ 2 * (1 - q) / q := by
    rw [hqDef2]
    field_simp
  have hMainBound : ‖Y‖ ^ 2 * (1 - q) / q ≤ 2 * ‖Y‖ ^ 2 * (1 - q) := by
    rw [div_le_iff₀ hQPos2]
    have h1 : 0 ≤ ‖Y‖ ^ 2 * (1 - q) := mul_nonneg (by positivity) (by linarith)
    nlinarith
  calc ‖c • z - y‖ ^ 2 ≤ ‖c • Z - Y‖ ^ 2 := pow_le_pow_left₀ (norm_nonneg _) hsup 2
    _ = _ := hExp
    _ = _ := hAux
    _ ≤ _ := hMainBound
    _ = _ := by rw [hs]

private lemma exists_approximate_finite_minorant (hSup : AdmissibleWeightStability) (hMin : AdmissibleWeightMinorant) (C : MetricCone3 N n) (δ : ℝ) (hn : 0 < n)
    {ι : Type} (s : Finset ι) (φ : ι → ComplexVec N → ℝ) : (∀ i ∈ s, C.isAdmissibleWeight2 δ (φ i)) →
    ∀ η > 0, ∃ χ, C.isAdmissibleWeight2 δ χ ∧ ∀ i ∈ s, ∀ z ∈ C.periodPoints2, χ z ≤ φ i z + η := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    intro _ η _
    obtain ⟨c, hc⟩ := (hSup N n C δ hn).1
    exact ⟨_, hc, by simp⟩
  | insert a s ha ih =>
    intro hφ η hη
    obtain ⟨χ₀, hχ₀, hle⟩ := ih (fun i hi => hφ i (Finset.mem_insert_of_mem hi)) (η / 2) (half_pos hη)
    have ha' := hφ a (Finset.mem_insert_self a s)
    obtain ⟨χ, hχ, hChiSpec11⟩ :=
      hMin N n C δ χ₀ (φ a) (η / 2) hn (half_pos hη) hχ₀ ha'.1 fun z hz _ => ha'.2 z hz
    refine ⟨χ, hχ, fun i hi z hz => ?_⟩
    rcases Finset.mem_insert.1 hi with rfl | hi
    · linarith [(hChiSpec11 z hz).2]
    · linarith [(hChiSpec11 z hz).1, hle i hi z hz]

private lemma norm_sq_pos_of_ne_zero2 {z : ComplexVec N} (hz : z ≠ 0) : 0 < normSq2 z := by
  rw [norm_sq_eq_to_lp_norm_sq]
  have : toLp 2 z ≠ 0 := by simpa using hz
  positivity

theorem left_comparison_condition : StrictLocalMinorantStep := by
  intro _ hInitial4 hIdem3 formHeight2 hSup hMin N n C δ ψ y hn hψ hy hApprox57
  have hyp : y ∈ C.periodPoints2 := by
    obtain ⟨_, hF, -⟩ := hy
    exact hF.1
  have hy0 : y ≠ 0 := hyp.1
  have hScale9 : ∀ z ∈ C.periodPoints2, ∀ c : ℂ, c ≠ 0 → c • z ∈ C.periodPoints2 := fun z hz c hc =>
    (((hIdem3 N n C.toCone).2.2 z hz).1 c hc).1
  have hopen : ∀ z : ComplexVec N, z ≠ 0 → ({0}ᶜ : Set (ComplexVec N)) ∈ 𝓝 z := fun z hz =>
    isOpen_compl_singleton.mem_nhds hz
  obtain ⟨baseMap, hEtaNonneg, hloc⟩ := (hSup N n C δ hn).2.2.2 ψ hψ {y} (Set.singleton_subset_iff.2 hyp)
    isCompact_singleton fun z hz => by rw [Set.mem_singleton_iff.1 hz]; exact hy
  rw [nhdsSet_singleton, Metric.eventually_nhds_iff] at hloc
  obtain ⟨ρ₁, hRho6, hloc⟩ := hloc
  rw [eventually_nhdsWithin_iff, Metric.eventually_nhds_iff] at hApprox57
  obtain ⟨ρ₂, hRhoSecond, hApprox57⟩ := hApprox57
  set ρ := min ρ₁ ρ₂ with hρ
  have hRhoPos2 : 0 < ρ := lt_min hRho6 hRhoSecond
  have hny : 0 < normSq2 y := norm_sq_pos_of_ne_zero2 hy0
  set r₂ := min (1 / 2) (ρ ^ 2 / (4 * normSq2 y)) with hr₂
  have hrTwoPos : 0 < r₂ := lt_min (by norm_num) (by positivity)
  have hrTwoLeHalf : r₂ ≤ 1 / 2 := min_le_left _ _
  set r₁ := r₂ / 2 with hr₁
  have hrOnePos2 : 0 < r₁ := by positivity
  have hApproxDist : ∀ z ∈ C.periodPoints2, chordalDistanceSq y z ≤ r₂ → ∃ c : ℂ, c ≠ 0 ∧ c • z ∈ C.periodPoints2 ∧ dist (c • z) y < ρ := by
    intro z hz hzSpec3
    obtain ⟨c, hc, hle⟩ := exists_smul_sub_norm_sq_le hy0 (hzSpec3.trans hrTwoLeHalf)
    refine ⟨c, hc, hScale9 z hz c hc, ?_⟩
    rw [dist_eq_norm]
    have h1 : 2 * normSq2 y * chordalDistanceSq y z ≤ ρ ^ 2 / 2 := by
      calc 2 * normSq2 y * chordalDistanceSq y z ≤ 2 * normSq2 y * (ρ ^ 2 / (4 * normSq2 y)) := by
            gcongr; exact hzSpec3.trans (min_le_right _ _)
        _ = ρ ^ 2 / 2 := by field_simp; ring
    nlinarith [norm_nonneg (c • z - y)]
  have hDistSqRegular : isScaleInvariantSmooth (chordalDistanceSq y) := ⟨cont_diff_on_chordal_distance_sq y, fun c z hc => chordal_distance_sq_smul_right y z hc⟩
  obtain ⟨exists_model_with_given_periods, hbg⟩ := (formHeight2 N n C δ _ hDistSqRegular).2.1
  set σ := baseMap / (|exists_model_with_given_periods| + 1) with hSigmaDef
  have hσ : 0 < σ := by positivity
  have hSigmaLe5 : σ ≤ baseMap := div_le_self hEtaNonneg.le (by linarith [abs_nonneg exists_model_with_given_periods])
  have hSigmaMulLe : σ * |exists_model_with_given_periods| ≤ baseMap := by
    rw [hSigmaDef, div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
    nlinarith [abs_nonneg exists_model_with_given_periods]
  set ε := σ * r₁ / 8 with hEpsDef
  have hε : 0 < ε := by positivity
  obtain ⟨K, hKDef⟩ : ∃ K : Set (ComplexVec N), K = {z ∈ C.periodPoints2 | normSq2 z = 1} ∩ chordalDistanceSq y ⁻¹' Icc r₁ r₂ :=
    ⟨_, rfl⟩
  have hK : IsCompact K := by
    have hK0 : IsCompact {z ∈ C.periodPoints2 | normSq2 z = 1} := (hIdem3 N n C.toCone).1
    have hsub : {z ∈ C.periodPoints2 | normSq2 z = 1} ⊆ {0}ᶜ := fun z hz => hz.1.1
    have hClosed4 : IsClosed K := hKDef ▸
      ((cont_diff_on_chordal_distance_sq y).continuousOn.mono hsub).preimage_isClosed_of_isClosed hK0.isClosed isClosed_Icc
    exact hK0.of_isClosed_subset hClosed4 (hKDef ▸ inter_subset_left)
  have hcov : ∀ z ∈ K, ∃ φ, C.isAdmissibleWeight2 δ φ ∧ φ z < ψ z + ε := by
    intro z hz
    rw [hKDef] at hz
    obtain ⟨c, hc, hcz, hdist⟩ := hApproxDist z hz.1.1 hz.2.2
    obtain ⟨φ, hφ, hlt⟩ := hApprox57 (hdist.trans_le (min_le_right _ _)) hcz ε hε
    refine ⟨φ, hφ, ?_⟩
    rwa [hφ.1.2 c z hc, hψ.2 c z hc] at hlt
  choose! Φ hΦ hStrictCompare using hcov
  obtain ⟨t, weightedDegreeBudget, hScaledK⟩ := hK.elim_nhds_subcover (fun z => {w | Φ z w < ψ w + ε}) fun z hz => by
    have hZero : z ≠ 0 := by rw [hKDef] at hz; exact hz.1.1.1
    have h1 : ContinuousAt (Φ z) z := (hΦ z hz).1.1.continuousOn.continuousAt (hopen z hZero)
    have h2 : ContinuousAt ψ z := hψ.1.continuousOn.continuousAt (hopen z hZero)
    exact h1.eventually_lt (h2.add continuousAt_const) (hStrictCompare z hz)
  obtain ⟨χ, hχ, hChiSpec11⟩ := exists_approximate_finite_minorant hSup hMin C δ hn t Φ (fun i hi => hΦ i (weightedDegreeBudget i hi)) ε hε
  have hCompareBound : ∀ z ∈ C.periodPoints2, r₁ ≤ chordalDistanceSq y z → chordalDistanceSq y z ≤ r₂ → χ z < ψ z + 2 * ε := by
    intro z hz h1 h2
    have hnNonneg : 0 < normSq2 z := norm_sq_pos_of_ne_zero2 hz.1
    have hs : 0 < Real.sqrt (normSq2 z) := Real.sqrt_pos.2 hnNonneg
    obtain ⟨c, hCDef14⟩ : ∃ c : ℂ, c = (((Real.sqrt (normSq2 z))⁻¹ : ℝ) : ℂ) := ⟨_, rfl⟩
    have hc : c ≠ 0 := by rw [hCDef14]; exact_mod_cast (inv_pos.2 hs).ne'
    have hcz : c • z ∈ K := by
      rw [hKDef]
      refine ⟨⟨hScale9 z hz c hc, ?_⟩, ?_⟩
      · rw [norm_sq_smul3, hCDef14, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (inv_pos.2 hs), inv_pow,
          Real.sq_sqrt hnNonneg.le, inv_mul_cancel₀ hnNonneg.ne']
      · show chordalDistanceSq y (c • z) ∈ Icc r₁ r₂
        rw [chordal_distance_sq_smul_right y z hc]
        exact ⟨h1, h2⟩
    obtain ⟨i, hi, hwi⟩ := mem_iUnion₂.1 (hScaledK hcz)
    have h3 := hChiSpec11 i hi (c • z) (hScale9 z hz c hc)
    have h4 : Φ i (c • z) < ψ (c • z) + ε := hwi
    rw [hχ.1.2 c z hc] at h3
    rw [hψ.2 c z hc] at h4
    linarith
  obtain ⟨hPsiBound2, hLiftComp4⟩ := (formHeight2 N n C δ ψ hψ).2.1
  obtain ⟨heightWitness, hHeightSpec3⟩ := (formHeight2 N n C δ χ hχ.1).2.1
  set M := |hPsiBound2| + |heightWitness| + 4 * ε + ε + 1 with hM
  have hMBound : 0 ≤ M := by positivity
  obtain ⟨rampSum, hRampDef⟩ : ∃ f : ComplexVec N → ℝ, f = fun z => Real.smoothTransition ((chordalDistanceSq y z - r₁) / (r₂ - r₁)) :=
    ⟨_, rfl⟩
  have hRampSmooth : ContDiffOn ℝ ∞ rampSum {0}ᶜ := hRampDef ▸
    Real.smoothTransition.contDiff.comp_contDiffOn (((cont_diff_on_chordal_distance_sq y).sub contDiffOn_const).div_const _)
  have hRampNonneg : ∀ z, 0 ≤ rampSum z := fun z => by rw [hRampDef]; exact Real.smoothTransition.nonneg _
  have hr : 0 < r₂ - r₁ := by rw [hr₁]; linarith
  obtain ⟨ψ', hPsiPrimeDef⟩ : ∃ f : ComplexVec N → ℝ, f = fun z => ψ z + σ * chordalDistanceSq y z + M * rampSum z - 4 * ε := ⟨_, rfl⟩
  have hPsiPrimeRegular : isScaleInvariantSmooth ψ' := by
    refine ⟨hPsiPrimeDef ▸ ((hψ.1.add (contDiffOn_const.mul (cont_diff_on_chordal_distance_sq y))).add
      (contDiffOn_const.mul hRampSmooth)).sub contDiffOn_const, fun c z hc => ?_⟩
    rw [hPsiPrimeDef, hRampDef]
    simp only [hψ.2 c z hc, chordal_distance_sq_smul_right y z hc]
  have hCompare : ∀ z ∈ C.periodPoints2, ψ' z ≤ χ z + ε → C.IsGoodPoint3 δ ψ' z := by
    intro z hz hle
    have hg0 := chordal_distance_sq_nonneg y z
    rcases lt_or_ge (chordalDistanceSq y z) r₁ with h1 | h1
    · obtain ⟨c, hc, hcz, hdist⟩ := hApproxDist z hz (h1.le.trans (by rw [hr₁]; linarith))
      have hw0 : c • z ≠ 0 := hcz.1
      have hMain : chordalDistanceSq y (c • z) < r₁ := by rw [chordal_distance_sq_smul_right y z hc]; exact h1
      have hGramLower2 : ψ (c • z) - baseMap ≤ ψ' (c • z) := by
        rw [hPsiPrimeDef]
        simp only
        have h2 := mul_nonneg hσ.le (chordal_distance_sq_nonneg y (c • z))
        have h3 := mul_nonneg hMBound (hRampNonneg (c • z))
        have h4 : 4 * ε ≤ baseMap := by
          rw [hEpsDef, hr₁]
          nlinarith
        linarith
      have hRealization : ψ' =ᶠ[𝓝 (c • z)] fun u => (ψ u + σ * chordalDistanceSq y u) + -(4 * ε) := by
        have hcont : ContinuousAt (chordalDistanceSq y) (c • z) :=
          (cont_diff_on_chordal_distance_sq y).continuousOn.continuousAt (hopen _ hw0)
        filter_upwards [hcont.eventually_lt continuousAt_const hMain] with u hu
        have h2 : rampSum u = 0 := by
          rw [hRampDef]
          exact Real.smoothTransition.zero_of_nonpos (div_nonpos_of_nonpos_of_nonneg (by linarith) hr.le)
        rw [hPsiPrimeDef]
        simp only [h2]
        ring
      have hPsiContDiff : ContDiffAt ℝ 2 ψ (c • z) := (hψ.1.contDiffAt (hopen _ hw0)).of_le (WithTop.coe_le_coe.2 le_top)
      have hg2 : ContDiffAt ℝ 2 (chordalDistanceSq y) (c • z) :=
        ((cont_diff_on_chordal_distance_sq y).contDiffAt (hopen _ hw0)).of_le (WithTop.coe_le_coe.2 le_top)
      have hLevi : ∀ V, C.IsTangent2 (c • z) V →
          leviForm2 ψ' (c • z) V ≤ leviForm2 ψ (c • z) V + baseMap * projectiveMetricSq (c • z) V := by
        intro V _
        rw [levi_form_congr_of_eventually_eq3 hRealization, levi_form_add_const,
          levi_form_add4 hPsiContDiff (g := fun u => σ * chordalDistanceSq y u) (contDiffAt_const.mul hg2), levi_form_const_mul3 hg2]
        have hF := (((hInitial4 N 0).2 (c • z) hw0).2 V).2.1
        have hb := ((hbg (c • z) hcz).2 V).2.1
        have h5 : leviForm2 (chordalDistanceSq y) (c • z) V ≤ |exists_model_with_given_periods| * projectiveMetricSq (c • z) V :=
          (le_abs_self _).trans (hb.trans (mul_le_mul_of_nonneg_right (le_abs_self exists_model_with_given_periods) hF))
        have hWeightedLe3 : σ * leviForm2 (chordalDistanceSq y) (c • z) V ≤ baseMap * projectiveMetricSq (c • z) V :=
          calc _ ≤ σ * (|exists_model_with_given_periods| * projectiveMetricSq (c • z) V) := mul_le_mul_of_nonneg_left h5 hσ.le
            _ = (σ * |exists_model_with_given_periods|) * projectiveMetricSq (c • z) V := by ring
            _ ≤ baseMap * projectiveMetricSq (c • z) V := mul_le_mul_of_nonneg_right hSigmaMulLe hF
        linarith
      have hw := hloc (hdist.trans_le (min_le_left _ _)) hcz ψ' hGramLower2 hLevi
      have h2 := ((hSup N n C δ hn).2.2.1 ψ' hPsiPrimeRegular (c • z) hcz).1 c⁻¹ (inv_ne_zero hc) hw
      rwa [smul_smul, inv_mul_cancel₀ hc, one_smul] at h2
    · exfalso
      rw [hPsiPrimeDef] at hle
      simp only at hle
      rcases le_or_gt (chordalDistanceSq y z) r₂ with h2 | h2
      · have h3 := hCompareBound z hz h1 h2
        have h4 : σ * r₁ ≤ σ * chordalDistanceSq y z := mul_le_mul_of_nonneg_left h1 hσ.le
        have h5 := mul_nonneg hMBound (hRampNonneg z)
        linarith
      · have h3 : rampSum z = 1 := by
          rw [hRampDef]
          exact Real.smoothTransition.one_of_one_le ((le_div_iff₀ hr).2 (by linarith))
        rw [h3] at hle
        have h4 := (hLiftComp4 z hz).1
        have h5 := (hHeightSpec3 z hz).1
        have hWeightedLe3 := mul_nonneg hσ.le hg0
        have h7 := neg_abs_le (ψ z)
        have hAuxBound := le_abs_self (χ z)
        have hGrowth := le_abs_self hPsiBound2
        have hAux2 := le_abs_self heightWitness
        have hEleven := abs_le.1 h4
        have h12 := abs_le.1 h5
        linarith [hEleven.1, h12.2]
  obtain ⟨χ', hχ', hChiPrimeSpec⟩ := hMin N n C δ χ ψ' ε hn hε hχ hPsiPrimeRegular hCompare
  refine ⟨χ', hχ', ?_⟩
  have h1 := (hChiPrimeSpec y hyp).2
  have hgy : chordalDistanceSq y y = 0 := chordal_distance_sq_self hy0
  have hsy : rampSum y = 0 := by
    rw [hRampDef]
    exact Real.smoothTransition.zero_of_nonpos (div_nonpos_of_nonpos_of_nonneg (by linarith) hr.le)
  rw [hPsiPrimeDef] at h1
  simp only [hgy, hsy] at h1
  linarith

end ArithmeticCore.Hyperbolic2
