/- Reading edition
Establishes boundedness on compact intervals from local bounds and uses circle
integrability to preserve the disk submean condition under addition of a Levi nonnegative
C² function.
-/

import P.Hyperbolicity.A.AnalyticImplicationsForPeriodWeights

noncomputable section

open MeasureTheory Metric Set Filter Topology Complex
open scoped ContDiff

namespace ArithmeticCore.Hyperbolic2.DiskSubmeanAddition

open ArithmeticCore.Hyperbolic2

private lemma second_fderiv_nonneg_of_is_local_min2 {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : E → ℝ} {y : E} (hf : ContDiffAt ℝ 2 f y) (hLocalMin5 : IsLocalMin f y) (u : E) :
    0 ≤ fderiv ℝ (fderiv ℝ f) y u u := by
  by_contra hNegDeriv
  have hneg : fderiv ℝ (fderiv ℝ f) y u u < 0 := lt_of_not_ge hNegDeriv
  set D := fderiv ℝ (fderiv ℝ f) y
  have hγ : Continuous fun t : ℝ => y + t • u := by fun_prop
  have hGamma : (fun t : ℝ => y + t • u) 0 = y := by simp
  have hdiff : DifferentiableAt ℝ (fderiv ℝ f) y :=
    (hf.fderiv_right (m := 1) (by norm_num)).differentiableAt (by norm_num)
  have hg : HasDerivAt (fun t : ℝ => fderiv ℝ f (y + t • u) u) (D u u) 0 := by
    have h1 : HasDerivAt (fun t : ℝ => y + t • u) u 0 := by
      simpa using ((hasDerivAt_id (0 : ℝ)).smul_const u).const_add y
    have h2 : HasFDerivAt (fderiv ℝ f) D ((fun t : ℝ => y + t • u) 0) := by
      rw [hGamma]; exact hdiff.hasFDerivAt
    have h3 := h2.comp_hasDerivAt (0 : ℝ) h1
    have h4 := (ContinuousLinearMap.apply ℝ ℝ u).hasFDerivAt.comp_hasDerivAt (0 : ℝ) h3
    exact h4
  have hg0 : fderiv ℝ f (y + (0 : ℝ) • u) u = 0 := by
    simp [hLocalMin5.fderiv_eq_zero]
  have hFactor := hasDerivAt_iff_tendsto_slope.1 hg
  have hNegDeriv : ∀ᶠ t in 𝓝[>] (0 : ℝ), fderiv ℝ f (y + t • u) u < 0 := by
    have h := (hFactor.mono_left (nhdsWithin_mono _ (fun t (ht : t ∈ Ioi (0 : ℝ)) =>
      (ne_of_gt ht : t ≠ 0)))).eventually (gt_mem_nhds hneg)
    filter_upwards [h, self_mem_nhdsWithin] with t ht htPos
    rw [slope_def_field, hg0, sub_zero, sub_zero] at ht
    exact ((div_neg_iff.1 ht).resolve_left (fun h => absurd h.2 (not_lt.2 (le_of_lt htPos)))).1
  have hEventually53 : ∀ᶠ t in 𝓝 (0 : ℝ), ContDiffAt ℝ 2 f (y + t • u) := by
    have := hγ.tendsto 0
    simp only [zero_smul, add_zero] at this
    exact this.eventually (hf.eventually (by simp))
  have hMinAlong : ∀ᶠ t in 𝓝 (0 : ℝ), f y ≤ f (y + t • u) := by
    have := hγ.tendsto 0
    simp only [zero_smul, add_zero] at this
    exact this.eventually hLocalMin5
  have imported_bound_spec : ∀ᶠ t in 𝓝[>] (0 : ℝ), fderiv ℝ f (y + t • u) u < 0 ∧
      ContDiffAt ℝ 2 f (y + t • u) ∧ f y ≤ f (y + t • u) := by
    filter_upwards [hNegDeriv, nhdsWithin_le_nhds hEventually53, nhdsWithin_le_nhds hMinAlong] with t h1 h2 h3
    exact ⟨h1, h2, h3⟩
  obtain ⟨ε, hε', hScale28⟩ := (mem_nhdsGT_iff_exists_Ioo_subset).1 imported_bound_spec
  have hε : 0 < ε := hε'
  have hφ : ∀ t, ContDiffAt ℝ 2 f (y + t • u) →
      HasDerivAt (fun s : ℝ => f (y + s • u)) (fderiv ℝ f (y + t • u) u) t := by
    intro t ht
    have h1 : HasDerivAt (fun s : ℝ => y + s • u) u t := by
      simpa using ((hasDerivAt_id t).smul_const u).const_add y
    exact (ht.differentiableAt (by norm_num)).hasFDerivAt.comp_hasDerivAt t h1
  set t := ε / 2
  have hPos12 : 0 < t := by positivity
  have htEps : t ∈ Ioo 0 ε := ⟨hPos12, by simp [t]; linarith⟩
  obtain ⟨ξ, hξ, hXiClosure⟩ := exists_hasDerivAt_eq_slope (fun s : ℝ => f (y + s • u))
    (fun s => fderiv ℝ f (y + s • u) u) hPos12
    (by
      intro s hs
      rcases eq_or_lt_of_le hs.1 with h | h
      · subst h
        have : ContDiffAt ℝ 2 f (y + (0 : ℝ) • u) := by simpa using hf
        exact (hφ 0 this).continuousAt.continuousWithinAt
      · exact (hφ s (hScale28 ⟨h, lt_of_le_of_lt hs.2 htEps.2⟩).2.1).continuousAt.continuousWithinAt)
    (fun s hs => hφ s (hScale28 ⟨hs.1, lt_trans hs.2 htEps.2⟩).2.1)
  have hXiAux6 := (hScale28 ⟨hξ.1, lt_trans hξ.2 htEps.2⟩).1
  have hle := (hScale28 htEps).2.2
  rw [hXiClosure] at hXiAux6
  simp only [zero_smul, add_zero, sub_zero] at hXiAux6
  have : f (y + t • u) - f y < 0 := by
    have := (div_neg_iff.1 hXiAux6)
    rcases this with h | h
    · exact absurd h.2 (not_lt.2 hPos12.le)
    · exact h.1
  linarith

private lemma levi_le_of_localMax_sub {n : ℕ} {Q ψ : ComplexVec n → ℝ} {y : ComplexVec n}
    (hQ : ContDiffAt ℝ 2 Q y) (hψ : ContDiff ℝ ∞ ψ) (hmax : IsLocalMax (Q - ψ) y) (v : ComplexVec n) :
    leviForm2 Q y v ≤ leviForm2 ψ y v := by
  have hPsiContDiff : ContDiffAt ℝ 2 ψ y := hψ.contDiffAt.of_le (WithTop.coe_le_coe.2 le_top)
  have hf : ContDiffAt ℝ 2 (ψ - Q) y := hPsiContDiff.sub hQ
  have hLocalMin5 : IsLocalMin (ψ - Q) y := by
    unfold IsLocalMax IsMaxFilter at hmax
    unfold IsLocalMin IsMinFilter
    filter_upwards [hmax] with z hz
    simp only [Pi.sub_apply] at hz ⊢
    linarith
  have hEventually53 : fderiv ℝ (ψ - Q) =ᶠ[𝓝 y] fun z => fderiv ℝ ψ z - fderiv ℝ Q z := by
    filter_upwards [hQ.eventually (by simp)] with z hz
    exact fderiv_sub (hψ.contDiffAt.differentiableAt (by simp)) (hz.differentiableAt (by norm_num))
  have hd : fderiv ℝ (fderiv ℝ (ψ - Q)) y = fderiv ℝ (fderiv ℝ ψ) y - fderiv ℝ (fderiv ℝ Q) y := by
    rw [hEventually53.fderiv_eq]
    exact fderiv_sub ((hPsiContDiff.fderiv_right (m := 1) (by norm_num)).differentiableAt (by norm_num))
      ((hQ.fderiv_right (m := 1) (by norm_num)).differentiableAt (by norm_num))
  have h1 := second_fderiv_nonneg_of_is_local_min2 hf hLocalMin5 v
  have h2 := second_fderiv_nonneg_of_is_local_min2 hf hLocalMin5 (I • v)
  rw [hd] at h1 h2
  simp only [FunLike.coe_sub, Pi.sub_apply] at h1 h2
  unfold leviForm2
  linarith

private lemma plurisubharmonic_of_levi_form_nonneg (hP : viscosityPshEquivalence) {n : ℕ} {Ω : Set (ComplexVec n)} {Q : ComplexVec n → ℝ}
    (hSubset50 : IsOpen Ω) (hQ : ∀ z ∈ Ω, ContDiffAt ℝ 2 Q z ∧ ∀ v, 0 ≤ leviForm2 Q z v) : isPlurisubharmonic Ω Q := by
  have hw : IsExpBounded2 Ω Q := by
    refine ⟨fun z hz => (hQ z hz).1.continuousAt.upperSemicontinuousAt.upperSemicontinuousWithinAt _,
      fun z hz => ⟨Q z - 1, ?_⟩⟩
    exact (hQ z hz).1.continuousAt.eventually (lt_mem_nhds (by linarith : Q z - 1 < Q z)) |>.mono
      fun _ h => h.le
  refine (hP n Ω Q hSubset50 hw).1 ?_
  intro y hy ψ hψ hmax v
  exact le_trans ((hQ y hy).2 v) (levi_le_of_localMax_sub (hQ y hy).1 hψ hmax v)

private lemma bounded_on_Icc_of_locally_bounded2 {F : ℝ → ℝ} (hF : ∀ θ, ∃ B, ∀ᶠ x in 𝓝 θ, |F x| ≤ B) (a b : ℝ) :
    ∃ B, ∀ x ∈ Icc a b, |F x| ≤ B := by
  refine (isCompact_Icc (a := a) (b := b)).induction_on (p := fun t => ∃ B, ∀ x ∈ t, |F x| ≤ B)
    ⟨0, by simp⟩ (fun s t hst ⟨B, hB⟩ => ⟨B, fun x hx => hB x (hst hx)⟩)
    (fun s t ⟨B, hB⟩ ⟨B', hB'⟩ => ⟨max B B', fun x hx => hx.elim (fun h => (hB x h).trans (le_max_left _ _))
      (fun h => (hB' x h).trans (le_max_right _ _))⟩) ?_
  intro x _
  obtain ⟨B, hB⟩ := hF x
  exact ⟨{z | |F z| ≤ B}, mem_nhdsWithin_of_mem_nhds hB, B, fun z hz => hz⟩

private lemma circleIntegrable_of_disk_submean {n : ℕ} {Ω : Set (ComplexVec n)} {W : ComplexVec n → ℝ} (hW : isPlurisubharmonic Ω W)
    {y v : ComplexVec n} (hdisc : ∀ ζ ∈ closedBall (0 : ℂ) 1, y + ζ • v ∈ Ω) :
    CircleIntegrable (fun ζ => W (y + ζ • v)) 0 1 := by
  set γ : ℝ → ComplexVec n := fun θ => y + circleMap 0 1 θ • v
  have hGamma4 : Continuous γ := by
    have := continuous_circleMap (0 : ℂ) 1
    fun_prop
  have hFamily9 : ∀ θ, γ θ ∈ Ω := fun θ => hdisc _ (by simp)
  have hT : ∀ θ, Tendsto γ (𝓝 θ) (𝓝[Ω] (γ θ)) := fun θ =>
    tendsto_nhdsWithin_iff.2 ⟨hGamma4.tendsto θ, Eventually.of_forall hFamily9⟩
  have hUSC : UpperSemicontinuous (W ∘ γ) := fun θ c hc => (hT θ).eventually (hW.1.1 (γ θ) (hFamily9 θ) c hc)
  have hloc : ∀ θ, ∃ B, ∀ᶠ x in 𝓝 θ, |(W ∘ γ) x| ≤ B := by
    intro θ
    obtain ⟨b, hb⟩ := hW.1.2 (γ θ) (hFamily9 θ)
    refine ⟨|b| + |(W ∘ γ) θ| + 1, ?_⟩
    filter_upwards [(hGamma4.tendsto θ).eventually hb, hUSC θ ((W ∘ γ) θ + 1) (by linarith)] with x h1 h2
    simp only [Function.comp_apply] at h1 h2 ⊢
    have := neg_abs_le b
    have := abs_nonneg (W (γ θ))
    have := le_abs_self (W (γ θ))
    have := abs_nonneg b
    rw [abs_le]
    constructor <;> linarith
  obtain ⟨B, hB⟩ := bounded_on_Icc_of_locally_bounded2 hloc 0 (2 * Real.pi)
  unfold CircleIntegrable
  rw [intervalIntegrable_iff]
  refine Measure.integrableOn_of_bounded (M := B)
    (by rw [uIoc_of_le (by positivity)]; exact measure_Ioc_lt_top.ne) hUSC.measurable.aestronglyMeasurable ?_
  rw [ae_restrict_iff' measurableSet_uIoc]
  refine Eventually.of_forall fun x hx => ?_
  have hx' : x ∈ Icc 0 (2 * Real.pi) := by
    rw [uIoc_of_le (by positivity)] at hx
    exact Ioc_subset_Icc_self hx
  simpa [Real.norm_eq_abs, γ] using hB x hx'

theorem disk_submean_add_of_levi_nonneg (hP : viscosityPshEquivalence) {n : ℕ} {Ω : Set (ComplexVec n)} {W Q : ComplexVec n → ℝ}
    (hSubset50 : IsOpen Ω) (hW : isPlurisubharmonic Ω W) (hQ : ∀ z ∈ Ω, ContDiffAt ℝ 2 Q z ∧ ∀ v, 0 ≤ leviForm2 Q z v) :
    isPlurisubharmonic Ω (W + Q) := by
  have hQp := plurisubharmonic_of_levi_form_nonneg hP hSubset50 hQ
  refine ⟨⟨fun z hz => ?_, fun z hz => ?_⟩, fun y v hdisc => ?_⟩
  · exact UpperSemicontinuousWithinAt.add (hW.1.1 z hz)
      ((hQ z hz).1.continuousAt.upperSemicontinuousAt.upperSemicontinuousWithinAt _)
  · obtain ⟨b, hb⟩ := hW.1.2 z hz
    obtain ⟨b', hb'⟩ := hQp.1.2 z hz
    exact ⟨b + b', by filter_upwards [hb, hb'] with x h1 h2; simp only [Pi.add_apply]; linarith⟩
  · have hDenPos : CircleIntegrable (fun ζ => Q (y + ζ • v)) 0 1 := by
      refine ContinuousOn.circleIntegrable zero_le_one fun ζ hζ => ?_
      have hz : y + ζ • v ∈ Ω := hdisc ζ (sphere_subset_closedBall hζ)
      exact ContinuousAt.continuousWithinAt (ContinuousAt.comp (x := ζ) (g := Q) (hQ _ hz).1.continuousAt
        (by fun_prop))
    have h := Real.circleAverage_add (circleIntegrable_of_disk_submean hW hdisc) hDenPos
    have e : (fun ζ : ℂ => (W + Q) (y + ζ • v)) = (fun ζ => W (y + ζ • v)) + (fun ζ => Q (y + ζ • v)) := rfl
    rw [e, h]
    simp only [Pi.add_apply]
    linarith [hW.2 y v hdisc, hQp.2 y v hdisc]

end ArithmeticCore.Hyperbolic2.DiskSubmeanAddition
