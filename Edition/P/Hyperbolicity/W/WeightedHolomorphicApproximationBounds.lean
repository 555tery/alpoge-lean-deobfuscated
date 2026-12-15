/- Reading edition
Derives eventual local uniform bounds for holomorphic approximants from weighted squared
error estimates and local upper bounds on the varying weights.
-/

import P.Hyperbolicity.A.AnalyticImplicationsForPeriodWeights

noncomputable section

open MeasureTheory Metric Set Filter Topology
open scoped ContDiff ENNReal

namespace ArithmeticCore.Hyperbolic2

private lemma levi_form_add3 {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] {f g : E → ℝ} {y : E}
    (hf : ContDiffAt ℝ 2 f y) (hg : ContDiffAt ℝ 2 g y) (v : E) :
    leviForm2 (f + g) y v = leviForm2 f y v + leviForm2 g y v := by
  have h1 : fderiv ℝ (f + g) =ᶠ[𝓝 y] fderiv ℝ f + fderiv ℝ g := by
    filter_upwards [hf.eventually (by simp), hg.eventually (by simp)] with z hfz hzSpec3
    exact fderiv_add (hfz.differentiableAt (by norm_num)) (hzSpec3.differentiableAt (by norm_num))
  have hf1 : DifferentiableAt ℝ (fderiv ℝ f) y :=
    (hf.fderiv_right (m := 1) (by norm_num)).differentiableAt (by norm_num)
  have hg1 : DifferentiableAt ℝ (fderiv ℝ g) y :=
    (hg.fderiv_right (m := 1) (by norm_num)).differentiableAt (by norm_num)
  unfold leviForm2
  rw [h1.fderiv_eq, fderiv_add hf1 hg1]
  simp only [add_apply]
  ring

private lemma exhaustion_strict_sublevel (hL : leviFormCalculus) {n : ℕ} {Ω : Set (ComplexVec n)} {ρ : ComplexVec n → ℝ}
    (hOpen29 : IsOpen Ω) (hρ : ContDiffOn ℝ ∞ ρ Ω) (hPlurisub : ∀ y ∈ Ω, ∀ v, 0 ≤ leviForm2 ρ y v)
    (hCompactSublevel : ∀ a, IsCompact {y ∈ Ω | ρ y ≤ a}) (c : ℝ) : isPseudoconvexDomain {y ∈ Ω | ρ y < c} := by
  set χ : ℝ → ℝ := fun t => (c - t)⁻¹
  have hderiv : ∀ t, t ≠ c → HasDerivAt χ (-(-1) / (c - t) ^ 2) t := fun t ht =>
    ((hasDerivAt_id t).const_sub c).inv (sub_ne_zero.2 (Ne.symm ht))
  have hLogLe : ∀ t, t < c → 0 ≤ deriv χ t ∧ 0 ≤ deriv (deriv χ) t := by
    intro t ht
    have hct : 0 < c - t := sub_pos.2 ht
    refine ⟨?_, ?_⟩
    · rw [(hderiv t ht.ne).deriv]
      positivity
    · have heq : deriv χ =ᶠ[𝓝 t] fun s => ((c - s) ^ 2)⁻¹ := by
        filter_upwards [eventually_ne_nhds ht.ne] with s hs
        rw [(hderiv s hs).deriv]
        ring
      have hd : HasDerivAt (fun s => ((c - s) ^ 2)⁻¹)
          (-(2 * (c - t) ^ (2 - 1) * (-1)) / ((c - t) ^ 2) ^ 2) t :=
        (((hasDerivAt_id t).const_sub c).pow 2).inv (pow_ne_zero 2 hct.ne')
      rw [heq.deriv_eq, hd.deriv]
      have : 0 ≤ 2 * (c - t) ^ (2 - 1) := by positivity
      have : 0 ≤ ((c - t) ^ 2) ^ 2 := by positivity
      apply div_nonneg _ this
      linarith
  refine ⟨hρ.continuousOn.isOpen_inter_preimage hOpen29 isOpen_Iio, fun y => χ (ρ y), ?_, ?_, ?_⟩
  · refine ((contDiffOn_const.sub (hρ.mono (sep_subset _ _))).inv ?_)
    intro y hy
    exact sub_ne_zero.2 (Ne.symm hy.2.ne)
  · intro y hy v
    have hContDiff4 : ContDiffAt ℝ 2 ρ y :=
      (hρ.contDiffAt (hOpen29.mem_nhds hy.1)).of_le (by simp)
    have hChiValue : ContDiffAt ℝ 2 χ (ρ y) :=
      (contDiffAt_const.sub contDiffAt_id).inv (sub_ne_zero.2 (Ne.symm hy.2.ne))
    have key := hL.2.2.1 (ComplexVec n) χ ρ y v hContDiff4 hChiValue
    change 0 ≤ leviForm2 (χ ∘ ρ) y v
    rw [key]
    obtain ⟨h1, h2⟩ := hLogLe (ρ y) hy.2
    have := hPlurisub y hy.1 v
    positivity
  · intro a
    rcases le_or_gt a 0 with ha | ha
    · convert isCompact_empty
      ext y
      exact ⟨fun hy => absurd hy.2 (not_le.2 (lt_of_le_of_lt ha (inv_pos.2 (sub_pos.2 hy.1.2)))),
        fun hy => hy.elim⟩
    · convert hCompactSublevel (c - a⁻¹) using 1
      ext y
      constructor
      · rintro ⟨⟨hy, hyc⟩, hya⟩
        refine ⟨hy, ?_⟩
        have := (inv_le_comm₀ (sub_pos.2 hyc) ha).1 hya
        linarith
      · rintro ⟨hy, hya⟩
        have hia : 0 < a⁻¹ := inv_pos.2 ha
        have hyc : ρ y < c := by linarith
        refine ⟨⟨hy, hyc⟩, ?_⟩
        exact (inv_le_comm₀ (sub_pos.2 hyc) ha).2 (by linarith)

private lemma regularization_le_of_closedBall_bound {n : ℕ} {ρ w : ComplexVec n → ℝ} {s B : ℝ} {y : ComplexVec n} (hρ : isRadialMollifier ρ)
    (hs : 0 < s) (hB : 0 ≤ B) (hw : ∀ z ∈ closedBall y s, w z ≤ B) : convolve ρ s w y ≤ B := by
  unfold convolve
  by_cases hint : Integrable (fun ζ => ρ ζ * w (y + s • ζ))
  · have hRhoIntegrable : Integrable ρ := Integrable.of_integral_ne_zero (by rw [hρ.2.2.2.1]; norm_num)
    calc ∫ ζ, ρ ζ * w (y + s • ζ) ≤ ∫ ζ, ρ ζ * B := by
          refine integral_mono hint (hRhoIntegrable.mul_const B) (fun ζ => ?_)
          by_cases hζ : ρ ζ = 0
          · simp [hζ]
          · have hmem : ζ ∈ ball (0 : ComplexVec n) 1 := hρ.2.2.1 (subset_tsupport _ hζ)
            rw [mem_ball_zero_iff] at hmem
            have hz : y + s • ζ ∈ closedBall y s := by
              rw [mem_closedBall, dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_of_nonneg hs.le]
              exact mul_le_of_le_one_right hs.le hmem.le
            exact mul_le_mul_of_nonneg_left (hw _ hz) (hρ.2.1 ζ)
      _ = B := by rw [integral_mul_const, hρ.2.2.2.1, one_mul]
  · rw [integral_undef hint]
    exact hB

private lemma eventually_locally_bounded_approximants (hH : holomorphicMeanValueAndMontel) {n : ℕ} {Ω : Set (ComplexVec n)}
    {g : ComplexVec n → ℂ} {φ : ComplexVec n → ℝ} {W : ℕ → ComplexVec n → ℝ} {U : ℕ → Set (ComplexVec n)} {h : ℕ → ComplexVec n → ℂ}
    {M : ENNReal} (hM : M ≠ ⊤) (hg : ContinuousOn g Ω) (hφ : ContinuousOn φ Ω) (hU : ∀ k, IsOpen (U k))
    (hh : ∀ k, DifferentiableOn ℂ (h k) (U k))
    (hest : ∀ k, mass2 (U k) (fun y => ‖g y - h k y‖ ^ 2) (φ + W k) ≤ M)
    (hloc : ∀ y ∈ Ω, ∃ r > 0, closedBall y r ⊆ Ω ∧ ∃ B, ∀ᶠ k in atTop, ball y r ⊆ U k ∧ ∀ z ∈ ball y r, W k z ≤ B) :
    ∀ y ∈ Ω, ∃ s > 0, ∃ b, ∀ᶠ k in atTop, DifferentiableOn ℂ (h k) (ball y s) ∧ ∀ z ∈ ball y s, ‖h k z‖ ≤ b := by
  intro y hy
  obtain ⟨r, hr, hsub, B, hEventuallyEq13⟩ := hloc y hy
  obtain ⟨sameValueAt, hC4⟩ := (isCompact_closedBall y r).exists_bound_of_continuousOn (hg.mono hsub)
  obtain ⟨hInfLe3, hMapAux13⟩ := (isCompact_closedBall y r).exists_bound_of_continuousOn (hφ.mono hsub)
  set V : ENNReal := volume (ball (0 : ComplexVec n) (r / 2)) with hV
  have hV0 : V ≠ 0 := (measure_ball_pos volume _ (by linarith)).ne'
  have hV6 : V ≠ ⊤ := measure_ball_lt_top.ne
  set c₁ : ENNReal := ENNReal.ofReal (2 * sameValueAt ^ 2)
  set c₂ : ENNReal := ENNReal.ofReal (2 * Real.exp (hInfLe3 + B))
  set A : ENNReal := c₁ * volume (ball y r) + c₂ * M with hA
  have hApprox : A ≠ ⊤ := by
    refine ENNReal.add_ne_top.2 ⟨ENNReal.mul_ne_top ENNReal.ofReal_ne_top measure_ball_lt_top.ne,
      ENNReal.mul_ne_top ENNReal.ofReal_ne_top hM⟩
  refine ⟨r / 2, by linarith, Real.sqrt (A.toReal / V.toReal), ?_⟩
  filter_upwards [hEventuallyEq13] with k ⟨hball, hWBound21⟩
  have hBallSub7 : ball y (r / 2) ⊆ U k := (ball_subset_ball (by linarith)).trans hball
  refine ⟨(hh k).mono hBallSub7, fun z hz => ?_⟩
  have hZNear : ball z (r / 2) ⊆ ball y r := by
    refine ball_subset_ball' ?_
    have := mem_ball.1 hz
    linarith
  have hIntegralZero := ((hH n (U k) (hU k)).1 (h k) (hh k)).2 z (r / 2) (by linarith) (hZNear.trans hball)
  rw [Measure.addHaar_ball_center] at hIntegralZero
  have hPoint4 : ∀ x ∈ ball y r, ENNReal.ofReal (‖h k x‖ ^ 2) ≤
      c₁ + c₂ * ENNReal.ofReal (‖g x - h k x‖ ^ 2 * Real.exp (-(φ + W k) x)) := by
    intro x hx
    have hxc : x ∈ closedBall y r := ball_subset_closedBall hx
    have hgx : ‖g x‖ ≤ sameValueAt := hC4 x hxc
    have hPhi3 : φ x ≤ hInfLe3 := (le_abs_self _).trans (by simpa [Real.norm_eq_abs] using hMapAux13 x hxc)
    have hWx : W k x ≤ B := hWBound21 x hx
    set d := ‖g x - h k x‖ ^ 2 with hd
    have hdNonneg : 0 ≤ d := by positivity
    have hsq : ‖h k x‖ ^ 2 ≤ 2 * sameValueAt ^ 2 + 2 * d := by
      have h1 : ‖h k x‖ ≤ ‖g x‖ + ‖g x - h k x‖ := by
        have := norm_sub_le (g x) (g x - h k x)
        simpa using this
      have h2 : 0 ≤ ‖g x‖ := norm_nonneg _
      have e1 : ‖h k x‖ ^ 2 ≤ (‖g x‖ + ‖g x - h k x‖) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) h1 2
      have e2 : ‖g x‖ ^ 2 ≤ sameValueAt ^ 2 := pow_le_pow_left₀ h2 hgx 2
      have e3 : (‖g x‖ + ‖g x - h k x‖) ^ 2 ≤ 2 * ‖g x‖ ^ 2 + 2 * ‖g x - h k x‖ ^ 2 := by
        nlinarith [sq_nonneg (‖g x‖ - ‖g x - h k x‖)]
      rw [hd]
      linarith
    have hExp : d ≤ Real.exp (hInfLe3 + B) * (d * Real.exp (-(φ + W k) x)) := by
      have he : 1 ≤ Real.exp (hInfLe3 + B) * Real.exp (-(φ + W k) x) := by
        rw [← Real.exp_add]
        apply Real.one_le_exp
        simp only [Pi.add_apply]
        linarith
      nlinarith
    calc ENNReal.ofReal (‖h k x‖ ^ 2)
        ≤ ENNReal.ofReal (2 * sameValueAt ^ 2 + 2 * Real.exp (hInfLe3 + B) * (d * Real.exp (-(φ + W k) x))) := by
          apply ENNReal.ofReal_le_ofReal
          nlinarith
      _ = c₁ + c₂ * ENNReal.ofReal (d * Real.exp (-(φ + W k) x)) := by
          rw [ENNReal.ofReal_add (by positivity) (by positivity), ENNReal.ofReal_mul (p := 2 * Real.exp (hInfLe3 + B)) (by positivity)]
  have hint : ∫⁻ x in ball z (r / 2), ENNReal.ofReal (‖h k x‖ ^ 2) ≤ A := by
    calc ∫⁻ x in ball z (r / 2), ENNReal.ofReal (‖h k x‖ ^ 2)
        ≤ ∫⁻ x in ball y r, ENNReal.ofReal (‖h k x‖ ^ 2) := lintegral_mono_set hZNear
      _ ≤ ∫⁻ x in ball y r, (c₁ + c₂ * ENNReal.ofReal (‖g x - h k x‖ ^ 2 * Real.exp (-(φ + W k) x))) :=
          setLIntegral_mono' measurableSet_ball hPoint4
      _ = c₁ * volume (ball y r) +
            c₂ * ∫⁻ x in ball y r, ENNReal.ofReal (‖g x - h k x‖ ^ 2 * Real.exp (-(φ + W k) x)) := by
          rw [lintegral_add_left measurable_const, setLIntegral_const,
            lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
      _ ≤ A := by
          rw [hA]
          gcongr
          exact (lintegral_mono_set hball).trans (hest k)
  have hle : ENNReal.ofReal (‖h k z‖ ^ 2) ≤ A / V :=
    (ENNReal.le_div_iff_mul_le (Or.inl hV0) (Or.inl hV6)).2 (hIntegralZero.trans hint)
  have hNormProd : ‖h k z‖ ^ 2 ≤ A.toReal / V.toReal := by
    rw [← ENNReal.toReal_div]
    exact (ENNReal.ofReal_le_iff_le_toReal (ENNReal.div_ne_top hApprox hV0)).1 hle
  calc ‖h k z‖ = Real.sqrt (‖h k z‖ ^ 2) := (Real.sqrt_sq (norm_nonneg _)).symm
    _ ≤ Real.sqrt (A.toReal / V.toReal) := Real.sqrt_le_sqrt hNormProd

theorem weighted_approximation_exhaustion_step : WeightedHolomorphicApproximationStep2 := by
  intro hL hH hS hW n Ω g F φ w hOpen29 hw hD
  obtain ⟨hOmegaOpen4, ρ, hρ, hSubstAux, hCoe⟩ := hOpen29
  obtain ⟨⟨b, hb⟩, hS3⟩ := hS n
  have hUpperEstimate3 := hS3 Ω w b hOmegaOpen4 hw hb
  by_cases hM : mass2 Ω F (w + φ) = ⊤
  · exact ⟨0, differentiableOn_const 0, by rw [hM, ENNReal.mul_top two_ne_zero]; exact le_top⟩
  obtain ⟨hgs, hPhiSpec, hFc, hDom⟩ := hD
  have hRhoAux12 : ContinuousOn ρ Ω := hρ.continuousOn
  have hopen : ∀ c : ℝ, IsOpen {y ∈ Ω | ρ y < c} := fun c => hRhoAux12.isOpen_inter_preimage hOmegaOpen4 isOpen_Iio
  have hδ : ∀ k : ℕ, ∃ δ > 0, cthickening δ {y ∈ Ω | ρ y ≤ k + 1} ⊆ Ω := fun k =>
    (hCoe _).exists_cthickening_subset_open hOmegaOpen4 (sep_subset _ _)
  choose δ hDeltaPos2 hDeltaSub using hδ
  set s : ℕ → ℝ := fun k => min (δ k) (1 / ((k : ℝ) + 1)) with hsDef2
  have hSPos3 : ∀ k, 0 < s k := fun k => lt_min (hDeltaPos2 k) (by positivity)
  have hs0 : Tendsto s atTop (𝓝 0) :=
    squeeze_zero (fun k => (hSPos3 k).le) (fun k => min_le_right _ _) tendsto_one_div_add_atTop_nhds_zero_nat
  have hBallSubset2 : ∀ k : ℕ, ∀ y ∈ Ω, ρ y < k + 1 → closedBall y (s k) ⊆ Ω := fun k y hy hContDiff4 =>
    ((closedBall_subset_cthickening (show y ∈ {y ∈ Ω | ρ y ≤ (k : ℝ) + 1} from ⟨hy, hContDiff4.le⟩) _).trans (cthickening_mono (min_le_left _ _) _)).trans (hDeltaSub k)
  set W : ℕ → ComplexVec n → ℝ := fun k => convolve b (s k) w with hWDef2
  have hRadiusControl : ∀ (k : ℕ) (y : ComplexVec n), y ∈ Ω → ρ y < k + 1 →
      ContDiffAt ℝ ∞ (W k) y ∧ w y ≤ W k y ∧ ∀ v, 0 ≤ leviForm2 (W k) y v := fun k y hy hContDiff4 =>
    hUpperEstimate3.2 (s k) (hSPos3 k) y (hBallSubset2 k y hy hContDiff4)
  have step : ∀ k : ℕ, ∃ h : ComplexVec n → ℂ, DifferentiableOn ℂ h (interior {y ∈ Ω | ρ y ≤ k}) ∧
      mass2 (interior {y ∈ Ω | ρ y ≤ k}) (fun y => ‖g y - h y‖ ^ 2) (φ + W k) ≤ 2 * mass2 Ω F (w + φ) := by
    intro k
    have hsub : {y ∈ Ω | ρ y < k + 1} ⊆ Ω := sep_subset _ _
    have hdom : Dominated {y ∈ Ω | ρ y < k + 1} g F (φ + W k) := by
      refine ⟨hgs.mono hsub, (hPhiSpec.mono hsub).add fun y hy => (hRadiusControl k y hy.1 hy.2).1.contDiffWithinAt,
        hFc.mono hsub, fun y hy => ⟨(hDom y hy.1).1, fun v => ?_⟩⟩
      have hPhiRegular : ContDiffAt ℝ 2 φ y := (hPhiSpec.contDiffAt (hOmegaOpen4.mem_nhds hy.1)).of_le (by simp)
      have hWAt : ContDiffAt ℝ 2 (W k) y := (hRadiusControl k y hy.1 hy.2).1.of_le (by simp)
      rw [levi_form_add3 hPhiRegular hWAt]
      have h1 := (hDom y hy.1).2 v
      have h2 := (hRadiusControl k y hy.1 hy.2).2.2 v
      exact ⟨by linarith [h1.1], h1.2.trans (mul_le_mul_of_nonneg_left (by linarith) (hDom y hy.1).1)⟩
    obtain ⟨h, hd, he⟩ := hW n {y ∈ Ω | ρ y < k + 1} {y ∈ Ω | ρ y ≤ k} g F (φ + W k)
      (exhaustion_strict_sublevel hL hOmegaOpen4 hρ hSubstAux hCoe _) (hCoe _) (fun y hy => ⟨hy.1, by linarith [hy.2]⟩) hdom
    refine ⟨h, hd, he.trans ?_⟩
    gcongr
    calc mass2 {y ∈ Ω | ρ y < k + 1} F (φ + W k) ≤ mass2 {y ∈ Ω | ρ y < k + 1} F (w + φ) := by
          refine setLIntegral_mono' (hopen _).measurableSet fun y hy => ENNReal.ofReal_le_ofReal ?_
          have := (hRadiusControl k y hy.1 hy.2).2.1
          simp only [Pi.add_apply]
          exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 (by linarith)) (hDom y hy.1).1
      _ ≤ mass2 Ω F (w + φ) := lintegral_mono_set hsub
  choose h hContinuous13 hest using step
  have hUSub : ∀ k : ℕ, {y ∈ Ω | ρ y < k} ⊆ interior {y ∈ Ω | ρ y ≤ k} := fun k =>
    interior_maximal (fun y hy => ⟨hy.1, hy.2.le⟩) (hopen _)
  have hloc : ∀ y ∈ Ω, ∃ r > 0, closedBall y r ⊆ Ω ∧ ∃ B, ∀ᶠ k : ℕ in atTop,
      ball y r ⊆ interior {y ∈ Ω | ρ y ≤ k} ∧ ∀ z ∈ ball y r, W k z ≤ B := by
    intro y hy
    obtain ⟨r, hr, hLiftZero2⟩ := nhds_basis_closedBall.mem_iff.1 (hOmegaOpen4.mem_nhds hy)
    have hBallSub7 : closedBall y (r / 2) ⊆ closedBall y r := closedBall_subset_closedBall (half_le_self hr.le)
    refine ⟨r / 2, half_pos hr, hBallSub7.trans hLiftZero2, ?_⟩
    have hK : IsCompact (closedBall y r) := isCompact_closedBall y r
    obtain ⟨mem_of_integral3, hGramLower⟩ := (hw.1.1.mono hLiftZero2).bddAbove_of_isCompact hK
    obtain ⟨boundedSeries, hRhoUpper⟩ := hK.bddAbove_image (hRhoAux12.mono hLiftZero2)
    refine ⟨max mem_of_integral3 0, ?_⟩
    filter_upwards [tendsto_natCast_atTop_atTop.eventually_gt_atTop boundedSeries,
      hs0.eventually (gt_mem_nhds (half_pos hr))] with k hLtHalf hkBound6
    refine ⟨fun z hz => hUSub k ?_, fun z hz => ?_⟩
    · have hAlgebraic : z ∈ closedBall y r := hBallSub7 (ball_subset_closedBall hz)
      exact ⟨hLiftZero2 hAlgebraic, (hRhoUpper (mem_image_of_mem ρ hAlgebraic)).trans_lt hLtHalf⟩
    · refine regularization_le_of_closedBall_bound hb (hSPos3 k) (le_max_right _ _) fun x hx => ?_
      have hxK : x ∈ closedBall y r := by
        rw [mem_closedBall] at hx ⊢
        rw [mem_ball] at hz
        linarith [dist_triangle x z y]
      exact (hGramLower (mem_image_of_mem w hxK)).trans (le_max_left _ _)
  have hBounded3 := eventually_locally_bounded_approximants hH (ENNReal.mul_ne_top ENNReal.ofNat_ne_top hM) hgs.continuousOn hPhiSpec.continuousOn
    (fun k => isOpen_interior) hContinuous13 hest hloc
  obtain ⟨H, σ, hσ, hHAux, hconv⟩ := (hH n Ω hOmegaOpen4).2 h hBounded3
  refine ⟨H, hHAux, ?_⟩
  set G : ℕ → ComplexVec n → ℝ≥0∞ := fun k => {y ∈ Ω | ρ y < k}.indicator
    fun y => ENNReal.ofReal (‖g y - h k y‖ ^ 2 * Real.exp (-(φ y + W k y))) with hGDef
  have hAEMeasurable : ∀ k, AEMeasurable (G (σ k)) (volume.restrict Ω) := by
    intro k
    refine ((aemeasurable_indicator_iff (hopen _).measurableSet).2 ?_).mono_measure Measure.restrict_le_self
    refine ContinuousOn.aemeasurable (ENNReal.continuous_ofReal.comp_continuousOn ?_) (hopen _).measurableSet
    have hValid3 : ContinuousOn (W (σ k)) {y ∈ Ω | ρ y < (σ k : ℕ)} := fun y hy =>
      (hRadiusControl (σ k) y hy.1 (by linarith [hy.2])).1.continuousAt.continuousWithinAt
    exact (((hgs.continuousOn.mono (sep_subset _ _)).sub ((hContinuous13 (σ k)).continuousOn.mono (hUSub _))).norm.pow 2).mul
      (Real.continuous_exp.comp_continuousOn ((hPhiSpec.continuousOn.mono (sep_subset _ _)).add hValid3).neg)
  have hlim : ∀ y ∈ Ω, Tendsto (fun k => G (σ k) y) atTop
      (𝓝 (ENNReal.ofReal (‖g y - H y‖ ^ 2 * Real.exp (-(w + φ) y)))) := by
    intro y hy
    have hSigmaAux2 : Tendsto (fun k => ((σ k : ℕ) : ℝ)) atTop atTop :=
      tendsto_natCast_atTop_atTop.comp hσ.tendsto_atTop
    have hEventuallyEq13 : (fun k => ENNReal.ofReal (‖g y - h (σ k) y‖ ^ 2 * Real.exp (-(φ y + W (σ k) y))))
        =ᶠ[atTop] fun k => G (σ k) y := by
      filter_upwards [hSigmaAux2.eventually_gt_atTop (ρ y)] with k hk
      exact (indicator_of_mem (show y ∈ {y ∈ Ω | ρ y < (σ k : ℕ)} from ⟨hy, hk⟩)
        (fun y => ENNReal.ofReal (‖g y - h (σ k) y‖ ^ 2 * Real.exp (-(φ y + W (σ k) y))))).symm
    refine Tendsto.congr' hEventuallyEq13 (ENNReal.tendsto_ofReal ?_)
    have hSigma9 : Tendsto (fun k => s (σ k)) atTop (𝓝[>] 0) :=
      tendsto_nhdsWithin_iff.2 ⟨hs0.comp hσ.tendsto_atTop, Eventually.of_forall fun k => hSPos3 _⟩
    have hWAux2 : Tendsto (fun k => W (σ k) y) atTop (𝓝 (w y)) := (hUpperEstimate3.1 y hy).comp hSigma9
    have hHeight : Tendsto (fun k => h (σ k) y) atTop (𝓝 (H y)) := hconv.tendsto_at hy
    have := ((tendsto_const_nhds (x := g y)).sub hHeight).norm.pow 2 |>.mul
      ((Real.continuous_exp.tendsto _).comp ((tendsto_const_nhds (x := φ y)).add hWAux2).neg)
    rw [show -(w + φ) y = -(φ y + w y) by simp [add_comm]]
    exact this
  calc mass2 Ω (fun y => ‖g y - H y‖ ^ 2) (w + φ) = ∫⁻ y in Ω, liminf (fun k => G (σ k) y) atTop :=
        setLIntegral_congr_fun hOmegaOpen4.measurableSet fun y hy => ((hlim y hy).liminf_eq).symm
    _ ≤ liminf (fun k => ∫⁻ y in Ω, G (σ k) y) atTop := lintegral_liminf_le' hAEMeasurable
    _ ≤ liminf (fun _ : ℕ => 2 * mass2 Ω F (w + φ)) atTop := liminf_le_liminf (Eventually.of_forall fun k => ?_)
    _ = 2 * mass2 Ω F (w + φ) := liminf_const _
  calc ∫⁻ y in Ω, G (σ k) y ≤ ∫⁻ y, G (σ k) y := setLIntegral_le_lintegral _ _
    _ = ∫⁻ y in {y ∈ Ω | ρ y < (σ k : ℕ)},
        ENNReal.ofReal (‖g y - h (σ k) y‖ ^ 2 * Real.exp (-(φ y + W (σ k) y))) :=
      lintegral_indicator (hopen _).measurableSet _
    _ ≤ ∫⁻ y in interior {y ∈ Ω | ρ y ≤ (σ k : ℕ)},
        ENNReal.ofReal (‖g y - h (σ k) y‖ ^ 2 * Real.exp (-(φ y + W (σ k) y))) := lintegral_mono_set (hUSub _)
    _ ≤ 2 * mass2 Ω F (w + φ) := hest (σ k)

end ArithmeticCore.Hyperbolic2
