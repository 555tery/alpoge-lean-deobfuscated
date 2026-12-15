/- Reading edition
Establishes invariance under agreement on the unit disc, bounds integrals on smaller discs
and chooses a radius controlling logarithmic errors.
-/

import P.Hyperbolicity.P.ProofStepInterfaceProps

noncomputable section

open MeasureTheory Metric Set Filter Topology Complex

namespace ArithmeticCore.Hyperbolic2.Log2

variable {N n : ℕ}

private lemma sq_norm_nonneg2 (v : ComplexVec N) : 0 ≤ normSq2 v :=
  Finset.sum_nonneg fun _ _ => sq_nonneg _

private lemma disk_bound_mono {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] {T T' : ℝ} {f : ℂ → E}
    (h : isBoundedAnalyticDisk T f) (hT : T ≤ T') : isBoundedAnalyticDisk T' f :=
  ⟨h.1, fun z hz => (h.2.1 z hz).trans hT, h.2.2.trans hT⟩

private lemma pair_disc_bound_mono (C : Pair N n) {T T' : ℝ} {X : ℂ → ComplexVec N} {c : ℂ → Fin n → ComplexVec C.R}
    {L : ℂ → Fin (n + 1) → ComplexVec C.P} (h : C.isBoundedDiskWithDualFrame T X c L) (hT : T ≤ T') : C.isBoundedDiskWithDualFrame T' X c L :=
  ⟨h.1, disk_bound_mono h.2.1 hT, disk_bound_mono h.2.2.1 hT, disk_bound_mono h.2.2.2 hT⟩

private lemma cone_disc_bound_mono (C : Cone N n) {T T' : ℝ} {X : ℂ → ComplexVec N} {B : ℂ → Fin n → ComplexVec N}
    {L : ℂ → Fin (n + 1) → ComplexVec N} (h : C.IsBoundedDualFrame T X B L) (hT : T ≤ T') : C.IsBoundedDualFrame T' X B L :=
  ⟨h.1, disk_bound_mono h.2.1 hT, disk_bound_mono h.2.2.1 hT, disk_bound_mono h.2.2.2 hT⟩

private lemma deriv_eq_of_eqOn_unit_ball {f g : ℂ → ComplexVec N} (h : EqOn f g (ball 0 1)) {z : ℂ}
    (hz : z ∈ ball (0 : ℂ) 1) : deriv f z = deriv g z :=
  Filter.EventuallyEq.deriv_eq (Filter.eventuallyEq_of_mem (isOpen_ball.mem_nhds hz) h)

private lemma disc_energy_eq_of_eqOn {f g : ℂ → ComplexVec N} (h : EqOn f g (ball 0 1)) : diskEnergy f = diskEnergy g :=
  setIntegral_congr_fun measurableSet_ball fun z hz => by
    rw [deriv_eq_of_eqOn_unit_ball h hz, h hz]

private lemma disc_functional_eq_of_eqOn (C : MetricCone3 N n) (δ : ℝ) (φ : ComplexVec N → ℝ) {f g : ℂ → ComplexVec N}
    (h : EqOn f g (ball 0 1)) : C.weightedGreenEnergy δ φ f = C.weightedGreenEnergy δ φ g :=
  setIntegral_congr_fun measurableSet_ball fun z hz => by
    rw [deriv_eq_of_eqOn_unit_ball h hz, h hz]

private lemma perturbed_functional_eq_of_eqOn (C : MetricCone3 N n) (δ : ℝ) (φ : ComplexVec N → ℝ) (ε : ℝ) {f g : ℂ → ComplexVec N}
    (h : EqOn f g (ball 0 1)) : C.auxiliary_structure_of_components δ φ ε f = C.auxiliary_structure_of_components δ φ ε g := by
  unfold MetricCone3.auxiliary_structure_of_components
  rw [h (mem_ball_self one_pos), deriv_eq_of_eqOn_unit_ball h (mem_ball_self one_pos),
    disc_functional_eq_of_eqOn C δ φ h, disc_energy_eq_of_eqOn h]

private lemma prelim_valid_of_eqOn (C : MetricCone3 N n) {x : ComplexVec N} {f g : ℂ → ComplexVec N}
    (h : EqOn f g (ball 0 1)) (hf : C.IsAdmissibleDisc x f) : C.IsAdmissibleDisc x g := by
  obtain ⟨⟨hd, hp⟩, ⟨c, hc⟩, hi⟩ := hf
  refine ⟨⟨hd.congr fun z hz => (h hz).symm, fun z hz => ?_⟩, ⟨c, ?_⟩, ?_⟩
  · rw [← h hz]
    exact hp z hz
  · rw [← h (mem_ball_self one_pos)]
    exact hc
  · refine hi.congr_fun (fun z hz => ?_) measurableSet_ball
    dsimp only
    rw [deriv_eq_of_eqOn_unit_ball h hz, h hz]

private lemma projective_form_smul_right2 (y V : ComplexVec N) (c : ℂ) : projectiveMetricSq y (c • V) = ‖c‖ ^ 2 * projectiveMetricSq y V := by
  have h1 : normSq2 (c • V) = ‖c‖ ^ 2 * normSq2 V := by
    simp only [normSq2, Pi.smul_apply, smul_eq_mul, norm_mul, mul_pow, Finset.mul_sum]
  simp only [projectiveMetricSq, h1, dotProduct_smul, smul_eq_mul, norm_mul, mul_pow]
  ring

private lemma small_ball_integral_le_disc_energy {X : ℂ → ComplexVec N}
    (hi : IntegrableOn (fun z => normSq2 (deriv X z) / normSq2 (X z)) (ball 0 1)) {r : ℝ} (hr : r ≤ 1) :
    ∫ z in ball (0 : ℂ) r, normSq2 (deriv X z) / normSq2 (X z) ≤ diskEnergy X :=
  setIntegral_mono_set hi (Eventually.of_forall fun _ => div_nonneg (sq_norm_nonneg2 _) (sq_norm_nonneg2 _))
    (ae_of_all _ (ball_subset_ball hr))

private lemma disc_energy_nonneg2 (X : ℂ → ComplexVec N) : 0 ≤ diskEnergy X :=
  setIntegral_nonneg measurableSet_ball fun _ _ => div_nonneg (sq_norm_nonneg2 _) (sq_norm_nonneg2 _)

private lemma exists_radius_small_log_error (a c m : ℝ) (hm : 0 < m) :
    ∃ r ∈ Ioo (0 : ℝ) 1, (1 - r ^ 2) * a + c * (-Real.log r) < m := by
  have hc : ContinuousAt (fun r : ℝ => (1 - r ^ 2) * a + c * (-Real.log r)) 1 :=
    ((continuousAt_const.sub (continuousAt_id.pow 2)).mul continuousAt_const).add
      (continuousAt_const.mul (Real.continuousAt_log one_ne_zero).neg)
  have ht : Tendsto (fun r : ℝ => (1 - r ^ 2) * a + c * (-Real.log r)) (𝓝[<] 1) (𝓝 0) := by
    simpa using hc.tendsto.mono_left nhdsWithin_le_nhds
  have h1 : ∀ᶠ r in 𝓝[<] (1 : ℝ), r ∈ Ioo (0 : ℝ) 1 := Ioo_mem_nhdsLT (by norm_num)
  obtain ⟨r, hr, hr'⟩ := (h1.and (ht.eventually (eventually_lt_nhds hm))).exists
  exact ⟨r, hr, hr'⟩

theorem disc_restriction_step : PotentialLowerBoundOfRegular := by
  intro _ hGroundFamily hExistsBound2 hAdmissible2 hFiber hWeight3 hSections N n C δ φ x D v hδ hsup hx hD hL hV
  have hinv : isScaleInvariantSmooth φ := hsup.1
  obtain ⟨A, hA⟩ := hSections N n C δ φ hδ hsup
  obtain ⟨b, hb⟩ := hExistsBound2 N n C δ φ hinv
  refine le_of_forall_pos_le_add fun η hη => ?_
  have hη₁ : 0 < η / 3 := by positivity
  obtain ⟨ε, hε, X, hXSpec7, hLogNonneg9, hchar⟩ :=
    hFiber N n C δ φ x D hinv hx hD hL (η / 3 / (|A| + 1)) (by positivity)
  obtain ⟨Y, hYSpec11, hYX, hYMem3⟩ := hWeight3 N n C δ φ x ε X hinv hε hXSpec7
  have hXY : EqOn X Y (ball 0 1) := hYX.symm
  have hBounded5 : C.IsAdmissibleDisc x Y := prelim_valid_of_eqOn C hXY hXSpec7.1
  have hIndep3 : diskEnergy Y = diskEnergy X := (disc_energy_eq_of_eqOn hXY).symm
  have hCCondition : C.weightedGreenEnergy δ φ Y = C.weightedGreenEnergy δ φ X := (disc_functional_eq_of_eqOn C δ φ hXY).symm
  have hGEvalZero : C.auxiliary_structure_of_components δ φ ε Y = C.auxiliary_structure_of_components δ φ ε X := (perturbed_functional_eq_of_eqOn C δ φ ε hXY).symm
  obtain ⟨T₁, hT₁⟩ := hAdmissible2 N n C.toPair Y hYSpec11 hYMem3
  obtain ⟨T₂, hT₂⟩ := hGroundFamily N n C.toPair.toCone Y hYSpec11 hYMem3
  obtain ⟨θ, hθ, hInt2⟩ := hA (max T₁ T₂) ε hε (η / 3) hη₁
  obtain ⟨r, hr, hUpper⟩ :=
    exists_radius_small_log_error |projectiveMetricSq (Y 0) (deriv Y 0)| (|b| * diskEnergy Y) (min θ (η / 3)) (lt_min hθ hη₁)
  obtain ⟨c, L, hcLarge⟩ := hT₁ r hr
  obtain ⟨B, M, hCardLeM⟩ := hT₂ r hr
  have hcEstimate := pair_disc_bound_mono C.toPair hcLarge (le_max_left T₁ T₂)
  have hConeEstimate2 := cone_disc_bound_mono C.toPair.toCone hCardLeM (le_max_right T₁ T₂)
  obtain ⟨hadm, hSumEq20, hRescale4⟩ := hb x Y hBounded5 r hr
  have hENonneg : 0 ≤ diskEnergy Y := disc_energy_nonneg2 Y
  have hMulVec2 : diskEnergy (fun z => Y (r * z)) ≤ diskEnergy Y := by
    rw [hSumEq20]
    exact small_ball_integral_le_disc_energy hBounded5.2.2 hr.2.le
  have hEnergyNonneg2 : 0 ≤ diskEnergy (fun z => Y (r * z)) := disc_energy_nonneg2 _
  have hlog : 0 ≤ -Real.log r := neg_nonneg.mpr (Real.log_nonpos hr.1.le hr.2.le)
  have h1r : 0 ≤ 1 - r ^ 2 := by nlinarith [hr.1, hr.2]
  have hcd : |C.weightedGreenEnergy δ φ Y - C.weightedGreenEnergy δ φ (fun z => Y (r * z))| ≤
      |b| * diskEnergy Y * (-Real.log r) :=
    hRescale4.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (le_abs_self b) hENonneg) hlog)
  have hDerivative : deriv (fun z => Y (r * z)) 0 = (r : ℂ) • deriv Y 0 := by
    rw [deriv_comp_mul_left, mul_zero]
  have hR5 : ‖(r : ℂ)‖ ^ 2 = r ^ 2 := by
    rw [Complex.norm_real, Real.norm_eq_abs, sq_abs]
  have hgr : C.auxiliary_structure_of_components δ φ ε (fun z => Y (r * z)) = r ^ 2 * projectiveMetricSq (Y 0) (deriv Y 0) -
      C.weightedGreenEnergy δ φ (fun z => Y (r * z)) - ε * diskEnergy (fun z => Y (r * z)) := by
    simp only [MetricCone3.auxiliary_structure_of_components, hDerivative, projective_form_smul_right2, hR5, mul_zero]
  have hYBound4 : C.auxiliary_structure_of_components δ φ ε Y = projectiveMetricSq (Y 0) (deriv Y 0) - C.weightedGreenEnergy δ φ Y - ε * diskEnergy Y := rfl
  have hf1 := mul_le_mul_of_nonneg_left (le_abs_self (projectiveMetricSq (Y 0) (deriv Y 0))) h1r
  have hf2 := mul_nonneg h1r (abs_nonneg (projectiveMetricSq (Y 0) (deriv Y 0)))
  have hc1 := neg_abs_le (C.weightedGreenEnergy δ φ Y - C.weightedGreenEnergy δ φ (fun z => Y (r * z)))
  have hcBound3 := le_abs_self (C.weightedGreenEnergy δ φ Y - C.weightedGreenEnergy δ φ (fun z => Y (r * z)))
  have he1 := mul_le_mul_of_nonneg_left hMulVec2 hε.le
  have hm1 := min_le_left θ (η / 3)
  have hHalfBound := min_le_right θ (η / 3)
  have hMul3 := mul_nonneg (mul_nonneg (abs_nonneg b) hENonneg) hlog
  have hApproxDist : ∀ Z, C.IsAdmissibleDisc x Z → C.auxiliary_structure_of_components δ φ ε Z ≤ C.auxiliary_structure_of_components δ φ ε (fun z => Y (r * z)) + θ := by
    intro Z hDataZ
    have := hXSpec7.2 Z hDataZ
    linarith
  have hSqrtPos := hInt2 x (fun z => Y (r * z)) c L B M v hcEstimate hConeEstimate2 hadm hV hApproxDist
  have hw : ε * (1 + diskEnergy (fun z => Y (r * z))) ≤ η / 3 / (|A| + 1) := by
    rw [hIndep3] at hMulVec2
    nlinarith
  have hA1 : A * (ε * (1 + diskEnergy (fun z => Y (r * z)))) ≤ |A| * (ε * (1 + diskEnergy (fun z => Y (r * z)))) :=
    mul_le_mul_of_nonneg_right (le_abs_self A) (mul_nonneg hε.le (by linarith))
  have hA2 := mul_le_mul_of_nonneg_left hw (abs_nonneg A)
  have hAuxBound3 : |A| * (η / 3 / (|A| + 1)) ≤ η / 3 := by
    rw [mul_div_assoc', div_le_iff₀ (by positivity)]
    nlinarith [abs_nonneg A]
  have hAε : A * ε * (1 + diskEnergy (fun z => Y (r * z))) = A * (ε * (1 + diskEnergy (fun z => Y (r * z)))) := by ring
  linarith

end ArithmeticCore.Hyperbolic2.Log2
