/- Reading edition
Establishes monotonicity of analytic disc bounds, computes center derivatives of
variations and shows nonvanishing analytic rescaling preserves weighted energy and the
central projective form.
-/

import P.Hyperbolicity.A.AnalyticImplicationsForPeriodWeights

noncomputable section

open MeasureTheory Metric Set Filter Topology Complex
open scoped ContDiff ComplexOrder

namespace ArithmeticCore.Hyperbolic2.AnalyticConeDiscBoundsAndVariations

open ArithmeticCore.Hyperbolic2

variable {N n : ℕ}

private lemma continuous_normSq5 : Continuous (normSq2 : ComplexVec N → ℝ) := by
  unfold normSq2
  exact continuous_finsetSum _ fun i _ => ((continuous_apply i).norm).pow 2

private lemma normSq_nonneg12 (y : ComplexVec N) : 0 ≤ normSq2 y :=
  Finset.sum_nonneg fun i _ => sq_nonneg ‖y i‖

private lemma normSq_pos11 {y : ComplexVec N} (hy : y ≠ 0) : 0 < normSq2 y := by
  obtain ⟨i, hi⟩ := Function.ne_iff.1 hy
  exact lt_of_lt_of_le (pow_pos (norm_pos_iff.2 hi) 2)
    (Finset.single_le_sum (f := fun j => ‖y j‖ ^ 2) (fun j _ => sq_nonneg ‖y j‖) (Finset.mem_univ i))

private lemma eval_smul_eq_zero {p : MvPolynomial (Fin N) ℂ} (hp : ∃ e, p.IsHomogeneous e) {y : ComplexVec N}
    (hy : MvPolynomial.eval y p = 0) (c : ℂ) : MvPolynomial.eval (c • y) p = 0 := by
  obtain ⟨e, he⟩ := hp
  have key : MvPolynomial.eval (c • y) p = c ^ e * MvPolynomial.eval y p := by
    rw [MvPolynomial.eval_eq, MvPolynomial.eval_eq, Finset.mul_sum]
    refine Finset.sum_congr rfl fun d hd => ?_
    have hsum : ∑ i ∈ d.support, d i = e := (he.degree_eq_sum_deg_support hd).symm
    simp only [Pi.smul_apply, smul_eq_mul, mul_pow, Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum, hsum]
    ring
  rw [key, hy, mul_zero]

theorem boundedBy_mono {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] {T T' : ℝ} {f : ℂ → E}
    (h : isBoundedAnalyticDisk T f) (hT : T ≤ T') : isBoundedAnalyticDisk T' f :=
  ⟨h.1, fun z hz => (h.2.1 z hz).trans hT, h.2.2.trans hT⟩

theorem isGaussianWitness_mono {C : Cone N n} {T T' : ℝ} {X : ℂ → ComplexVec N} {B : ℂ → Fin n → ComplexVec N}
    {L : ℂ → Fin (n + 1) → ComplexVec N} (h : C.IsBoundedDualFrame T X B L) (hT : T ≤ T') : C.IsBoundedDualFrame T' X B L :=
  ⟨h.1, boundedBy_mono h.2.1 hT, boundedBy_mono h.2.2.1 hT, boundedBy_mono h.2.2.2 hT⟩

theorem disc_variation_bound_mono {C : Cone N n} {ρ T T' : ℝ} {X V : ℂ → ComplexVec N} {Y : ℂ → ℂ → ComplexVec N}
    (h : C.IsRegularFamily ρ T X V Y) (hT : T ≤ T') : C.IsRegularFamily ρ T' X V Y := by
  obtain ⟨h1, W, R, hW, hR⟩ := h
  exact ⟨h1, W, R, boundedBy_mono hW hT, fun t ht => ⟨boundedBy_mono (hR t ht).1 hT, (hR t ht).2⟩⟩

theorem one_le_mul_norm_of_isGaussianWitness {C : Cone N n} {T : ℝ} {X : ℂ → ComplexVec N} {B : ℂ → Fin n → ComplexVec N}
    {L : ℂ → Fin (n + 1) → ComplexVec N} (h : C.IsBoundedDualFrame T X B L) : ∀ z ∈ closedBall (0 : ℂ) 1, 1 ≤ (N * T) * ‖X z‖ := by
  intro z hz
  obtain ⟨hfr, -, -, hL⟩ := h
  have h1 := (hfr z hz).2 0 0
  simp only [Fin.cons_zero, ite_true] at h1
  have hLinearAux2 : ‖L z 0‖ ≤ T := (norm_le_pi_norm (L z) 0).trans (hL.2.1 z hz)
  have hT : 0 ≤ T := (norm_nonneg _).trans hLinearAux2
  calc (1 : ℝ) = ‖L z 0 ⬝ᵥ X z‖ := by rw [h1]; simp
    _ ≤ ∑ i, ‖L z 0 i‖ * ‖X z i‖ := by
        unfold dotProduct
        exact (norm_sum_le _ _).trans (le_of_eq (by simp))
    _ ≤ ∑ _i : Fin N, T * ‖X z‖ := Finset.sum_le_sum fun i _ =>
        mul_le_mul ((norm_le_pi_norm _ i).trans hLinearAux2) (norm_le_pi_norm _ i) (norm_nonneg _) hT
    _ = (N * T) * ‖X z‖ := by simp [Finset.sum_const]; ring

theorem dirichletEnergy_nonneg (X : ℂ → ComplexVec N) : 0 ≤ diskEnergy X :=
  setIntegral_nonneg measurableSet_ball fun _ _ => div_nonneg (normSq_nonneg12 _) (normSq_nonneg12 _)

theorem bounded_z_smul_and_deriv_zero {T : ℝ} {b : ℂ → Fin n → ComplexVec N} (hb : isBoundedAnalyticDisk T b) (j : Fin n) :
    isBoundedAnalyticDisk (3 * |T| + 2 * T ^ 2 * (volume (ball (0 : ℂ) 1)).toReal) (fun z => z • b z j) ∧
      deriv (fun z => z • b z j) 0 = b 0 j := by
  have hbj : ∀ z ∈ closedBall (0 : ℂ) 1, AnalyticAt ℂ (fun z => b z j) z := fun z hz =>
    analyticAt_pi_iff.1 (hb.1 z hz) j
  have hV : AnalyticOnNhd ℂ (fun z => z • b z j) (closedBall 0 1) := fun z hz => analyticAt_id.smul (hbj z hz)
  have hd : ∀ w ∈ closedBall (0 : ℂ) 1, deriv (fun z => z • b z j) w = w • deriv (fun z => b z j) w + b w j :=
    fun w hw => by
      have h : HasDerivAt (fun z => z • b z j) (w • deriv (fun z => b z j) w + (1 : ℂ) • b w j) w :=
        (hasDerivAt_id' w).smul (hbj w hw).differentiableAt.hasDerivAt
      rw [h.deriv]
      simp
  have hvol : 0 ≤ (volume (ball (0 : ℂ) 1)).toReal := ENNReal.toReal_nonneg
  have hT : ∀ w ∈ closedBall (0 : ℂ) 1, ‖b w j‖ ≤ |T| := fun w hw =>
    ((norm_le_pi_norm (b w) j).trans (hb.2.1 w hw)).trans (le_abs_self T)
  refine ⟨⟨hV, fun z hz => ?_, ?_⟩, ?_⟩
  · rw [norm_smul]
    have hLt : ‖z‖ ≤ 1 := by simpa using hz
    have := hT z hz
    nlinarith [norm_nonneg z, norm_nonneg (b z j), abs_nonneg T, sq_nonneg T]
  · have hPoint4 : ∀ w ∈ ball (0 : ℂ) 1,
        ‖deriv (fun z => z • b z j) w‖ ^ 2 ≤ 2 * T ^ 2 + 2 * ‖deriv b w‖ ^ 2 := fun w hw => by
      have hw' := ball_subset_closedBall hw
      have hDerivative : deriv (fun z => b z j) w = deriv b w j :=
        (congrFun (deriv_pi fun i => (analyticAt_pi_iff.1 (hb.1 w hw') i).differentiableAt) j).symm
      have hw1 : ‖w‖ ≤ 1 := by simpa using hw'
      have h1 : ‖deriv (fun z => z • b z j) w‖ ≤ |T| + ‖deriv b w‖ := by
        rw [hd w hw', hDerivative]
        calc ‖w • deriv b w j + b w j‖ ≤ ‖w‖ * ‖deriv b w j‖ + ‖b w j‖ := by
              rw [← norm_smul]; exact norm_add_le _ _
          _ ≤ 1 * ‖deriv b w‖ + |T| := by
              gcongr
              · exact norm_le_pi_norm _ j
              · exact hT w hw'
          _ = |T| + ‖deriv b w‖ := by ring
      have h2 : |T| ^ 2 = T ^ 2 := sq_abs T
      nlinarith [norm_nonneg (deriv (fun z => z • b z j) w), norm_nonneg (deriv b w), abs_nonneg T,
        sq_nonneg (|T| - ‖deriv b w‖)]
    have hi1 : IntegrableOn (fun w => ‖deriv (fun z => z • b z j) w‖ ^ 2) (ball (0 : ℂ) 1) :=
      ((hV.deriv.continuousOn.norm.pow 2).integrableOn_compact (isCompact_closedBall 0 1)).mono_set
        ball_subset_closedBall
    have hDivUpper : IntegrableOn (fun w => ‖deriv b w‖ ^ 2) (ball (0 : ℂ) 1) :=
      ((hb.1.deriv.continuousOn.norm.pow 2).integrableOn_compact (isCompact_closedBall 0 1)).mono_set
        ball_subset_closedBall
    have hc : IntegrableOn (fun _ : ℂ => 2 * T ^ 2) (ball (0 : ℂ) 1) := integrableOn_const measure_ball_lt_top.ne
    have hmono := setIntegral_mono_on hi1 (hc.add (hDivUpper.const_mul 2)) measurableSet_ball hPoint4
    simp only [Pi.add_apply] at hmono
    rw [integral_add hc (hDivUpper.const_mul 2), setIntegral_const,
      integral_const_mul] at hmono
    have hNormProd : volume.real (ball (0 : ℂ) 1) = (volume (ball (0 : ℂ) 1)).toReal := rfl
    rw [hNormProd, smul_eq_mul] at hmono
    have := hb.2.2
    nlinarith [le_abs_self T, abs_nonneg T]
  · rw [hd 0 (by simp)]
    simp

theorem variation_slice_spec {C : Cone N n} {ρ T : ℝ} {X V : ℂ → ComplexVec N} {Y : ℂ → ℂ → ComplexVec N}
    (hY : C.IsRegularFamily ρ T X V Y) {t : ℂ} (ht : t ∈ ball (0 : ℂ) ρ) :
    AnalyticOnNhd ℂ (Y t) (closedBall 0 1) ∧ (∀ z ∈ closedBall (0 : ℂ) 1, Y t z ∈ C.periodPoints2) ∧ Y t 0 = X 0 ∧
      deriv (Y t) 0 = deriv X 0 + t • deriv V 0 := by
  obtain ⟨h1, W, R, -, hR⟩ := hY
  refine ⟨fun z hz => ?_, fun z hz => (h1 t ht z hz).2, (hR t ht).2.2.1, (hR t ht).2.2.2⟩
  have := (h1 t ht z hz).1.comp (analyticAt_const.prod analyticAt_id : AnalyticAt ℂ (fun w : ℂ => (t, w)) z)
  exact this

theorem disc_rescaling_invariants (hWeightNorm2 : FormRepresentationInput) (hGram9 : GramExistenceAndDeterminantChange) (C : MetricCone3 N n) {δ : ℝ} {φ : ComplexVec N → ℝ}
    (hφ : isScaleInvariantSmooth φ) {Y : ℂ → ComplexVec N} {e : ℂ → ℂ} (hY : AnalyticOnNhd ℂ Y (closedBall 0 1))
    (he : AnalyticOnNhd ℂ e (closedBall 0 1)) (he0 : ∀ z ∈ closedBall (0 : ℂ) 1, e z ≠ 0)
    (hYPeriod : ∀ z ∈ closedBall (0 : ℂ) 1, Y z ∈ C.periodPoints2) :
    (∀ x, (∃ c : ℂ, Y 0 = c • x) → C.IsAdmissibleDisc x (fun z => e z • Y z)) ∧
    C.weightedGreenEnergy δ φ (fun z => e z • Y z) = C.weightedGreenEnergy δ φ Y ∧
    projectiveMetricSq (e 0 • Y 0) (deriv (fun z => e z • Y z) 0) = projectiveMetricSq (Y 0) (deriv Y 0) := by
  have hDataZ : AnalyticOnNhd ℂ (fun z => e z • Y z) (closedBall 0 1) := he.smul hY
  have hZC : ∀ z ∈ closedBall (0 : ℂ) 1, e z • Y z ∈ C.periodPoints2 := fun z hz =>
    ⟨smul_ne_zero (he0 z hz) (hYPeriod z hz).1, fun j => eval_smul_eq_zero (C.homogeneous j) ((hYPeriod z hz).2 j) _⟩
  have hd : ∀ z ∈ closedBall (0 : ℂ) 1,
      deriv (fun z => e z • Y z) z = e z • deriv Y z + deriv e z • Y z := fun z hz =>
    deriv_smul (he z hz).differentiableAt (hY z hz).differentiableAt
  have h0 : (0 : ℂ) ∈ closedBall (0 : ℂ) 1 := by simp
  refine ⟨fun x ⟨c, hc⟩ => ⟨⟨fun z hz => (hDataZ z (ball_subset_closedBall hz)).differentiableAt.differentiableWithinAt,
      fun z hz => hZC z (ball_subset_closedBall hz)⟩, ⟨e 0 * c, by simp [hc, mul_smul]⟩, ?_⟩, ?_, ?_⟩
  · have hcont : ContinuousOn (fun z => normSq2 (deriv (fun z => e z • Y z) z) / normSq2 (e z • Y z)) (closedBall 0 1) :=
      (continuous_normSq5.comp_continuousOn hDataZ.deriv.continuousOn).div
        (continuous_normSq5.comp_continuousOn hDataZ.continuousOn) fun z hz => (normSq_pos11 (hZC z hz).1).ne'
    exact (hcont.integrableOn_compact (isCompact_closedBall 0 1)).mono_set ball_subset_closedBall
  · obtain ⟨b, hb⟩ := (hWeightNorm2 N n C δ φ hφ).2.1
    unfold MetricCone3.weightedGreenEnergy
    refine setIntegral_congr_fun measurableSet_ball fun z hz => ?_
    have hz' := ball_subset_closedBall hz
    simp only
    rw [hd z hz', ((hb (Y z) (hYPeriod z hz')).2 (deriv Y z)).2.2 (e z) (deriv e z) (he0 z hz')]
  · rw [hd 0 h0]
    exact (((hGram9 N 0).2 (Y 0) (hYPeriod 0 h0).1).2 (deriv Y 0)).2.2.2 (e 0) (deriv e 0) (he0 0 h0)

end ArithmeticCore.Hyperbolic2.AnalyticConeDiscBoundsAndVariations
