/- Reading edition
Proves invariance of weighted disc energy under nonvanishing analytic rescaling, compares
nonnegative perturbations with zero, and bounds the central logarithmic Gram expression
using boundary data.
-/

import P.Hyperbolicity.P.ProofStepInterfaceProps
import P.Hyperbolicity.A.AnalyticConeDiscBoundsAndVariations
import P.Hyperbolicity.G.GreenEnergyComparisonOnDisc

noncomputable section

open MeasureTheory Metric Set Filter Topology Complex
open scoped ContDiff ComplexOrder

namespace ArithmeticCore.Hyperbolic2.Log2.DiscEnergyEstimates

open ArithmeticCore.Hyperbolic2 ArithmeticCore.Hyperbolic2.AnalyticConeDiscBoundsAndVariations

variable {N n : ℕ}

private lemma eval_smul_of_isHomogeneous {p : MvPolynomial (Fin N) ℂ} {d : ℕ} (hp : p.IsHomogeneous d) (a : ℂ)
    (y : ComplexVec N) : MvPolynomial.eval (a • y) p = a ^ d * MvPolynomial.eval y p := by
  rw [MvPolynomial.eval_eq, MvPolynomial.eval_eq, Finset.mul_sum]
  refine Finset.sum_congr rfl fun m hm => ?_
  have hsum : ∑ i ∈ m.support, m i = d := (hp.degree_eq_sum_deg_support hm).symm
  simp only [Pi.smul_apply, smul_eq_mul, mul_pow, Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum, hsum]
  ring

private lemma normSq_smul3 (a : ℂ) (y : ComplexVec N) : normSq2 (a • y) = ‖a‖ ^ 2 * normSq2 y := by
  simp only [normSq2, Pi.smul_apply, smul_eq_mul, norm_mul, mul_pow, Finset.mul_sum]

private lemma gram_smul_each {k : ℕ} (l : Fin k → ℂ) (B : Fin k → ComplexVec N) :
    blockMinGram (fun i => l i • B i) = (∏ i, ‖l i‖ ^ 2) * blockMinGram B := by
  have hM : (Matrix.of fun a b => star (l a • B a) ⬝ᵥ (l b • B b)) =
      Matrix.diagonal (fun a => star (l a)) * (Matrix.of fun a b => star (B a) ⬝ᵥ B b) * Matrix.diagonal l := by
    ext a b
    simp only [Matrix.of_apply, Matrix.mul_diagonal, Matrix.diagonal_mul, star_smul, smul_dotProduct,
      dotProduct_smul, smul_eq_mul]
    ring
  unfold blockMinGram
  rw [hM, Matrix.det_mul, Matrix.det_mul, Matrix.det_diagonal, Matrix.det_diagonal]
  have h : (∏ a, star (l a)) * (Matrix.of fun a b => star (B a) ⬝ᵥ B b).det * ∏ a, l a =
      ((∏ i, ‖l i‖ ^ 2 : ℝ) : ℂ) * (Matrix.of fun a b => star (B a) ⬝ᵥ B b).det := by
    rw [mul_comm _ (∏ a, l a), ← mul_assoc, ← Finset.prod_mul_distrib]
    push_cast
    congr 1
    refine Finset.prod_congr rfl fun i _ => ?_
    rw [Complex.star_def]
    exact Complex.mul_conj' _
  rw [h, Complex.re_ofReal_mul]

theorem mono16 {C : Pair N n} {T T' : ℝ} {X : ℂ → ComplexVec N} {c : ℂ → Fin n → ComplexVec C.R}
    {L : ℂ → Fin (n + 1) → ComplexVec C.P} (h : C.isBoundedDiskWithDualFrame T X c L) (hT : T ≤ T') : C.isBoundedDiskWithDualFrame T' X c L :=
  ⟨h.1, boundedBy_mono h.2.1 hT, boundedBy_mono h.2.2.1 hT, boundedBy_mono h.2.2.2 hT⟩

theorem disc_bound_component {ι E : Type} [Fintype ι] [NormedAddCommGroup E] [NormedSpace ℂ E] [CompleteSpace E]
    {T : ℝ} {b : ℂ → ι → E} (hb : isBoundedAnalyticDisk T b) (i : ι) :
    isBoundedAnalyticDisk T (fun z => b z i) := by
  have hbIntegrable : AnalyticOnNhd ℂ (fun z => b z i) (closedBall 0 1) := fun z hz => analyticAt_pi_iff.1 (hb.1 z hz) i
  refine ⟨hbIntegrable, fun z hz => (norm_le_pi_norm (b z) i).trans (hb.2.1 z hz), ?_⟩
  have hPoint4 : ∀ w ∈ ball (0 : ℂ) 1, ‖deriv (fun z => b z i) w‖ ^ 2 ≤ ‖deriv b w‖ ^ 2 := fun w hw => by
    have hw' := ball_subset_closedBall hw
    have hDerivative : deriv (fun z => b z i) w = deriv b w i :=
      (congrFun (deriv_pi fun i => (analyticAt_pi_iff.1 (hb.1 w hw') i).differentiableAt) i).symm
    rw [hDerivative]
    exact pow_le_pow_left₀ (norm_nonneg _) (norm_le_pi_norm _ i) 2
  have hi1 : IntegrableOn (fun w => ‖deriv (fun z => b z i) w‖ ^ 2) (ball (0 : ℂ) 1) :=
    ((hbIntegrable.deriv.continuousOn.norm.pow 2).integrableOn_compact (isCompact_closedBall 0 1)).mono_set
      ball_subset_closedBall
  have hDivUpper : IntegrableOn (fun w => ‖deriv b w‖ ^ 2) (ball (0 : ℂ) 1) :=
    ((hb.1.deriv.continuousOn.norm.pow 2).integrableOn_compact (isCompact_closedBall 0 1)).mono_set
      ball_subset_closedBall
  exact (setIntegral_mono_on hi1 hDivUpper measurableSet_ball hPoint4).trans hb.2.2

theorem analyticOnNhd_eval_combination {R P : ℕ} (σ : Fin R → Fin P → MvPolynomial (Fin N) ℂ) {s : Set ℂ}
    {X : ℂ → ComplexVec N} {w : ℂ → ComplexVec R} (hX : AnalyticOnNhd ℂ X s) (hw : AnalyticOnNhd ℂ w s) :
    AnalyticOnNhd ℂ (fun z => evalFieldCombination σ (X z) (w z)) s := by
  intro z hz
  refine analyticAt_pi_iff.2 fun l => ?_
  simp only [evalFieldCombination]
  refine Finset.analyticAt_fun_sum _ fun i _ => ?_
  have hp := AnalyticAt.aeval_mvPolynomial (𝕜 := ℂ) (A := ℂ) (B := ℂ) (f := X) (z := z)
    (fun j => analyticAt_pi_iff.1 (hX z hz) j) (σ i l)
  exact (analyticAt_pi_iff.1 (hw z hz) i).mul (by simpa only [MvPolynomial.aeval_eq_eval] using hp)

theorem deriv_id_smul_at_zero {w : ℂ → ComplexVec N} (hw : DifferentiableAt ℂ w 0) :
    deriv (fun z => z • w z) 0 = w 0 := by
  have h : HasDerivAt (fun z => z • w z) ((0 : ℂ) • deriv w 0 + (1 : ℂ) • w 0) 0 :=
    (hasDerivAt_id' 0).smul hw.hasDerivAt
  rw [h.deriv, zero_smul, one_smul, zero_add]

theorem pair_point_condition_smul {C : Pair N n} {x : ComplexVec N} {v : ℝ} (h : C.SlopeInequality2 x v) {a : ℂ} (ha : a ≠ 0) :
    C.SlopeInequality2 (a • x) v := by
  intro c
  obtain ⟨hf, hWitness, hSpan2⟩ := C.degrees
  set d : Fin n → ComplexVec C.R := fun j => a ^ C.e • c j with hd
  have hLin2 : ∀ {R P : ℕ} (σ : Fin R → Fin P → MvPolynomial (Fin N) ℂ) (y : ComplexVec N) (w : ComplexVec R) (t : ℂ),
      evalFieldCombination σ y (t • w) = t • evalFieldCombination σ y w := by
    intro R P σ y w t
    funext l
    simp only [evalFieldCombination, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ => by ring
  have hField : ∀ w : ComplexVec C.R, evalFieldCombination C.field (a • x) w = a ^ C.e • evalFieldCombination C.field x w := by
    intro w
    funext l
    simp only [evalFieldCombination, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [eval_smul_of_isHomogeneous (hf i l)]
    ring
  have hVal2 : ∀ w : ComplexVec C.R, evalFieldCombination C.value (a • x) w = a ^ (C.e + C.k) • evalFieldCombination C.value x w := by
    intro w
    funext l
    simp only [evalFieldCombination, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [eval_smul_of_isHomogeneous (hWitness i l)]
    ring
  have hV : C.valueFrame (a • x) c =
      fun i => (Fin.cons (a ^ (C.k + 1)) (fun _ => a ^ C.k) : Fin (n + 1) → ℂ) i • C.valueFrame x d i := by
    funext i
    refine Fin.cases ?_ (fun j => ?_) i
    · funext l
      simp only [Pair.valueFrame, Fin.cons_zero, Pi.smul_apply, smul_eq_mul]
      exact eval_smul_of_isHomogeneous (hSpan2 l) a x
    · simp only [Pair.valueFrame, Fin.cons_succ, hVal2, hd, hLin2, smul_smul, pow_add]
      ring_nf
  have hF : (Fin.cons (a • x) (fun j => evalFieldCombination C.field (a • x) (c j)) : Fin (n + 1) → ComplexVec N) =
      fun i => (Fin.cons a (fun _ => 1) : Fin (n + 1) → ℂ) i •
        (Fin.cons x (fun j => evalFieldCombination C.field x (d j)) : Fin (n + 1) → ComplexVec N) i := by
    funext i
    refine Fin.cases ?_ (fun j => ?_) i
    · simp
    · simp [hField, hd, hLin2]
  rw [hV, gram_smul_each, hF, gram_smul_each, normSq_smul3]
  simp only [Fin.prod_univ_succ, Fin.cons_zero, Fin.cons_succ, norm_one, one_pow, Finset.prod_const_one,
    Finset.prod_const, Finset.card_univ, Fintype.card_fin, norm_pow, mul_one]
  have h1 := h d
  have hP : 0 ≤ (‖a‖ ^ (C.k + 1)) ^ 2 * ((‖a‖ ^ C.k) ^ 2) ^ n := by positivity
  calc (‖a‖ ^ (C.k + 1)) ^ 2 * ((‖a‖ ^ C.k) ^ 2) ^ n * blockMinGram (C.valueFrame x d)
      ≤ (‖a‖ ^ (C.k + 1)) ^ 2 * ((‖a‖ ^ C.k) ^ 2) ^ n * (Real.exp v * normSq2 x ^ ((n + 1) * C.k) *
          blockMinGram (Fin.cons x fun j => evalFieldCombination C.field x (d j) : Fin (n + 1) → ComplexVec N)) :=
        mul_le_mul_of_nonneg_left h1 hP
    _ = _ := by ring

private lemma continuous_normSq2 : Continuous (normSq2 : ComplexVec N → ℝ) := by
  unfold normSq2
  exact continuous_finsetSum _ fun i _ => ((continuous_apply i).norm).pow 2

private lemma normSq_pos6 {y : ComplexVec N} (hy : y ≠ 0) : 0 < normSq2 y := by
  obtain ⟨i, hi⟩ := Function.ne_iff.1 hy
  exact lt_of_lt_of_le (pow_pos (norm_pos_iff.2 hi) 2)
    (Finset.single_le_sum (f := fun j => ‖y j‖ ^ 2) (fun j _ => sq_nonneg ‖y j‖) (Finset.mem_univ i))

private lemma hermForm_smul2 {k : ℕ} (H : Matrix (Fin k) (Fin k) ℂ) (c : ℂ) (V : ComplexVec k) :
    realQuadraticForm H (c • V) = ‖c‖ ^ 2 * realQuadraticForm H V := by
  unfold realQuadraticForm
  rw [star_smul, Matrix.mulVec_smul, dotProduct_smul, smul_dotProduct, smul_eq_mul, smul_eq_mul, ← mul_assoc]
  have : c * star c = ((‖c‖ ^ 2 : ℝ) : ℂ) := by
    rw [show star c = (starRingEnd ℂ) c from rfl, RCLike.mul_conj]; push_cast; rfl
  rw [this, Complex.re_ofReal_mul]

private lemma continuous_matrix_quadratic_form {k : ℕ} :
    Continuous fun p : (Fin k → Fin k → ℂ) × ComplexVec k => realQuadraticForm (Matrix.of p.1) p.2 := by
  unfold realQuadraticForm
  refine Complex.continuous_re.comp ?_
  refine Continuous.dotProduct (by fun_prop) ?_
  exact Continuous.matrix_mulVec (by exact continuous_fst) continuous_snd

private lemma tripleForm_sub_zero (C : MetricCone3 N n) (δ : ℝ) (φ : ComplexVec N → ℝ) (y V : ComplexVec N) :
    C.tripleForm δ φ y V - C.tripleForm 0 φ y V = δ * (realQuadraticForm (Matrix.of (C.centeredComb y)) V + projectiveMetricSq y V) := by
  unfold MetricCone3.tripleForm
  ring

private lemma continuousOn_tripleForm_deriv (hWeightNorm2 : FormRepresentationInput) (C : MetricCone3 N n) (δ : ℝ) {φ : ComplexVec N → ℝ}
    (hφ : isScaleInvariantSmooth φ) {X : ℂ → ComplexVec N} (hX : AnalyticOnNhd ℂ X (closedBall 0 1))
    (hXC : ∀ z ∈ closedBall (0 : ℂ) 1, X z ∈ C.periodPoints2) :
    ContinuousOn (fun z => C.tripleForm δ φ (X z) (deriv X z)) (closedBall 0 1) := by
  obtain ⟨H, hHCont, hHeightEq3⟩ := (hWeightNorm2 N n C δ φ hφ).1
  have hcomp : ContinuousOn (fun z => H (X z)) (closedBall 0 1) := hHCont.comp hX.continuousOn hXC
  refine (continuous_matrix_quadratic_form.comp_continuousOn (hcomp.prodMk hX.deriv.continuousOn)).congr fun z hz => ?_
  exact ((hHeightEq3 (X z) (hXC z hz)).2 (deriv X z))

private lemma integrableOn_log_weighted_tripleForm (hWeightNorm2 : FormRepresentationInput) (hSecondary : diskGreenFormulas) (C : MetricCone3 N n) (δ : ℝ)
    {φ : ComplexVec N → ℝ} (hφ : isScaleInvariantSmooth φ) {X : ℂ → ComplexVec N} (hX : AnalyticOnNhd ℂ X (closedBall 0 1))
    (hXC : ∀ z ∈ closedBall (0 : ℂ) 1, X z ∈ C.periodPoints2) :
    IntegrableOn (fun z => 2 / Real.pi * (-Real.log ‖z‖) * C.tripleForm δ φ (X z) (deriv X z)) (ball 0 1) := by
  have hc := continuousOn_tripleForm_deriv hWeightNorm2 C δ hφ hX hXC
  obtain ⟨M, hM⟩ := (isCompact_closedBall (0 : ℂ) 1).exists_bound_of_continuousOn hc
  refine (GreenEnergyComparison.integrableOn_neg_log_ball hSecondary).mul_bdd
    ((hc.mono ball_subset_closedBall).aestronglyMeasurable measurableSet_ball) (c := M) ?_
  exact (ae_restrict_iff' measurableSet_ball).2 (ae_of_all _ fun z hz => hM z (ball_subset_closedBall hz))

theorem disc_rescaling_invariants (hWeightNorm2 : FormRepresentationInput) (hGram9 : GramExistenceAndDeterminantChange) (idempotence2 : ConeGeometry3) (pairLaws : PairFrameProperties) (C : MetricCone3 N n)
    {δ : ℝ} {φ : ComplexVec N → ℝ} (hφ : isScaleInvariantSmooth φ) {Y : ℂ → ComplexVec N} {e : ℂ → ℂ}
    (hY : AnalyticOnNhd ℂ Y (closedBall 0 1)) (he : AnalyticOnNhd ℂ e (closedBall 0 1))
    (he0 : ∀ z ∈ closedBall (0 : ℂ) 1, e z ≠ 0) (hYPeriod : ∀ z ∈ closedBall (0 : ℂ) 1, Y z ∈ C.periodPoints2)
    (hYMem28 : ∀ z ∈ ball (0 : ℂ) 1, Y z ∈ C.openLocus) :
    (∀ x, (∃ c : ℂ, Y 0 = c • x) → C.IsAdmissibleDisc x (fun z => e z • Y z)) ∧
    C.weightedGreenEnergy δ φ (fun z => e z • Y z) = C.weightedGreenEnergy δ φ Y ∧
    projectiveMetricSq (e 0 • Y 0) (deriv (fun z => e z • Y z) 0) = projectiveMetricSq (Y 0) (deriv Y 0) := by
  have hDataZ : AnalyticOnNhd ℂ (fun z => e z • Y z) (closedBall 0 1) := he.smul hY
  have hZC : ∀ z ∈ closedBall (0 : ℂ) 1, e z • Y z ∈ C.periodPoints2 := fun z hz =>
    (((idempotence2 N n C.toCone).2.2 (Y z) (hYPeriod z hz)).1 (e z) (he0 z hz)).1
  have hZInv : ∀ z ∈ ball (0 : ℂ) 1, e z • Y z ∈ C.openLocus := fun z hz =>
    ((pairLaws N n C.toPair (Y z) (hYPeriod z (ball_subset_closedBall hz))).2.2.1 (hYMem28 z hz)).1 (e z)
      (he0 z (ball_subset_closedBall hz))
  have hd : ∀ z ∈ closedBall (0 : ℂ) 1,
      deriv (fun z => e z • Y z) z = e z • deriv Y z + deriv e z • Y z := fun z hz =>
    deriv_smul (he z hz).differentiableAt (hY z hz).differentiableAt
  have h0 : (0 : ℂ) ∈ closedBall (0 : ℂ) 1 := by simp
  refine ⟨fun x ⟨c, hc⟩ => ⟨⟨fun z hz => (hDataZ z (ball_subset_closedBall hz)).differentiableAt.differentiableWithinAt,
      hZInv⟩, ⟨e 0 * c, by simp [hc, mul_smul]⟩, ?_⟩, ?_, ?_⟩
  · have hcont : ContinuousOn (fun z => normSq2 (deriv (fun z => e z • Y z) z) / normSq2 (e z • Y z)) (closedBall 0 1) :=
      (continuous_normSq2.comp_continuousOn hDataZ.deriv.continuousOn).div
        (continuous_normSq2.comp_continuousOn hDataZ.continuousOn) fun z hz => (normSq_pos6 (hZC z hz).1).ne'
    exact (hcont.integrableOn_compact (isCompact_closedBall 0 1)).mono_set ball_subset_closedBall
  · obtain ⟨b, hb⟩ := (hWeightNorm2 N n C δ φ hφ).2.1
    unfold MetricCone3.weightedGreenEnergy
    refine setIntegral_congr_fun measurableSet_ball fun z hz => ?_
    have hz' := ball_subset_closedBall hz
    simp only
    rw [hd z hz', ((hb (Y z) (hYPeriod z hz')).2 (deriv Y z)).2.2 (e z) (deriv e z) (he0 z hz')]
  · rw [hd 0 h0]
    exact (((hGram9 N 0).2 (Y 0) (hYPeriod 0 h0).1).2 (deriv Y 0)).2.2.2 (e 0) (deriv e 0) (he0 0 h0)

theorem sum_circleAverage_tripleForm_le (hWeightNorm2 : FormRepresentationInput) (C : MetricCone3 N n) {δ : ℝ} {φ : ComplexVec N → ℝ}
    (hφ : isScaleInvariantSmooth φ) {X : ℂ → ComplexVec N} {b : ℂ → Fin n → ComplexVec N}
    (hX : AnalyticOnNhd ℂ X (closedBall 0 1)) (hb : AnalyticOnNhd ℂ b (closedBall 0 1))
    (hXC : ∀ z ∈ closedBall (0 : ℂ) 1, X z ∈ C.periodPoints2)
    (hs : ∀ z ∈ sphere (0 : ℂ) 1, ∑ j, C.tripleForm δ φ (X z) (b z j) ≤ n) :
    ∑ j, Real.circleAverage (fun z => C.tripleForm δ φ (X z) (z • b z j)) 0 1 ≤ n := by
  obtain ⟨H, hHCont, hH⟩ := (hWeightNorm2 N n C δ φ hφ).1
  have hSphereSub : sphere (0 : ℂ) 1 ⊆ closedBall 0 1 := sphere_subset_closedBall
  have hcont : ∀ j, ContinuousOn (fun z => C.tripleForm δ φ (X z) (z • b z j)) (sphere (0 : ℂ) 1) := by
    intro j
    have hXCont : ContinuousOn X (closedBall (0 : ℂ) 1) := fun z hz => (hX z hz).continuousAt.continuousWithinAt
    have hbc : ContinuousOn b (closedBall (0 : ℂ) 1) := fun z hz => (hb z hz).continuousAt.continuousWithinAt
    have hHXCont : ContinuousOn (fun z => H (X z)) (closedBall (0 : ℂ) 1) := hHCont.comp hXCont fun z hz => hXC z hz
    have hV : ContinuousOn (fun z : ℂ => z • b z j) (closedBall (0 : ℂ) 1) :=
      continuousOn_id.smul (continuous_apply j |>.comp_continuousOn hbc)
    have hQ := (continuous_matrix_quadratic_form (k := N)).comp_continuousOn (hHXCont.prodMk hV)
    refine (hQ.mono hSphereSub).congr fun z hz => ?_
    rw [(hH (X z) (hXC z (hSphereSub hz))).2]
    rfl
  have hint : ∀ j ∈ (Finset.univ : Finset (Fin n)),
      CircleIntegrable (fun z => C.tripleForm δ φ (X z) (z • b z j)) 0 1 :=
    fun j _ => (hcont j).circleIntegrable zero_le_one
  rw [← Real.circleAverage_fun_sum hint]
  refine Real.circleAverage_mono_on_of_le_circle ?_ fun z hz => ?_
  · exact (continuousOn_finsetSum _ fun j _ => hcont j).circleIntegrable zero_le_one
  · rw [abs_one] at hz
    have hzNorm : ‖z‖ = 1 := by simpa using hz
    have hXz := hXC z (hSphereSub hz)
    calc ∑ j, C.tripleForm δ φ (X z) (z • b z j) = ∑ j, C.tripleForm δ φ (X z) (b z j) := by
          refine Finset.sum_congr rfl fun j _ => ?_
          rw [(hH (X z) hXz).2, (hH (X z) hXz).2, hermForm_smul2, hzNorm, one_pow, one_mul]
      _ ≤ n := hs z hz

theorem disc_energy_zero_le_of_nonneg (hWeightNorm2 : FormRepresentationInput) (hGram9 : GramExistenceAndDeterminantChange) (hSecondary : diskGreenFormulas) (C : MetricCone3 N n)
    {δ : ℝ} (hδ : 0 ≤ δ) {φ : ComplexVec N → ℝ} (hφ : isScaleInvariantSmooth φ) {X : ℂ → ComplexVec N}
    (hX : AnalyticOnNhd ℂ X (closedBall 0 1)) (hXC : ∀ z ∈ closedBall (0 : ℂ) 1, X z ∈ C.periodPoints2) :
    C.weightedGreenEnergy 0 φ X ≤ C.weightedGreenEnergy δ φ X := by
  unfold MetricCone3.weightedGreenEnergy
  refine setIntegral_mono_on (integrableOn_log_weighted_tripleForm hWeightNorm2 hSecondary C 0 hφ hX hXC)
    (integrableOn_log_weighted_tripleForm hWeightNorm2 hSecondary C δ hφ hX hXC) measurableSet_ball fun z hz => ?_
  have hlog : Real.log ‖z‖ ≤ 0 := Real.log_nonpos (norm_nonneg _) (le_of_lt (by simpa using hz))
  have hw : 0 ≤ 2 / Real.pi * (-Real.log ‖z‖) := mul_nonneg (by positivity) (by linarith)
  have hy := hXC z (ball_subset_closedBall hz)
  have hq : 0 ≤ realQuadraticForm (Matrix.of (C.centeredComb (X z))) (deriv X z) :=
    (Complex.nonneg_iff.1 ((C.isGaussUnit.2.1 (X z) hy).1.dotProduct_mulVec_nonneg (deriv X z))).1
  have hf : 0 ≤ projectiveMetricSq (X z) (deriv X z) := (((hGram9 N 0).2 (X z) hy.1).2 (deriv X z)).2.1
  have hd := tripleForm_sub_zero C δ φ (X z) (deriv X z)
  have h2 : C.tripleForm 0 φ (X z) (deriv X z) ≤ C.tripleForm δ φ (X z) (deriv X z) := by
    nlinarith [mul_nonneg hδ (add_nonneg hq hf)]
  exact mul_le_mul_of_nonneg_left h2 hw

theorem center_log_gram_le_weight_add_energy (hWeightNorm2 : FormRepresentationInput) (C : MetricCone3 N n) {φ : ComplexVec N → ℝ} (hφ : isScaleInvariantSmooth φ)
    {X : ℂ → ComplexVec N} {c : ℂ → Fin n → ComplexVec C.R} (hX : AnalyticOnNhd ℂ X (closedBall 0 1))
    (hc : AnalyticOnNhd ℂ c (closedBall 0 1)) (hB : ∀ z ∈ closedBall (0 : ℂ) 1, C.IsPolyBasis (X z) (c z))
    (hS : ∀ z ∈ sphere (0 : ℂ) 1, normSq2 (X z) = 1 ∧ Real.exp (-φ (X z)) ≤ blockMinGram (C.valueFrame (X z) (c z))) :
    -Real.log (blockMinGram (C.valueFrame (X 0) (c 0))) + (n + 1) * (C.k + 1) * Real.log (normSq2 (X 0)) ≤
      φ (X 0) + C.weightedGreenEnergy 0 φ X := by
  have hchar := (hWeightNorm2 N n C 0 φ hφ).2.2.2 X c hX hc hB
  have hP : ∀ z ∈ sphere (0 : ℂ) |1|, 0 ≤ C.weightedLogGramPotential 0 φ (X z) (c z) := by
    intro z hz
    rw [abs_one] at hz
    obtain ⟨h1, h2⟩ := hS z hz
    have hg : 0 < blockMinGram (C.valueFrame (X z) (c z)) := lt_of_lt_of_le (Real.exp_pos _) h2
    have : -φ (X z) ≤ Real.log (blockMinGram (C.valueFrame (X z) (c z))) := (Real.le_log_iff_exp_le hg).2 h2
    simp only [Pair.weightedLogGramPotential, h1, Real.log_one]
    linarith
  have hav := Real.circleAverage_nonneg_of_nonneg hP
  rw [hchar]
  simp only [Pair.weightedLogGramPotential, add_zero, one_mul, sub_zero] at hav ⊢
  linarith

end ArithmeticCore.Hyperbolic2.Log2.DiscEnergyEstimates
