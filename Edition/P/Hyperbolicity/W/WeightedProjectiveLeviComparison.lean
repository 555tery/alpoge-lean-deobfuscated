/- Reading edition
Combines interior domination and boundary equality with the assumed disk identities to
bound the sum of integrated projective Levi forms by a weighted loss integral.
-/

import P.Hyperbolicity.A.AnalyticImplicationsForPeriodWeights
import P.Hyperbolicity.P.PolynomialFrameWeightRestriction
import P.Hyperbolicity.P.ProjectiveLossWeightDefinition
import P.Hyperbolicity.N.NormalizedPolynomialWeightRegularity
import P.Hyperbolicity.L.LeviFormIntegralComparison

noncomputable section

open MeasureTheory Metric Set Filter Topology Complex
open scoped ContDiff ComplexOrder

namespace ArithmeticCore.Hyperbolic2.WeightedLeviComparison

open FrameWeightRestriction LossWeightDefinitions PolynomialWeightRegularity

variable {N n R : ℕ} {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]

private theorem contDiff_normSq10 {k : ℕ} : ContDiff ℝ 2 (normSq2 : ComplexVec k → ℝ) := by
  unfold normSq2
  exact ContDiff.sum fun i _ => (contDiff_norm_sq ℝ).comp (contDiff_apply ℝ ℂ i)

private theorem normSq_pos16 {y : ComplexVec N} (hy : y ≠ 0) : 0 < normSq2 y := by
  obtain ⟨i, hi⟩ := Function.ne_iff.mp hy
  exact lt_of_lt_of_le (pow_pos (norm_pos_iff.mpr hi) 2)
    (Finset.single_le_sum (f := fun j => ‖y j‖ ^ 2) (fun j _ => sq_nonneg _) (Finset.mem_univ i))

private theorem contDiffAt_star4 {f : E → ℂ} {x : E} (hf : ContDiffAt ℝ 2 f x) :
    ContDiffAt ℝ 2 (fun y => star (f y)) x :=
  conjCLE.contDiff.contDiffAt.comp x hf

private theorem contDiffAt_mvPolynomial_eval {m : ℕ} (p : MvPolynomial (Fin m) ℂ) {f : E → Fin m → ℂ} {x : E}
    (hf : ContDiffAt ℝ 2 f x) : ContDiffAt ℝ 2 (fun y => MvPolynomial.eval (f y) p) x := by
  induction p using MvPolynomial.induction_on with
  | C a => simpa using contDiffAt_const
  | add p q hp hq => simpa using hp.add hq
  | mul_X p i hp => simpa using hp.mul (contDiffAt_pi.1 hf i)

private theorem contDiffAt_dotProduct {k : ℕ} {f g : E → ComplexVec k} {x : E} (hf : ContDiffAt ℝ 2 f x)
    (hg : ContDiffAt ℝ 2 g x) : ContDiffAt ℝ 2 (fun y => f y ⬝ᵥ g y) x := by
  unfold dotProduct
  exact ContDiffAt.sum fun i _ => (contDiffAt_pi.1 hf i).mul (contDiffAt_pi.1 hg i)

private theorem contDiffAt_hermForm3 {k : ℕ} {M : E → Matrix (Fin k) (Fin k) ℂ} {v : E → ComplexVec k} {x : E}
    (hM : ∀ i j, ContDiffAt ℝ 2 (fun y => M y i j) x) (hWitness : ContDiffAt ℝ 2 v x) :
    ContDiffAt ℝ 2 (fun y => realQuadraticForm (M y) (v y)) x := by
  unfold realQuadraticForm
  have hs : ContDiffAt ℝ 2 (fun y => star (v y)) x := contDiffAt_pi.2 fun i => contDiffAt_star4 (contDiffAt_pi.1 hWitness i)
  have hm : ContDiffAt ℝ 2 (fun y => (M y).mulVec (v y)) x := by
    refine contDiffAt_pi.2 fun i => ?_
    simp only [Matrix.mulVec, dotProduct]
    exact ContDiffAt.sum fun j _ => (hM i j).mul (contDiffAt_pi.1 hWitness j)
  exact reCLM.contDiff.contDiffAt.comp x (contDiffAt_dotProduct hs hm)

private theorem contDiffAt_curvatureDensity2 (σ : Fin R → Fin N → MvPolynomial (Fin N) ℂ)
    (c : Fin R → Fin R → MvPolynomial (Fin N × Fin N) ℂ) {y : ComplexVec N} (hy : y ≠ 0) :
    ContDiffAt ℝ 2 (curvatureDensity σ c) y := by
  have hc : ContDiffAt ℝ 2 (fun y : ComplexVec N => fun i j => normalizedWeightMatrix c y i j) y :=
    ((contDiffOn_weight_matrix c).contDiffAt (isOpen_compl_singleton.mem_nhds hy)).of_le (by simp)
  have hContDiff2 : ∀ i j, ContDiffAt ℝ 2 (fun y => normalizedWeightMatrix c y i j) y := fun i j =>
    contDiffAt_pi.1 (contDiffAt_pi.1 hc i) j
  have hn : ContDiffAt ℝ 2 (fun y : ComplexVec N => (normSq2 y : ℂ)) y := ofRealCLM.contDiff.contDiffAt.comp y contDiff_normSq10.contDiffAt
  have hProj : ∀ l, ContDiffAt ℝ 2 (fun y : ComplexVec N => tangentProjection y l) y := by
    intro l
    unfold tangentProjection
    refine contDiffAt_pi.2 fun k => contDiffAt_const.sub ?_
    simp only [div_eq_mul_inv]
    refine (((contDiff_apply ℝ ℂ l).contDiffAt).mul (contDiffAt_star4 (contDiff_apply ℝ ℂ k).contDiffAt)).mul (hn.inv ?_)
    exact_mod_cast (normSq_pos16 hy).ne'
  unfold curvatureDensity
  refine ContDiffAt.div (ContDiffAt.sum fun l _ => contDiffAt_hermForm3 hContDiff2 ?_) contDiff_normSq10.contDiffAt (normSq_pos16 hy).ne'
  exact contDiffAt_pi.2 fun i => contDiffAt_dotProduct (hProj l)
    (contDiffAt_pi.2 fun k => contDiffAt_mvPolynomial_eval _ contDiffAt_id)

private theorem contDiffAt_fubiniStudy2 {f g : E → ComplexVec N} {x : E} (hf : ContDiffAt ℝ 2 f x) (hg : ContDiffAt ℝ 2 g x)
    (hNonzero : f x ≠ 0) : ContDiffAt ℝ 2 (fun y => projectiveMetricSq (f y) (g y)) x := by
  unfold projectiveMetricSq
  have hs : ContDiffAt ℝ 2 (fun y => star (f y)) x := contDiffAt_pi.2 fun i => contDiffAt_star4 (contDiffAt_pi.1 hf i)
  exact ContDiffAt.div (((contDiff_normSq10.contDiffAt.comp x hf).mul (contDiff_normSq10.contDiffAt.comp x hg)).sub
      ((contDiff_norm_sq ℝ).contDiffAt.comp x (contDiffAt_dotProduct hs hg)))
    ((contDiff_normSq10.contDiffAt.comp x hf).pow 2) (pow_ne_zero 2 (normSq_pos16 hNonzero).ne')

private theorem fubiniStudy_smul2 (y V : ComplexVec N) (a : ℂ) : projectiveMetricSq y (a • V) = ‖a‖ ^ 2 * projectiveMetricSq y V := by
  unfold projectiveMetricSq normSq2
  simp only [Pi.smul_apply, smul_eq_mul, norm_mul, mul_pow, dotProduct_smul, ← Finset.mul_sum]
  ring

private theorem leviForm_finset_sum2 {ι : Type} (s : Finset ι) {f : ι → ℂ → ℝ} {z : ℂ}
    (hf : ∀ i ∈ s, ContDiffAt ℝ 2 (f i) z) : leviForm2 (fun t => ∑ i ∈ s, f i t) z 1 = ∑ i ∈ s, leviForm2 (f i) z 1 := by
  have hRealization : fderiv ℝ (fun t => ∑ i ∈ s, f i t) =ᶠ[𝓝 z] fun t => ∑ i ∈ s, fderiv ℝ (f i) t := by
    have h : ∀ᶠ t in 𝓝 z, ∀ i ∈ s, ContDiffAt ℝ 2 (f i) t :=
      (eventually_all_finset s).2 fun i hi => (hf i hi).eventually (by simp)
    filter_upwards [h] with t ht
    exact fderiv_fun_sum fun i hi => (ht i hi).differentiableAt (by norm_num)
  have hd : ∀ i ∈ s, DifferentiableAt ℝ (fderiv ℝ (f i)) z := fun i hi =>
    ((hf i hi).fderiv_right (m := 1) (by norm_num)).differentiableAt (by norm_num)
  unfold leviForm2
  rw [hRealization.fderiv_eq, fderiv_fun_sum hd]
  simp only [FunLike.coe_sum, Finset.sum_apply]
  rw [← Finset.sum_add_distrib, Finset.sum_div]

private theorem integrableOn_leviForm2 {u : ℂ → ℝ} (hu : ∀ z ∈ closedBall (0 : ℂ) 1, ContDiffAt ℝ 2 u z) :
    IntegrableOn (fun z => leviForm2 u z 1) (ball (0 : ℂ) 1) := by
  refine (ContinuousOn.integrableOn_compact (isCompact_closedBall 0 1) ?_).mono_set ball_subset_closedBall
  intro z hz
  have h2 : ContinuousAt (fderiv ℝ (fderiv ℝ u)) z :=
    (((hu z hz).fderiv_right (m := 1) (by norm_num)).fderiv_right (m := 0) (by norm_num)).continuousAt
  have : ContinuousAt (fun x => leviForm2 u x 1) z := by
    unfold leviForm2
    exact (((h2.clm_apply continuousAt_const).clm_apply continuousAt_const).add
      ((h2.clm_apply continuousAt_const).clm_apply continuousAt_const)).div_const 4
  exact this.continuousWithinAt

theorem integral_fubiniStudy_le_integral_leviForm (hG : diskGreenFormulas) {C : Cone N n} {T : ℝ}
    {σ : Fin R → Fin N → MvPolynomial (Fin N) ℂ} (c : Fin R → Fin R → MvPolynomial (Fin N × Fin N) ℂ)
    {X : ℂ → ComplexVec N} {B : ℂ → Fin n → ComplexVec N} {L : ℂ → Fin (n + 1) → ComplexVec N} (hX : C.IsBoundedDualFrame T X B L)
    {U : ℂ → Fin n → Fin n → ℂ} (hU : AnalyticOnNhd ℂ U (closedBall 0 1)) {β : ℕ}
    (hPointBound13 : ∀ z ∈ ball (0 : ℂ) 1, normSq2 (X z) ^ β * curvatureDensity σ c (X z) ≤ ∑ j, projectiveMetricSq (X z) (transformedFrame U B z j))
    (hon : ∀ z ∈ sphere (0 : ℂ) 1, normSq2 (X z) ^ β * curvatureDensity σ c (X z) = ∑ j, projectiveMetricSq (X z) (transformedFrame U B z j)) :
    ∑ j, ∫ z in ball (0 : ℂ) 1, leviForm2 (fun t => projectiveMetricSq (X t) (t • transformedFrame U B t j)) z 1 ≤
      ∫ z in ball (0 : ℂ) 1, leviForm2 (fun t => ‖t‖ ^ 2 * (normSq2 (X t) ^ β * curvatureDensity σ c (X t))) z 1 := by
  have hXNeZero : ∀ z ∈ closedBall (0 : ℂ) 1, X z ≠ 0 := fun z hz => (hX.1 z hz).1.1.1
  have hdStep : ∀ z ∈ closedBall (0 : ℂ) 1, ContDiffAt ℝ 2 X z := fun z hz =>
    ((hX.2.1.1 z hz).contDiffAt).restrict_scalars ℝ
  have hBSmooth : ∀ z ∈ closedBall (0 : ℂ) 1, ContDiffAt ℝ 2 B z := fun z hz =>
    ((hX.2.2.1.1 z hz).contDiffAt).restrict_scalars ℝ
  have hUAux3 : ∀ z ∈ closedBall (0 : ℂ) 1, ContDiffAt ℝ 2 U z := fun z hz => ((hU z hz).contDiffAt).restrict_scalars ℝ
  have hSmulSmooth : ∀ j, ∀ z ∈ closedBall (0 : ℂ) 1, ContDiffAt ℝ 2 (fun t => t • transformedFrame U B t j) z := by
    intro j z hz
    refine contDiffAt_id.smul ?_
    unfold transformedFrame
    exact ContDiffAt.sum fun a _ =>
      (contDiffAt_pi.1 (contDiffAt_pi.1 (hUAux3 z hz) j) a).smul (contDiffAt_pi.1 (hBSmooth z hz) a)
  have hF : ∀ j, ∀ z ∈ closedBall (0 : ℂ) 1, ContDiffAt ℝ 2 (fun t => projectiveMetricSq (X t) (t • transformedFrame U B t j)) z :=
    fun j z hz => contDiffAt_fubiniStudy2 (hdStep z hz) (hSmulSmooth j z hz) (hXNeZero z hz)
  have hsum : ∀ z ∈ ball (0 : ℂ) 1, leviForm2 (fun t => ∑ j, projectiveMetricSq (X t) (t • transformedFrame U B t j)) z 1 =
      ∑ j, leviForm2 (fun t => projectiveMetricSq (X t) (t • transformedFrame U B t j)) z 1 := fun z hz =>
    leviForm_finset_sum2 Finset.univ fun j _ => hF j z (ball_subset_closedBall hz)
  rw [← integral_finsetSum _ fun j _ => integrableOn_leviForm2 (hF j),
    ← setIntegral_congr_fun measurableSet_ball hsum]
  refine LeviIntegralComparison.integral_leviForm_le_of_boundary_eq hG (fun z hz => ContDiffAt.sum fun j _ => hF j z hz) (fun z hz => ?_)
    (fun z hz => ?_) (fun z hz => ?_)
  · exact (contDiff_norm_sq ℝ).contDiffAt.mul (((contDiff_normSq10.contDiffAt.comp z (hdStep z hz)).pow β).mul
      ((contDiffAt_curvatureDensity2 σ c (hXNeZero z hz)).comp z (hdStep z hz)))
  · simp only [fubiniStudy_smul2, ← Finset.mul_sum]
    exact mul_le_mul_of_nonneg_left (hPointBound13 z hz) (sq_nonneg _)
  · simp only [fubiniStudy_smul2, ← hon z hz, mem_sphere_zero_iff_norm.1 hz, one_pow, one_mul]

end ArithmeticCore.Hyperbolic2.WeightedLeviComparison
