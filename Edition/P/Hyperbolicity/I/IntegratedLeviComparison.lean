/- Reading edition
Combines interior domination and boundary equality to compare integrated Levi forms of
transformed projective terms with the radially weighted loss function.
-/

import P.Hyperbolicity.P.ProofStepInterfaceProps
import P.Hyperbolicity.R.RestrictedFrameMatrices
import P.Hyperbolicity.P.PolynomialFrameWeightRestriction
import P.Hyperbolicity.P.ProjectiveLossWeightDefinition
import P.Hyperbolicity.N.NormalizedPolynomialWeightRegularity
import P.Hyperbolicity.L.LeviFormIntegralComparison

noncomputable section

open MeasureTheory Metric Set Filter Topology Complex
open scoped ContDiff ComplexOrder

namespace ArithmeticCore.Hyperbolic2.Log2.IntegratedLeviComparison

open ArithmeticCore.Hyperbolic2.FrameWeightRestriction ArithmeticCore.Hyperbolic2.LossWeightDefinitions ArithmeticCore.Hyperbolic2.PolynomialWeightRegularity RestrictedFrameMatrices

variable {N n R : ℕ} {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]

private theorem contDiff_normSq3 {k : ℕ} : ContDiff ℝ 2 (normSq2 : ComplexVec k → ℝ) := by
  unfold normSq2
  exact ContDiff.sum fun i _ => (contDiff_norm_sq ℝ).comp (contDiff_apply ℝ ℂ i)

private theorem normSq_pos7 {y : ComplexVec N} (hy : y ≠ 0) : 0 < normSq2 y := by
  obtain ⟨i, hi⟩ := Function.ne_iff.mp hy
  exact lt_of_lt_of_le (pow_pos (norm_pos_iff.mpr hi) 2)
    (Finset.single_le_sum (f := fun j => ‖y j‖ ^ 2) (fun j _ => sq_nonneg _) (Finset.mem_univ i))

private theorem contDiffAt_star {f : E → ℂ} {x : E} (hf : ContDiffAt ℝ 2 f x) :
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

private theorem contDiffAt_hermForm {k : ℕ} {M : E → Matrix (Fin k) (Fin k) ℂ} {v : E → ComplexVec k} {x : E}
    (hM : ∀ i j, ContDiffAt ℝ 2 (fun y => M y i j) x) (hWitness : ContDiffAt ℝ 2 v x) :
    ContDiffAt ℝ 2 (fun y => realQuadraticForm (M y) (v y)) x := by
  unfold realQuadraticForm
  have hs : ContDiffAt ℝ 2 (fun y => star (v y)) x := contDiffAt_pi.2 fun i => contDiffAt_star (contDiffAt_pi.1 hWitness i)
  have hm : ContDiffAt ℝ 2 (fun y => (M y).mulVec (v y)) x := by
    refine contDiffAt_pi.2 fun i => ?_
    simp only [Matrix.mulVec, dotProduct]
    exact ContDiffAt.sum fun j _ => (hM i j).mul (contDiffAt_pi.1 hWitness j)
  exact reCLM.contDiff.contDiffAt.comp x (contDiffAt_dotProduct hs hm)

private theorem contDiffAt_loss_weight (σ : Fin R → Fin N → MvPolynomial (Fin N) ℂ)
    (c : Fin R → Fin R → MvPolynomial (Fin N × Fin N) ℂ) {y : ComplexVec N} (hy : y ≠ 0) :
    ContDiffAt ℝ 2 (curvatureDensity σ c) y := by
  have hc : ContDiffAt ℝ 2 (fun y : ComplexVec N => fun i j => normalizedWeightMatrix c y i j) y :=
    ((contDiffOn_weight_matrix c).contDiffAt (isOpen_compl_singleton.mem_nhds hy)).of_le (by simp)
  have hContDiff2 : ∀ i j, ContDiffAt ℝ 2 (fun y => normalizedWeightMatrix c y i j) y := fun i j =>
    contDiffAt_pi.1 (contDiffAt_pi.1 hc i) j
  have hn : ContDiffAt ℝ 2 (fun y : ComplexVec N => (normSq2 y : ℂ)) y := ofRealCLM.contDiff.contDiffAt.comp y contDiff_normSq3.contDiffAt
  have hProj : ∀ l, ContDiffAt ℝ 2 (fun y : ComplexVec N => tangentProjection y l) y := by
    intro l
    unfold tangentProjection
    refine contDiffAt_pi.2 fun k => contDiffAt_const.sub ?_
    simp only [div_eq_mul_inv]
    refine (((contDiff_apply ℝ ℂ l).contDiffAt).mul (contDiffAt_star (contDiff_apply ℝ ℂ k).contDiffAt)).mul (hn.inv ?_)
    exact_mod_cast (normSq_pos7 hy).ne'
  unfold curvatureDensity
  refine ContDiffAt.div (ContDiffAt.sum fun l _ => contDiffAt_hermForm hContDiff2 ?_) contDiff_normSq3.contDiffAt (normSq_pos7 hy).ne'
  exact contDiffAt_pi.2 fun i => contDiffAt_dotProduct (hProj l)
    (contDiffAt_pi.2 fun k => contDiffAt_mvPolynomial_eval _ contDiffAt_id)

private theorem contDiffAt_projective_form {f g : E → ComplexVec N} {x : E} (hf : ContDiffAt ℝ 2 f x) (hg : ContDiffAt ℝ 2 g x)
    (hNonzero : f x ≠ 0) : ContDiffAt ℝ 2 (fun y => projectiveMetricSq (f y) (g y)) x := by
  unfold projectiveMetricSq
  have hs : ContDiffAt ℝ 2 (fun y => star (f y)) x := contDiffAt_pi.2 fun i => contDiffAt_star (contDiffAt_pi.1 hf i)
  exact ContDiffAt.div (((contDiff_normSq3.contDiffAt.comp x hf).mul (contDiff_normSq3.contDiffAt.comp x hg)).sub
      ((contDiff_norm_sq ℝ).contDiffAt.comp x (contDiffAt_dotProduct hs hg)))
    ((contDiff_normSq3.contDiffAt.comp x hf).pow 2) (pow_ne_zero 2 (normSq_pos7 hNonzero).ne')

private theorem fubiniStudy_smul (y V : ComplexVec N) (a : ℂ) : projectiveMetricSq y (a • V) = ‖a‖ ^ 2 * projectiveMetricSq y V := by
  unfold projectiveMetricSq normSq2
  simp only [Pi.smul_apply, smul_eq_mul, norm_mul, mul_pow, dotProduct_smul, ← Finset.mul_sum]
  ring

private theorem leviForm_finset_sum {ι : Type} (s : Finset ι) {f : ι → ℂ → ℝ} {z : ℂ}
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

private theorem integrableOn_levi_unit_ball {u : ℂ → ℝ} (hu : ∀ z ∈ closedBall (0 : ℂ) 1, ContDiffAt ℝ 2 u z) :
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

theorem sum_integral_levi_le_loss_integral (hG : diskGreenFormulas) {C : Pair N n} {T : ℝ}
    (h : Fin C.R → Fin C.R → MvPolynomial (Fin N × Fin N) ℂ)
    {X : ℂ → ComplexVec N} {c : ℂ → Fin n → ComplexVec C.R} {L : ℂ → Fin (n + 1) → ComplexVec C.P} (hX : C.isBoundedDiskWithDualFrame T X c L)
    {U : ℂ → Fin n → Fin n → ℂ} (hU : AnalyticOnNhd ℂ U (closedBall 0 1)) {β : ℕ}
    (hLowerBound39 : ∀ z ∈ ball (0 : ℂ) 1,
      normSq2 (X z) ^ β * curvatureDensity C.field h (X z) ≤ ∑ j, projectiveMetricSq (X z) (evalFieldCombination C.field (X z) (subspaceBasisVec U c z j)))
    (hon : ∀ z ∈ sphere (0 : ℂ) 1,
      normSq2 (X z) ^ β * curvatureDensity C.field h (X z) = ∑ j, projectiveMetricSq (X z) (evalFieldCombination C.field (X z) (subspaceBasisVec U c z j))) :
    ∑ j, ∫ z in ball (0 : ℂ) 1, leviForm2 (fun t => projectiveMetricSq (X t) (t • evalFieldCombination C.field (X t) (subspaceBasisVec U c t j))) z 1 ≤
      ∫ z in ball (0 : ℂ) 1, leviForm2 (fun t => ‖t‖ ^ 2 * (normSq2 (X t) ^ β * curvatureDensity C.field h (X t))) z 1 := by
  have hXNeZero : ∀ z ∈ closedBall (0 : ℂ) 1, X z ≠ 0 := fun z hz => (hX.1 z hz).1.1
  have hdStep : ∀ z ∈ closedBall (0 : ℂ) 1, ContDiffAt ℝ 2 X z := fun z hz =>
    ((hX.2.1.1 z hz).contDiffAt).restrict_scalars ℝ
  have hcd : ∀ z ∈ closedBall (0 : ℂ) 1, ContDiffAt ℝ 2 c z := fun z hz =>
    ((hX.2.2.1.1 z hz).contDiffAt).restrict_scalars ℝ
  have hUAux3 : ∀ z ∈ closedBall (0 : ℂ) 1, ContDiffAt ℝ 2 U z := fun z hz => ((hU z hz).contDiffAt).restrict_scalars ℝ
  have hBounded3 : ∀ j, ∀ z ∈ closedBall (0 : ℂ) 1,
      ContDiffAt ℝ 2 (fun t => t • evalFieldCombination C.field (X t) (subspaceBasisVec U c t j)) z := by
    intro j z hz
    refine contDiffAt_id.smul ?_
    unfold evalFieldCombination subspaceBasisVec
    refine contDiffAt_pi.2 fun l => ContDiffAt.sum fun i _ => ?_
    refine ContDiffAt.mul ?_ (contDiffAt_mvPolynomial_eval _ (hdStep z hz))
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
    exact ContDiffAt.sum fun a _ =>
      (contDiffAt_pi.1 (contDiffAt_pi.1 (hUAux3 z hz) j) a).mul (contDiffAt_pi.1 (contDiffAt_pi.1 (hcd z hz) a) i)
  have hF : ∀ j, ∀ z ∈ closedBall (0 : ℂ) 1,
      ContDiffAt ℝ 2 (fun t => projectiveMetricSq (X t) (t • evalFieldCombination C.field (X t) (subspaceBasisVec U c t j))) z :=
    fun j z hz => contDiffAt_projective_form (hdStep z hz) (hBounded3 j z hz) (hXNeZero z hz)
  have hsum : ∀ z ∈ ball (0 : ℂ) 1,
      leviForm2 (fun t => ∑ j, projectiveMetricSq (X t) (t • evalFieldCombination C.field (X t) (subspaceBasisVec U c t j))) z 1 =
        ∑ j, leviForm2 (fun t => projectiveMetricSq (X t) (t • evalFieldCombination C.field (X t) (subspaceBasisVec U c t j))) z 1 := fun z hz =>
    leviForm_finset_sum Finset.univ fun j _ => hF j z (ball_subset_closedBall hz)
  rw [← integral_finsetSum _ fun j _ => integrableOn_levi_unit_ball (hF j),
    ← setIntegral_congr_fun measurableSet_ball hsum]
  refine LeviIntegralComparison.integral_leviForm_le_of_boundary_eq hG (fun z hz => ContDiffAt.sum fun j _ => hF j z hz) (fun z hz => ?_)
    (fun z hz => ?_) (fun z hz => ?_)
  · exact (contDiff_norm_sq ℝ).contDiffAt.mul (((contDiff_normSq3.contDiffAt.comp z (hdStep z hz)).pow β).mul
      ((contDiffAt_loss_weight C.field h (hXNeZero z hz)).comp z (hdStep z hz)))
  · simp only [fubiniStudy_smul, ← Finset.mul_sum]
    exact mul_le_mul_of_nonneg_left (hLowerBound39 z hz) (sq_nonneg _)
  · simp only [fubiniStudy_smul, ← hon z hz, mem_sphere_zero_iff_norm.1 hz, one_pow, one_mul]

end ArithmeticCore.Hyperbolic2.Log2.IntegratedLeviComparison
