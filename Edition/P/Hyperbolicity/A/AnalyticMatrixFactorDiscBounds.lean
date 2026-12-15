/- Reading edition
Combines smoothness of a weighted trace with analytic matrix factorization and quadratic
domination hypotheses to bound transformed disc coefficients and their derivative energy
uniformly.
-/

import P.Hyperbolicity.P.ProofStepInterfaceProps
import P.Hyperbolicity.R.RestrictedFrameMatrices
import P.Hyperbolicity.P.PolynomialFrameWeightRestriction
import P.Hyperbolicity.L.LeviFormIntegralComparison
import P.Hyperbolicity.L.LeviEnergyComparison
import P.Hyperbolicity.D.DiscEnergyNormEstimates

noncomputable section

open MeasureTheory Metric Set Filter Topology Complex
open scoped ContDiff ComplexOrder

namespace ArithmeticCore.Hyperbolic2.Log2.MatrixFactorDiscBounds

open ArithmeticCore.Hyperbolic2.FrameWeightRestriction ArithmeticCore.Hyperbolic2.Log2.RestrictedFrameMatrices

variable {N n R P : ℕ}

private theorem homogeneous_eval_scale {p : MvPolynomial (Fin N) ℂ} {d : ℕ} (hp : p.IsHomogeneous (d + 1)) :
    MvPolynomial.eval 0 p = 0 := by
  rw [MvPolynomial.eval_zero, MvPolynomial.constantCoeff_eq]
  exact hp.coeff_eq_zero (by simp)

private theorem contDiff_mvPolynomial_eval {ι : Type} [Fintype ι] (p : MvPolynomial ι ℂ) :
    ContDiff ℝ ∞ fun w : ι → ℂ => MvPolynomial.eval w p := by
  induction p using MvPolynomial.induction_on with
  | C a => simpa using contDiff_const
  | add p q hp hq => simpa using hp.add hq
  | mul_X p i hp => simpa using hp.mul (contDiff_apply ℝ ℂ i)

private theorem contDiff_normSq2 : ContDiff ℝ ∞ (normSq2 : ComplexVec N → ℝ) := by
  have : (normSq2 : ComplexVec N → ℝ) = fun v => ∑ i, ‖v i‖ ^ 2 := rfl
  rw [this]
  exact ContDiff.sum fun i _ => (contDiff_norm_sq ℝ).comp (contDiff_apply ℝ ℂ i)

private theorem eq_zero_of_normSq_eq_zero {y : ComplexVec N} (h : normSq2 y = 0) : y = 0 := by
  have := (Finset.sum_eq_zero_iff_of_nonneg fun i _ => sq_nonneg ‖y i‖).1 h
  funext i
  simpa using this i (Finset.mem_univ i)

private theorem contDiffAt_complex_star {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {f : E → ℂ} {x : E}
    {k : WithTop ℕ∞} (hf : ContDiffAt ℝ k f x) : ContDiffAt ℝ k (fun x => star (f x)) x :=
  Complex.conjCLE.contDiff.contDiffAt.comp x hf

private theorem two_le_infinite_order : (2 : WithTop ℕ∞) ≤ ∞ := WithTop.coe_le_coe.2 le_top

private theorem contDiffAt_normalized_matrix_entry (c : Fin R → Fin R → MvPolynomial (Fin N × Fin N) ℂ) {y : ComplexVec N} (hy : y ≠ 0)
    (i k : Fin R) : ContDiffAt ℝ ∞ (fun y : ComplexVec N => normalizedWeightMatrix c y i k) y := by
  have hn : normSq2 y ≠ 0 := fun h => hy (eq_zero_of_normSq_eq_zero h)
  have hBounds2 : ContDiffAt ℝ ∞ (fun y : ComplexVec N => fun q : Fin N × Fin N => y q.1 * star (y q.2) / (normSq2 y : ℂ)) y := by
    rw [contDiffAt_pi]
    intro q
    have h1 : ContDiffAt ℝ ∞ (fun y : ComplexVec N => y q.1 * star (y q.2)) y :=
      (contDiff_apply ℝ ℂ q.1).contDiffAt.mul (contDiffAt_complex_star (contDiff_apply ℝ ℂ q.2).contDiffAt)
    have h2 : ContDiffAt ℝ ∞ (fun y : ComplexVec N => (((normSq2 y)⁻¹ : ℝ) : ℂ)) y :=
      Complex.ofRealCLM.contDiff.contDiffAt.comp y (contDiff_normSq2.contDiffAt.inv hn)
    have h3 : (fun y : ComplexVec N => y q.1 * star (y q.2) / (normSq2 y : ℂ)) =
        fun y : ComplexVec N => y q.1 * star (y q.2) * (((normSq2 y)⁻¹ : ℝ) : ℂ) := by
      funext y
      simp [div_eq_mul_inv]
    rw [h3]
    exact h1.mul h2
  exact (contDiff_mvPolynomial_eval (c i k)).contDiffAt.comp y hBounds2

private def evaluatedFrameMatrix (σ : Fin R → Fin P → MvPolynomial (Fin N) ℂ) (y : ComplexVec N) (ℓ : Fin (n + 1) → ComplexVec P) :
    Matrix (Fin R) (Fin n) ℂ :=
  Matrix.of fun i a => ℓ a.succ ⬝ᵥ fun l => MvPolynomial.eval y (σ i l)

private def weightedFrameTrace (σ : Fin R → Fin P → MvPolynomial (Fin N) ℂ)
    (c : Fin R → Fin R → MvPolynomial (Fin N × Fin N) ℂ) (β : ℕ) (p : ComplexVec N × (Fin (n + 1) → ComplexVec P)) : ℝ :=
  normSq2 p.1 ^ β * ((evaluatedFrameMatrix σ p.1 p.2).conjTranspose * normalizedWeightMatrix c p.1 * evaluatedFrameMatrix σ p.1 p.2).trace.re

private theorem contDiffAt_weightedFrameTrace (σ : Fin R → Fin P → MvPolynomial (Fin N) ℂ)
    (c : Fin R → Fin R → MvPolynomial (Fin N × Fin N) ℂ) (β : ℕ) {p : ComplexVec N × (Fin (n + 1) → ComplexVec P)}
    (hp : p.1 ≠ 0) : ContDiffAt ℝ 2 (weightedFrameTrace σ c β) p := by
  have hS : ∀ i a, ContDiffAt ℝ 2 (fun p : ComplexVec N × (Fin (n + 1) → ComplexVec P) => evaluatedFrameMatrix σ p.1 p.2 i a) p := by
    intro i a
    simp only [evaluatedFrameMatrix, Matrix.of_apply, dotProduct]
    exact ContDiffAt.sum fun l _ =>
      (((contDiff_apply ℝ ℂ l).comp ((contDiff_apply ℝ (ComplexVec P) a.succ).comp contDiff_snd)).mul
        ((contDiff_mvPolynomial_eval (σ i l)).comp contDiff_fst)).contDiffAt.of_le two_le_infinite_order
  have hC : ∀ i k, ContDiffAt ℝ 2 (fun p : ComplexVec N × (Fin (n + 1) → ComplexVec P) => normalizedWeightMatrix c p.1 i k) p :=
    fun i k => ((contDiffAt_normalized_matrix_entry c hp i k).comp p contDiffAt_fst).of_le two_le_infinite_order
  have hStepError : ContDiffAt ℝ 2 (fun p : ComplexVec N × (Fin (n + 1) → ComplexVec P) =>
      ((evaluatedFrameMatrix σ p.1 p.2).conjTranspose * normalizedWeightMatrix c p.1 * evaluatedFrameMatrix σ p.1 p.2).trace) p := by
    simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, Matrix.conjTranspose_apply]
    exact ContDiffAt.sum fun a _ => ContDiffAt.sum fun k _ =>
      (ContDiffAt.sum fun i _ => (contDiffAt_complex_star (hS i a)).mul (hC i k)).mul (hS k a)
  exact ((contDiff_normSq2.comp contDiff_fst).contDiffAt.of_le two_le_infinite_order).pow β |>.mul
    (Complex.reCLM.contDiff.contDiffAt.comp p hStepError)

private theorem integrableOn_deriv_norm_sq_disc {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] [CompleteSpace E]
    {f : ℂ → E} (hf : AnalyticOnNhd ℂ f (closedBall 0 1)) :
    IntegrableOn (fun z => ‖deriv f z‖ ^ 2) (ball 0 1) :=
  (ContinuousOn.integrableOn_compact (isCompact_closedBall 0 1)
    fun z hz => ((hf z hz).deriv.continuousAt.norm.pow 2).continuousWithinAt).mono_set ball_subset_closedBall

private theorem sq_double_sum_le_card_mul_sum_sq (y : Fin n → Fin n → ℝ) :
    (∑ a, ∑ j, y a j) ^ 2 ≤ (n * n : ℝ) * ∑ a, ∑ j, y a j ^ 2 := by
  calc (∑ a, ∑ j, y a j) ^ 2 ≤ n * ∑ a, (∑ j, y a j) ^ 2 := by
        simpa using sq_sum_le_card_mul_sum_sq (s := Finset.univ) (f := fun a => ∑ j, y a j)
    _ ≤ n * ∑ a, (n * ∑ j, y a j ^ 2) := by
        gcongr with a
        simpa using sq_sum_le_card_mul_sum_sq (s := Finset.univ) (f := fun j => y a j)
    _ = (n * n : ℝ) * ∑ a, ∑ j, y a j ^ 2 := by rw [← Finset.mul_sum]; ring

theorem exists_transformed_disc_bound (hL : leviFormCalculus) (hG : diskGreenFormulas) (C : Pair N n)
    (h : Fin C.R → Fin C.R → MvPolynomial (Fin N × Fin N) ℂ) (β : ℕ) (T : ℝ) :
    ∃ T', ∀ (X : ℂ → ComplexVec N) (c : ℂ → Fin n → ComplexVec C.R) (L : ℂ → Fin (n + 1) → ComplexVec C.P)
      (U : ℂ → Fin n → Fin n → ℂ), C.isBoundedDiskWithDualFrame T X c L → (∀ z ∈ sphere (0 : ℂ) 1, normSq2 (X z) = 1) →
      AnalyticOnNhd ℂ U (closedBall 0 1) →
      (∀ z ∈ sphere (0 : ℂ) 1,
        (Matrix.of (U z)).conjTranspose * Matrix.of (U z) = Matrix.of (restrictedWeightMatrix C.value h L X z)) →
      (∀ z ∈ closedBall (0 : ℂ) 1, ∀ w,
        normSq2 (X z) ^ β * realQuadraticForm (Matrix.of (restrictedWeightMatrix C.value h L X z)) w ≤ normSq2 ((Matrix.of (U z)).mulVec w)) →
      isBoundedAnalyticDisk T' (subspaceBasisVec U c) := by
  classical
  set K : Set (ComplexVec N × (Fin (n + 1) → ComplexVec C.P)) :=
    {p | ‖p.1‖ ≤ T ∧ ‖p.2‖ ≤ T ∧ ∑ a, p.2 0 a * MvPolynomial.eval p.1 (C.euler a) = 1}
  have hK0 : ∀ p ∈ K, p.1 ≠ 0 := by
    rintro p ⟨-, -, hp⟩ h0
    rw [h0] at hp
    simp only [homogeneous_eval_scale (C.degrees.2.2 _), mul_zero, Finset.sum_const_zero] at hp
    exact zero_ne_one hp
  have hKc : IsCompact K := by
    apply Metric.isCompact_of_isClosed_isBounded
    · have h1 : Continuous fun p : ComplexVec N × (Fin (n + 1) → ComplexVec C.P) => ‖p.1‖ := continuous_norm.comp continuous_fst
      have h2 : Continuous fun p : ComplexVec N × (Fin (n + 1) → ComplexVec C.P) => ‖p.2‖ := continuous_norm.comp continuous_snd
      have h3 : Continuous fun p : ComplexVec N × (Fin (n + 1) → ComplexVec C.P) =>
          ∑ a, p.2 0 a * MvPolynomial.eval p.1 (C.euler a) :=
        continuous_finsetSum _ fun a _ => by
          have he := (contDiff_mvPolynomial_eval (C.euler a)).continuous
          fun_prop
      exact (isClosed_le h1 continuous_const).inter ((isClosed_le h2 continuous_const).inter
        (isClosed_eq h3 continuous_const))
    · refine isBounded_iff_forall_norm_le.2 ⟨T, fun p hp => ?_⟩
      rw [Prod.norm_def]
      exact max_le hp.1 hp.2.1
  have hOff2 : ∀ p ∈ K, ContDiffAt ℝ 2 (weightedFrameTrace C.value h β) p := fun p hp =>
    contDiffAt_weightedFrameTrace C.value h β (hK0 p hp)
  obtain ⟨M₀, hM5⟩ := hKc.exists_bound_of_continuousOn (f := weightedFrameTrace C.value h β)
    fun p hp => (hOff2 p hp).continuousAt.continuousWithinAt
  obtain ⟨c₀, hc₀, hThetaNe⟩ := HyperbolicBound.integral_levi_le_const_mul_energy hL hKc hOff2
  set M := Real.sqrt (max M₀ 0)
  refine ⟨max (n * M * T) (2 * T ^ 2 * (n * n) * (c₀ * (2 * T)) + 2 * n ^ 2 * M ^ 2 * T), ?_⟩
  intro X c L U hX hX1 hU hHeightLe hle
  have hT : 0 ≤ T := (norm_nonneg _).trans (hX.2.1.2.1 0 (by simp))
  have hXBound6 : ∀ z ∈ closedBall (0 : ℂ) 1, (X z, L z) ∈ K := by
    intro z hz
    refine ⟨hX.2.1.2.1 z hz, hX.2.2.2.2.1 z hz, ?_⟩
    have hd := (hX.1 z hz).2 0 0
    simpa [Pair.valueFrame, dotProduct] using hd
  have hUAnalytic : ∀ z ∈ closedBall (0 : ℂ) 1, ∀ j a, AnalyticAt ℂ (fun t => U t j a) z := fun z hz j a =>
    analyticAt_pi_iff.1 (analyticAt_pi_iff.1 (hU z hz) j) a
  have haBound3 : ∀ z ∈ closedBall (0 : ℂ) 1, ∀ a, AnalyticAt ℂ (fun t => c t a) z := fun z hz a =>
    analyticAt_pi_iff.1 (hX.2.2.1.1 z hz) a
  have hTraceEq3 : ∀ z, ((Matrix.of (U z)).conjTranspose * Matrix.of (U z)).trace.re = ∑ a, ∑ j, ‖U z j a‖ ^ 2 := by
    intro z
    simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.of_apply,
      Complex.re_sum]
    refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun j _ => ?_
    rw [Complex.star_def, Complex.conj_mul']
    norm_cast
  have hSlotAdd : ∀ z, weightedFrameTrace C.value h β (X z, L z) =
      normSq2 (X z) ^ β * (Matrix.of (restrictedWeightMatrix C.value h L X z)).trace.re := fun z => rfl
  have hBoundary3 : ∀ z ∈ sphere (0 : ℂ) 1, ∑ a, ∑ j, ‖U z j a‖ ^ 2 = weightedFrameTrace C.value h β (X z, L z) := by
    intro z hz
    rw [hSlotAdd, hX1 z hz, one_pow, one_mul, ← hHeightLe z hz, hTraceEq3]
  have hUNondeg : ∀ z ∈ closedBall (0 : ℂ) 1, ∀ j a, ‖U z j a‖ ≤ M := by
    intro z hz j a
    have hd : DiffContOnCl ℂ (fun t => U t j a) (ball 0 1) := by
      apply DifferentiableOn.diffContOnCl
      rw [closure_ball (0 : ℂ) one_ne_zero]
      exact fun t ht => (hUAnalytic t ht j a).differentiableAt.differentiableWithinAt
    refine Complex.norm_le_of_forall_mem_frontier_norm_le isBounded_ball hd (fun t ht => ?_)
      (by rwa [closure_ball (0 : ℂ) one_ne_zero])
    rw [frontier_ball (0 : ℂ) one_ne_zero] at ht
    have h1 : ‖U t j a‖ ^ 2 ≤ ∑ a, ∑ j, ‖U t j a‖ ^ 2 :=
      calc ‖U t j a‖ ^ 2 ≤ ∑ j, ‖U t j a‖ ^ 2 :=
            Finset.single_le_sum (f := fun j => ‖U t j a‖ ^ 2) (fun j _ => by positivity) (Finset.mem_univ j)
        _ ≤ _ := Finset.single_le_sum (f := fun a => ∑ j, ‖U t j a‖ ^ 2) (fun a _ => by positivity)
            (Finset.mem_univ a)
    have h2 : ∑ a, ∑ j, ‖U t j a‖ ^ 2 ≤ max M₀ 0 := by
      have := hM5 _ (hXBound6 t (sphere_subset_closedBall ht))
      rw [Real.norm_eq_abs] at this
      rw [hBoundary3 t ht]
      exact (le_abs_self _).trans (this.trans (le_max_left _ _))
    exact (le_abs_self _).trans (Real.abs_le_sqrt (h1.trans h2))
  have hMBound : 0 ≤ M := Real.sqrt_nonneg _
  have hb : AnalyticOnNhd ℂ (subspaceBasisVec U c) (closedBall 0 1) := by
    intro z hz
    refine analyticAt_pi_iff.2 fun j => ?_
    show AnalyticAt ℂ (fun t => ∑ a, U t j a • c t a) z
    exact Finset.analyticAt_fun_sum _ fun a _ => (hUAnalytic z hz j a).smul (haBound3 z hz a)
  have hOneLe12 : ∀ z ∈ closedBall (0 : ℂ) 1, ‖subspaceBasisVec U c z‖ ≤ n * M * T := by
    intro z hz
    refine (pi_norm_le_iff_of_nonneg (by positivity)).2 fun j => ?_
    calc ‖subspaceBasisVec U c z j‖ ≤ ∑ a, ‖U z j a • c z a‖ := norm_sum_le _ _
      _ ≤ ∑ _a : Fin n, M * T := Finset.sum_le_sum fun a _ => by
          rw [norm_smul]
          exact mul_le_mul (hUNondeg z hz j a) ((norm_le_pi_norm (c z) a).trans (hX.2.2.1.2.1 z hz)) (norm_nonneg _) hMBound
      _ = n * M * T := by simp [Finset.sum_const, mul_assoc]
  set e : Fin (n * n) ≃ Fin n × Fin n := finProdFinEquiv.symm
  set F : ℂ → ComplexVec (n * n) := fun t m => U t (e m).1 (e m).2 with hFDef
  have hF : ∀ z ∈ closedBall (0 : ℂ) 1, AnalyticAt ℂ F z := fun z hz =>
    analyticAt_pi_iff.2 fun m => hUAnalytic z hz _ _
  have hFlat3 : ∀ f : Fin n → Fin n → ℝ, ∑ m, f (e m).1 (e m).2 = ∑ a, ∑ j, f j a := by
    intro f
    rw [e.sum_comp (fun p => f p.1 p.2), Fintype.sum_prod_type, Finset.sum_comm]
  have hNormSqSum : ∀ t, normSq2 (F t) = ∑ a, ∑ j, ‖U t j a‖ ^ 2 := fun t => hFlat3 fun j a => ‖U t j a‖ ^ 2
  have hDetNe6 : ∀ z ∈ closedBall (0 : ℂ) 1,
      normSq2 (deriv F z) = ∑ a, ∑ j, ‖deriv (fun t => U t j a) z‖ ^ 2 := by
    intro z hz
    rw [deriv_pi fun m => (hUAnalytic z hz _ _).differentiableAt]
    exact hFlat3 fun j a => ‖deriv (fun t => U t j a) z‖ ^ 2
  set g : ℂ → ComplexVec N × (Fin (n + 1) → ComplexVec C.P) := fun t => (X t, L t) with hgDef
  have hg : AnalyticOnNhd ℂ g (closedBall 0 1) := fun z hz => (hX.2.1.1 z hz).prod (hX.2.2.2.1 z hz)
  have hu : ∀ z ∈ closedBall (0 : ℂ) 1, ContDiffAt ℝ 2 (fun t => normSq2 (F t)) z := fun z hz =>
    (contDiff_normSq2.contDiffAt.of_le two_le_infinite_order).comp z ((hF z hz).contDiffAt.restrict_scalars ℝ)
  have hw : ∀ z ∈ closedBall (0 : ℂ) 1, ContDiffAt ℝ 2 (fun t => weightedFrameTrace C.value h β (g t)) z := fun z hz =>
    (hOff2 _ (hXBound6 z hz)).comp z ((hg z hz).contDiffAt.restrict_scalars ℝ)
  have hQuadraticForm : ∀ z a, realQuadraticForm (Matrix.of (restrictedWeightMatrix C.value h L X z)) (Pi.single a 1) =
      (Matrix.of (restrictedWeightMatrix C.value h L X z) a a).re := by
    intro z a
    simp [realQuadraticForm, Matrix.mulVec, dotProduct, Pi.single_apply]
  have hMapEq : ∀ z a, normSq2 ((Matrix.of (U z)).mulVec (Pi.single a 1)) = ∑ j, ‖U z j a‖ ^ 2 := by
    intro z a
    simp [normSq2, Matrix.mulVec, dotProduct, Pi.single_apply]
  have hwu : ∀ z ∈ ball (0 : ℂ) 1, weightedFrameTrace C.value h β (g z) ≤ normSq2 (F z) := by
    intro z hz
    rw [hgDef, hSlotAdd, hNormSqSum, Matrix.trace, Complex.re_sum, Finset.mul_sum]
    refine Finset.sum_le_sum fun a _ => ?_
    rw [Matrix.diag_apply, ← hQuadraticForm, ← hMapEq]
    exact hle z (ball_subset_closedBall hz) _
  have hI := LeviIntegralComparison.integral_leviForm_le_of_boundary_eq hG hu hw hwu fun z hz => by rw [hNormSqSum]; exact hBoundary3 z hz
  have hRepEq2 := hThetaNe g hg hXBound6
  have hgd : ∫ z in ball (0 : ℂ) 1, ‖deriv g z‖ ^ 2 ≤ 2 * T := by
    have hXCoordNondeg := integrableOn_deriv_norm_sq_disc hX.2.1.1
    have hL3 := integrableOn_deriv_norm_sq_disc hX.2.2.2.1
    have hp : ∀ z ∈ ball (0 : ℂ) 1, ‖deriv g z‖ ^ 2 ≤ ‖deriv X z‖ ^ 2 + ‖deriv L z‖ ^ 2 := by
      intro z hz
      have hz' := ball_subset_closedBall hz
      have hd : deriv g z = (deriv X z, deriv L z) :=
        ((hX.2.1.1 z hz').differentiableAt.hasDerivAt.prodMk (hX.2.2.2.1 z hz').differentiableAt.hasDerivAt).deriv
      rw [hd, Prod.norm_def]
      rcases le_total ‖deriv X z‖ ‖deriv L z‖ with h | h
      · rw [max_eq_right h]; nlinarith [sq_nonneg ‖deriv X z‖]
      · rw [max_eq_left h]; nlinarith [sq_nonneg ‖deriv L z‖]
    have hLeftAux : IntegrableOn (fun z => ‖deriv X z‖ ^ 2 + ‖deriv L z‖ ^ 2) (ball 0 1) := hXCoordNondeg.add hL3
    calc ∫ z in ball (0 : ℂ) 1, ‖deriv g z‖ ^ 2 ≤ ∫ z in ball (0 : ℂ) 1, (‖deriv X z‖ ^ 2 + ‖deriv L z‖ ^ 2) :=
          setIntegral_mono_on (integrableOn_deriv_norm_sq_disc hg) hLeftAux measurableSet_ball hp
      _ = (∫ z in ball (0 : ℂ) 1, ‖deriv X z‖ ^ 2) + ∫ z in ball (0 : ℂ) 1, ‖deriv L z‖ ^ 2 :=
          integral_add hXCoordNondeg hL3
      _ ≤ T + T := add_le_add hX.2.1.2.2 hX.2.2.2.2.2
      _ = 2 * T := by ring
  have hNormSq : ∫ z in ball (0 : ℂ) 1, normSq2 (deriv F z) ≤ c₀ * (2 * T) := by
    rw [setIntegral_congr_fun measurableSet_ball fun z hz =>
      (HyperbolicBound.levi_form_norm_sq_eq_norm_sq_deriv hL (hF z (ball_subset_closedBall hz))).symm]
    exact hI.trans (hRepEq2.trans (mul_le_mul_of_nonneg_left hgd hc₀))
  have hPoint4 : ∀ z ∈ ball (0 : ℂ) 1, ‖deriv (subspaceBasisVec U c) z‖ ^ 2 ≤
      2 * T ^ 2 * (n * n) * normSq2 (deriv F z) + 2 * n ^ 2 * M ^ 2 * ‖deriv c z‖ ^ 2 := by
    intro z hz
    have hz' := ball_subset_closedBall hz
    have hBAux : HasDerivAt c (deriv c z) z := (hX.2.2.1.1 z hz').differentiableAt.hasDerivAt
    have hd : HasDerivAt (subspaceBasisVec U c)
        (fun j => ∑ a, (U z j a • deriv c z a + deriv (fun t => U t j a) z • c z a)) z := by
      refine hasDerivAt_pi.2 fun j => ?_
      exact HasDerivAt.fun_sum fun a _ =>
        ((hUAnalytic z hz' j a).differentiableAt.hasDerivAt).smul (hasDerivAt_pi.1 hBAux a)
    rw [hd.deriv]
    set D := ∑ a, ∑ j, ‖deriv (fun t => U t j a) z‖
    have hD0 : 0 ≤ D := by positivity
    have hj : ∀ j, ‖∑ a, (U z j a • deriv c z a + deriv (fun t => U t j a) z • c z a)‖ ≤
        n * M * ‖deriv c z‖ + T * D := by
      intro j
      calc _ ≤ ∑ a, ‖U z j a • deriv c z a + deriv (fun t => U t j a) z • c z a‖ := norm_sum_le _ _
        _ ≤ ∑ a, (M * ‖deriv c z‖ + T * ‖deriv (fun t => U t j a) z‖) := Finset.sum_le_sum fun a _ => by
            refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
            · rw [norm_smul]
              exact mul_le_mul (hUNondeg z hz' j a) (norm_le_pi_norm _ a) (norm_nonneg _) hMBound
            · rw [norm_smul, mul_comm]
              exact mul_le_mul_of_nonneg_right ((norm_le_pi_norm (c z) a).trans (hX.2.2.1.2.1 z hz'))
                (norm_nonneg _)
        _ = n * M * ‖deriv c z‖ + T * ∑ a, ‖deriv (fun t => U t j a) z‖ := by
            rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
              ← Finset.mul_sum]
            ring
        _ ≤ n * M * ‖deriv c z‖ + T * D := by
            have hs : ∑ a, ‖deriv (fun t => U t j a) z‖ ≤ D := Finset.sum_le_sum fun a _ =>
              Finset.single_le_sum (f := fun j => ‖deriv (fun t => U t j a) z‖) (fun _ _ => norm_nonneg _)
                (Finset.mem_univ j)
            nlinarith [mul_le_mul_of_nonneg_left hs hT]
    have hnorm : ‖(fun j => ∑ a, (U z j a • deriv c z a + deriv (fun t => U t j a) z • c z a) :
        Fin n → ComplexVec C.R)‖ ≤ n * M * ‖deriv c z‖ + T * D :=
      (pi_norm_le_iff_of_nonneg (by positivity)).2 hj
    have hDDet : D ^ 2 ≤ (n * n : ℝ) * normSq2 (deriv F z) := by
      rw [hDetNe6 z hz']
      exact sq_double_sum_le_card_mul_sum_sq fun a j => ‖deriv (fun t => U t j a) z‖
    have h2 := mul_le_mul_of_nonneg_left hDDet (by positivity : (0 : ℝ) ≤ 2 * T ^ 2)
    calc _ ≤ (n * M * ‖deriv c z‖ + T * D) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) hnorm 2
      _ ≤ 2 * (T ^ 2 * D ^ 2) + 2 * (n ^ 2 * M ^ 2 * ‖deriv c z‖ ^ 2) := by
          nlinarith [sq_nonneg (n * M * ‖deriv c z‖ - T * D)]
      _ ≤ _ := by nlinarith
  have hA := (DiscEnergyNormEstimates.integrable_on_norm_sq_deriv (fun z hz => hF z hz)).const_mul (2 * T ^ 2 * (n * n : ℝ))
  have hB := (integrableOn_deriv_norm_sq_disc hX.2.2.1.1).const_mul (2 * (n : ℝ) ^ 2 * M ^ 2)
  have hI2 : ∫ z in ball (0 : ℂ) 1, (2 * T ^ 2 * (n * n : ℝ) * normSq2 (deriv F z) +
      2 * (n : ℝ) ^ 2 * M ^ 2 * ‖deriv c z‖ ^ 2) = 2 * T ^ 2 * (n * n : ℝ) * (∫ z in ball (0 : ℂ) 1, normSq2 (deriv F z)) +
      2 * (n : ℝ) ^ 2 * M ^ 2 * ∫ z in ball (0 : ℂ) 1, ‖deriv c z‖ ^ 2 := by
    rw [integral_add hA hB]
    rw [integral_const_mul, integral_const_mul]
  refine ⟨hb, fun z hz => (hOneLe12 z hz).trans (le_max_left _ _), le_trans ?_ (le_max_right _ _)⟩
  have hAB : IntegrableOn (fun z => 2 * T ^ 2 * (n * n : ℝ) * normSq2 (deriv F z) +
      2 * (n : ℝ) ^ 2 * M ^ 2 * ‖deriv c z‖ ^ 2) (ball 0 1) := hA.add hB
  refine (setIntegral_mono_on (integrableOn_deriv_norm_sq_disc hb) hAB measurableSet_ball hPoint4).trans ?_
  rw [hI2]
  have h1 : 0 ≤ 2 * T ^ 2 * (n * n : ℝ) := by positivity
  have h2 : 0 ≤ 2 * (n : ℝ) ^ 2 * M ^ 2 := by positivity
  exact add_le_add (mul_le_mul_of_nonneg_left hNormSq h1) (mul_le_mul_of_nonneg_left hX.2.2.1.2.2 h2)

end ArithmeticCore.Hyperbolic2.Log2.MatrixFactorDiscBounds
