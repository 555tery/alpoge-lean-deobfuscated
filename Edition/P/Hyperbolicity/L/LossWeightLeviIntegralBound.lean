/- Reading edition
Studies homogeneity and smoothness of a projective loss weight, then bounds the disk
integral of the Levi form of a radially weighted potential along analytic curves by a
constant plus an energy term.
-/

import P.Hyperbolicity.A.AnalyticImplicationsForPeriodWeights
import P.Hyperbolicity.P.PolynomialFrameWeightRestriction
import P.Hyperbolicity.P.ProjectiveLossWeightDefinition
import P.Hyperbolicity.N.NormalizedPolynomialWeightRegularity
import P.Hyperbolicity.L.LeviEnergyComparison
import P.Hyperbolicity.P.PolynomialGradientAndEulerIdentity
import P.Hyperbolicity.H.HermitianQuadraticFormIdentities
import P.Hyperbolicity.S.SmoothMatrixCalculusAndPositivity

noncomputable section

open MeasureTheory Metric Set Filter Topology Complex
open scoped ContDiff ComplexOrder

namespace ArithmeticCore.Hyperbolic2.LossWeightLeviIntegralBound

open FrameWeightRestriction LossWeightDefinitions

variable {N R : ℕ}


private theorem normSq_ne_zero {y : ComplexVec N} (hy : y ≠ 0) : normSq2 y ≠ 0 := by
  intro h
  apply hy
  funext i
  have h' := (Finset.sum_eq_zero_iff_of_nonneg (fun j _ => by positivity)).1 h i (Finset.mem_univ i)
  simpa using h'

private theorem normSq_smul6 (a : ℂ) (y : ComplexVec N) : normSq2 (a • y) = ‖a‖ ^ 2 * normSq2 y := by
  simp only [normSq2, Pi.smul_apply, smul_eq_mul, norm_mul, mul_pow, Finset.mul_sum]

private theorem norm_sq_le_normSq (y : ComplexVec N) : ‖y‖ ^ 2 ≤ normSq2 y := by
  have h0 : 0 ≤ normSq2 y := Finset.sum_nonneg fun _ _ => by positivity
  have : ‖y‖ ≤ Real.sqrt (normSq2 y) := by
    refine (pi_norm_le_iff_of_nonneg (Real.sqrt_nonneg _)).2 fun i => Real.le_sqrt_of_sq_le ?_
    exact Finset.single_le_sum (f := fun j => ‖y j‖ ^ 2) (fun _ _ => by positivity) (Finset.mem_univ i)
  calc ‖y‖ ^ 2 ≤ Real.sqrt (normSq2 y) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) this 2
    _ = normSq2 y := Real.sq_sqrt h0

private theorem tangentProjection_smul {a : ℂ} (ha : a ≠ 0) (y : ComplexVec N) (l : Fin N) : tangentProjection (a • y) l = tangentProjection y l := by
  funext k
  simp only [tangentProjection, Pi.smul_apply, smul_eq_mul, normSq_smul6, star_mul', Complex.ofReal_mul, Complex.ofReal_pow]
  rcases eq_or_ne (normSq2 y) 0 with h | h
  · simp [h]
  · have hn : ((‖a‖ : ℝ) : ℂ) ^ 2 = a * star a := by
      rw [← Complex.ofReal_pow, Complex.sq_norm, Complex.normSq_eq_conj_mul_self, mul_comm]; rfl
    rw [hn]
    have ha' : star a ≠ 0 := star_ne_zero.2 ha
    field_simp

theorem lossWeight_smul {e : ℕ} {σ : Fin R → Fin N → MvPolynomial (Fin N) ℂ} (hσ : ∀ i l, (σ i l).IsHomogeneous e)
    (c : Fin R → Fin R → MvPolynomial (Fin N × Fin N) ℂ) {a : ℂ} (ha : a ≠ 0) (y : ComplexVec N) :
    curvatureDensity σ c (a • y) = ‖a‖ ^ (2 * e) / ‖a‖ ^ 2 * curvatureDensity σ c y := by
  unfold curvatureDensity
  have hWitness : ∀ l, (fun i => tangentProjection (a • y) l ⬝ᵥ fun k => MvPolynomial.eval (a • y) (σ i k)) =
      (a ^ e) • fun i => tangentProjection y l ⬝ᵥ fun k => MvPolynomial.eval y (σ i k) := by
    intro l
    funext i
    rw [tangentProjection_smul ha]
    have : (fun k => MvPolynomial.eval (a • y) (σ i k)) = (a ^ e) • fun k => MvPolynomial.eval y (σ i k) := by
      funext k
      rw [PolynomialGradientEuler.eval_smul_of_is_homogeneous17 (hσ i k)]
      rfl
    rw [this, dotProduct_smul]
    rfl
  simp only [hWitness, HermitianQuadraticFormFacts.hermitian_form_smul3, PolynomialWeightRegularity.weight_matrix_smul c ha, ← Finset.mul_sum, normSq_smul6, norm_pow]
  have ha' : ‖a‖ ≠ 0 := norm_ne_zero_iff.2 ha
  rw [← pow_mul, mul_comm e 2]
  rcases eq_or_ne (normSq2 y) 0 with h | h
  · simp [h]
  · field_simp

private theorem contDiffAt_curvatureDensity (σ : Fin R → Fin N → MvPolynomial (Fin N) ℂ)
    (c : Fin R → Fin R → MvPolynomial (Fin N × Fin N) ℂ) {y : ComplexVec N} (hy : y ≠ 0) :
    ContDiffAt ℝ 2 (curvatureDensity σ c) y := by
  have hSqAux : ContDiffAt ℝ 2 (normSq2 : ComplexVec N → ℝ) y := SmoothMatrixCalculusAndPositivity.contDiff_normSq5.contDiffAt
  have hNormSmooth : ContDiffAt ℝ 2 (fun x : ComplexVec N => ((normSq2 x : ℝ) : ℂ)) y :=
    Complex.ofRealCLM.contDiff.contDiffAt.comp y hSqAux
  have hInvSmooth : ContDiffAt ℝ 2 (fun x : ComplexVec N => (((normSq2 x)⁻¹ : ℝ) : ℂ)) y :=
    Complex.ofRealCLM.contDiff.contDiffAt.comp y (hSqAux.inv (normSq_ne_zero hy))
  have hCoord : ∀ k, ContDiffAt ℝ 2 (fun x : ComplexVec N => x k) y := fun k => (contDiff_apply ℝ ℂ k).contDiffAt
  have hconj : ∀ k, ContDiffAt ℝ 2 (fun x : ComplexVec N => star (x k)) y := fun k =>
    Complex.conjCLE.contDiff.contDiffAt.comp y (hCoord k)
  have hAction4 : ∀ l k, ContDiffAt ℝ 2 (fun x : ComplexVec N => tangentProjection x l k) y := by
    intro l k
    have : (fun x : ComplexVec N => tangentProjection x l k) =
        fun x => (if l = k then 1 else 0) - x l * star (x k) * (((normSq2 x)⁻¹ : ℝ) : ℂ) := by
      funext x
      simp [tangentProjection, div_eq_mul_inv]
    rw [this]
    exact contDiffAt_const.sub (((hCoord l).mul (hconj k)).mul hInvSmooth)
  have heval : ∀ p : MvPolynomial (Fin N) ℂ, ContDiffAt ℝ 2 (fun x : ComplexVec N => MvPolynomial.eval x p) y :=
    fun p => ((PolynomialGradientEuler.analytic_at_mv_polynomial_eval7 p y).contDiffAt).restrict_scalars ℝ
  have hSmooth : ContDiffAt ℝ 2 (fun x : ComplexVec N => fun i j => normalizedWeightMatrix c x i j) y :=
    ((PolynomialWeightRegularity.contDiffOn_weight_matrix c).contDiffAt (isOpen_compl_singleton.mem_nhds hy)).of_le (by simp)
  have hsum : ContDiffAt ℝ 2 (fun x : ComplexVec N =>
      ∑ l, realQuadraticForm (normalizedWeightMatrix c x) fun i => tangentProjection x l ⬝ᵥ fun k => MvPolynomial.eval x (σ i k)) y := by
    refine ContDiffAt.sum fun l _ => ?_
    refine SmoothMatrixCalculusAndPositivity.contDiffAt_hermForm2 (G := fun x i j => normalizedWeightMatrix c x i j) hSmooth ?_
    refine contDiffAt_pi.2 fun i => ?_
    exact ContDiffAt.sum fun k _ => (hAction4 l k).mul (heval _)
  exact hsum.div hSqAux (normSq_ne_zero hy)

private def weightedDiskPotential (σ : Fin R → Fin N → MvPolynomial (Fin N) ℂ)
    (c : Fin R → Fin R → MvPolynomial (Fin N × Fin N) ℂ) (β : ℕ) (q : ℂ × ComplexVec N) : ℝ :=
  ‖q.1‖ ^ 2 * (normSq2 q.2 ^ β * curvatureDensity σ c q.2)

private theorem contDiffAt_weightedDiskPotential (σ : Fin R → Fin N → MvPolynomial (Fin N) ℂ)
    (c : Fin R → Fin R → MvPolynomial (Fin N × Fin N) ℂ) (β : ℕ) {q : ℂ × ComplexVec N} (hq : q.2 ≠ 0) :
    ContDiffAt ℝ 2 (weightedDiskPotential σ c β) q := by
  have h1 : ContDiffAt ℝ 2 (fun q : ℂ × ComplexVec N => ‖q.1‖ ^ 2) q :=
    (contDiff_norm_sq ℝ).contDiffAt.comp q contDiffAt_fst
  have h2 : ContDiffAt ℝ 2 (fun q : ℂ × ComplexVec N => normSq2 q.2 ^ β) q :=
    (SmoothMatrixCalculusAndPositivity.contDiff_normSq5.contDiffAt.comp q contDiffAt_snd).pow β
  have h3 : ContDiffAt ℝ 2 (fun q : ℂ × ComplexVec N => curvatureDensity σ c q.2) q :=
    (contDiffAt_curvatureDensity σ c hq).comp q contDiffAt_snd
  exact h1.mul (h2.mul h3)

private theorem weightedDiskPotential_smul {e : ℕ} {σ : Fin R → Fin N → MvPolynomial (Fin N) ℂ}
    (hσ : ∀ i l, (σ i l).IsHomogeneous e) (c : Fin R → Fin R → MvPolynomial (Fin N × Fin N) ℂ) (b : ℕ)
    {a : ℂ} (ha : a ≠ 0) (w : ℂ) (y : ComplexVec N) :
    weightedDiskPotential σ c (b + 1) (w, a • y) = (‖a‖ ^ 2) ^ (b + e) * weightedDiskPotential σ c (b + 1) (w, y) := by
  simp only [weightedDiskPotential, lossWeight_smul hσ c ha, normSq_smul6]
  have ha' : ‖a‖ ≠ 0 := norm_ne_zero_iff.2 ha
  field_simp
  ring

private theorem isCompact_disk_prod_unitSphere :
    IsCompact (closedBall (0 : ℂ) 1 ×ˢ {y : ComplexVec N | normSq2 y = 1}) := by
  refine (isCompact_closedBall 0 1).prod (Metric.isCompact_of_isClosed_isBounded ?_ ?_)
  · exact isClosed_eq (SmoothMatrixCalculusAndPositivity.contDiff_normSq5 (n := 0)).continuous continuous_const
  · refine (Metric.isBounded_closedBall (x := (0 : ComplexVec N)) (r := 1)).subset fun y hy => ?_
    rw [mem_closedBall, dist_zero_right]
    have h := norm_sq_le_normSq y
    rw [show normSq2 y = 1 from hy] at h
    nlinarith [norm_nonneg y]

private theorem exists_levi_potential_pointwise_bound (hL : leviFormCalculus) {e : ℕ} {σ : Fin R → Fin N → MvPolynomial (Fin N) ℂ}
    (hσ : ∀ i l, (σ i l).IsHomogeneous e) (c : Fin R → Fin R → MvPolynomial (Fin N × Fin N) ℂ) (b : ℕ) :
    ∃ K ≥ 0, ∀ (X : ℂ → ComplexVec N) (z : ℂ), AnalyticAt ℂ X z → X z ≠ 0 → normSq2 (X z) ≤ 1 → ‖z‖ ≤ 1 →
      leviForm2 (fun t => ‖t‖ ^ 2 * (normSq2 (X t) ^ (b + 1) * curvatureDensity σ c (X t))) z 1 ≤
        K * (1 + normSq2 (deriv X z) / normSq2 (X z)) := by
  obtain ⟨K, hK0, hK⟩ := HyperbolicBound.levi_form_le_const_mul_sq_norm (f := weightedDiskPotential σ c (b + 1)) isCompact_disk_prod_unitSphere
    fun q hq => contDiffAt_weightedDiskPotential σ c (b + 1) fun h0 => by
      have h1 : normSq2 q.2 = 1 := hq.2
      rw [h0] at h1
      simp [normSq2] at h1
  refine ⟨K, hK0, fun X z hX hXNe hX1 hz => ?_⟩
  set ν := normSq2 (X z) with hν
  have hSignBound : 0 < ν := lt_of_le_of_ne (Finset.sum_nonneg fun _ _ => by positivity) (normSq_ne_zero hXNe).symm
  have hq : 0 ≤ normSq2 (deriv X z) / ν := div_nonneg (Finset.sum_nonneg fun _ _ => by positivity) hSignBound.le
  set a : ℂ := (((Real.sqrt ν)⁻¹ : ℝ) : ℂ) with ha
  have hnorm : ‖a‖ ^ 2 * ν = 1 := by
    rw [ha, Complex.norm_real, Real.norm_eq_abs, sq_abs, inv_pow, Real.sq_sqrt hSignBound.le, inv_mul_cancel₀ hSignBound.ne']
  have ha0 : a ≠ 0 := by
    intro h
    rw [h, norm_zero] at hnorm
    simp at hnorm
  set Y : ℂ → ℂ × ComplexVec N := fun t => (t, a • X t) with hY
  have hFun : (fun t => ‖t‖ ^ 2 * (normSq2 (X t) ^ (b + 1) * curvatureDensity σ c (X t))) =
      (fun x => ν ^ (b + e) * x) ∘ (weightedDiskPotential σ c (b + 1) ∘ Y) := by
    funext t
    simp only [Function.comp, hY, weightedDiskPotential_smul hσ c b ha0]
    rw [show ν ^ (b + e) * ((‖a‖ ^ 2) ^ (b + e) * weightedDiskPotential σ c (b + 1) (t, X t)) =
        weightedDiskPotential σ c (b + 1) (t, X t) by rw [← mul_assoc, ← mul_pow, mul_comm ν, hnorm, one_pow, one_mul]]
    simp only [weightedDiskPotential]
  have hYAnalytic : AnalyticAt ℂ Y z := analyticAt_id.prod ((analyticAt_const (v := a)).smul hX)
  have hNegQuotNe : (Y z).2 ≠ 0 := smul_ne_zero ha0 hXNe
  have hSmoothAt : ContDiffAt ℝ 2 (weightedDiskPotential σ c (b + 1)) (Y z) := contDiffAt_weightedDiskPotential σ c (b + 1) hNegQuotNe
  have hcomp : ContDiffAt ℝ 2 (weightedDiskPotential σ c (b + 1) ∘ Y) z :=
    hSmoothAt.comp z (hYAnalytic.contDiffAt.restrict_scalars ℝ)
  have hχ : ContDiffAt ℝ 2 (fun x : ℝ => ν ^ (b + e) * x) ((weightedDiskPotential σ c (b + 1) ∘ Y) z) :=
    contDiffAt_const.mul contDiffAt_id
  rw [hFun, hL.2.2.1 ℂ _ _ z 1 hcomp hχ, hL.2.1 ℂ (ℂ × ComplexVec N) _ Y z 1 hSmoothAt hYAnalytic]
  have hd : deriv (fun x : ℝ => ν ^ (b + e) * x) = fun _ => ν ^ (b + e) := by
    funext x
    simp
  have hderiv : fderiv ℂ Y z 1 = (1, a • deriv X z) := by
    have h : HasDerivAt Y (1, a • deriv X z) z :=
      (hasDerivAt_id z).prodMk (hX.differentiableAt.hasDerivAt.const_smul a)
    rw [h.hasFDerivAt.fderiv]
    simp
  rw [hd, hderiv]
  simp only [deriv_const', zero_mul, add_zero]
  have hmem : Y z ∈ closedBall (0 : ℂ) 1 ×ˢ {y : ComplexVec N | normSq2 y = 1} := by
    refine ⟨by simpa using hz, ?_⟩
    show normSq2 (a • X z) = 1
    rw [normSq_smul6, hnorm]
  have hComp2 := (abs_le.1 (hK (Y z) hmem (1, a • deriv X z))).2
  have hWitness : ‖((1 : ℂ), a • deriv X z)‖ ^ 2 ≤ 1 + normSq2 (deriv X z) / ν := by
    rw [Prod.norm_def]
    have h1 : ‖a • deriv X z‖ ^ 2 ≤ normSq2 (deriv X z) / ν := by
      refine (norm_sq_le_normSq _).trans ?_
      have h2 : ‖a‖ ^ 2 * normSq2 (deriv X z) * ν = normSq2 (deriv X z) := by rw [mul_right_comm, hnorm, one_mul]
      rw [normSq_smul6, le_div_iff₀ hSignBound, h2]
    rcases le_total ‖(1 : ℂ)‖ ‖a • deriv X z‖ with h | h
    · rw [max_eq_right h]
      linarith [hq]
    · rw [max_eq_left h]
      simp only [norm_one, one_pow]
      linarith [hq]
  have hPowBound8 : ν ^ (b + e) ≤ 1 := pow_le_one₀ hSignBound.le hX1
  have hPowNonneg9 : 0 ≤ ν ^ (b + e) := by positivity
  have hR : 0 ≤ K * (1 + normSq2 (deriv X z) / ν) :=
    mul_nonneg hK0 (by linarith [hq])
  calc ν ^ (b + e) * leviForm2 (weightedDiskPotential σ c (b + 1)) (Y z) (1, a • deriv X z)
      ≤ ν ^ (b + e) * (K * (1 + normSq2 (deriv X z) / ν)) :=
        mul_le_mul_of_nonneg_left (hComp2.trans (mul_le_mul_of_nonneg_left hWitness hK0)) hPowNonneg9
    _ ≤ K * (1 + normSq2 (deriv X z) / ν) := by nlinarith

private theorem integrableOn_leviForm {u : ℂ → ℝ} (hu : ∀ z ∈ closedBall (0 : ℂ) 1, ContDiffAt ℝ 2 u z) :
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

theorem integral_levi_potential_le (hL : leviFormCalculus) {e : ℕ} (σ : Fin R → Fin N → MvPolynomial (Fin N) ℂ)
    (hσ : ∀ i l, (σ i l).IsHomogeneous e) (c : Fin R → Fin R → MvPolynomial (Fin N × Fin N) ℂ) {β : ℕ}
    (hβ : 1 ≤ β) : ∃ A, ∀ X : ℂ → ComplexVec N, AnalyticOnNhd ℂ X (closedBall 0 1) →
      (∀ z ∈ closedBall (0 : ℂ) 1, X z ≠ 0 ∧ normSq2 (X z) ≤ 1) →
        ∫ z in ball (0 : ℂ) 1, leviForm2 (fun t => ‖t‖ ^ 2 * (normSq2 (X t) ^ β * curvatureDensity σ c (X t))) z 1 ≤
          A * (1 + diskEnergy X) := by
  obtain ⟨b, rfl⟩ : ∃ b, β = b + 1 := ⟨β - 1, by omega⟩
  obtain ⟨K, hK0, hK⟩ := exists_levi_potential_pointwise_bound hL hσ c b
  refine ⟨K * ((volume (ball (0 : ℂ) 1)).toReal + 1), fun X hX hXZero => ?_⟩
  have hNormCont : Continuous (normSq2 : ComplexVec N → ℝ) := (SmoothMatrixCalculusAndPositivity.contDiff_normSq5 (n := 0)).continuous
  have hfc : ContinuousOn (fun z => normSq2 (deriv X z) / normSq2 (X z)) (closedBall 0 1) := by
    intro z hz
    have h1 : ContinuousAt (fun z => normSq2 (deriv X z)) z := hNormCont.continuousAt.comp (hX z hz).deriv.continuousAt
    have h2 : ContinuousAt (fun z => normSq2 (X z)) z := hNormCont.continuousAt.comp (hX z hz).continuousAt
    exact (h1.div h2 (normSq_ne_zero (hXZero z hz).1)).continuousWithinAt
  have hfi : IntegrableOn (fun z => normSq2 (deriv X z) / normSq2 (X z)) (ball 0 1) :=
    (hfc.integrableOn_compact (isCompact_closedBall 0 1)).mono_set ball_subset_closedBall
  have hG : ∀ z ∈ closedBall (0 : ℂ) 1,
      ContDiffAt ℝ 2 (fun t => ‖t‖ ^ 2 * (normSq2 (X t) ^ (b + 1) * curvatureDensity σ c (X t))) z := fun z hz =>
    (contDiffAt_weightedDiskPotential σ c (b + 1) (hXZero z hz).1).comp z
      ((analyticAt_id.prod (hX z hz)).contDiffAt.restrict_scalars ℝ)
  have hWeightI : IntegrableOn (fun _ : ℂ => (1 : ℝ)) (ball 0 1) := integrableOn_const measure_ball_lt_top.ne
  have hE : 0 ≤ diskEnergy X := setIntegral_nonneg measurableSet_ball fun _ _ =>
    div_nonneg (Finset.sum_nonneg fun _ _ => by positivity) (Finset.sum_nonneg fun _ _ => by positivity)
  have hV : 0 ≤ (volume (ball (0 : ℂ) 1)).toReal := ENNReal.toReal_nonneg
  calc ∫ z in ball (0 : ℂ) 1, leviForm2 (fun t => ‖t‖ ^ 2 * (normSq2 (X t) ^ (b + 1) * curvatureDensity σ c (X t))) z 1
      ≤ ∫ z in ball (0 : ℂ) 1, K * (1 + normSq2 (deriv X z) / normSq2 (X z)) := by
        refine setIntegral_mono_on (integrableOn_leviForm hG) ((hWeightI.add hfi).const_mul K) measurableSet_ball
          fun z hz => hK X z (hX z (ball_subset_closedBall hz)) (hXZero z (ball_subset_closedBall hz)).1
            (hXZero z (ball_subset_closedBall hz)).2 ?_
        simpa using (mem_ball_zero_iff.1 hz).le
    _ = K * ((volume (ball (0 : ℂ) 1)).toReal + diskEnergy X) := by
        rw [integral_const_mul, integral_add hWeightI hfi]
        simp [diskEnergy, Measure.real]
    _ ≤ K * ((volume (ball (0 : ℂ) 1)).toReal + 1) * (1 + diskEnergy X) := by
        rw [mul_assoc]
        refine mul_le_mul_of_nonneg_left ?_ hK0
        nlinarith

end ArithmeticCore.Hyperbolic2.LossWeightLeviIntegralBound
