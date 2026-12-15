/- Reading edition
Derives a logarithmic Levi lower bound from a frame certificate and uses such a bound to
compare restricted weights with squared matrix norms throughout the closed disc.
-/

import P.Hyperbolicity.A.AnalyticImplicationsForPeriodWeights
import P.Hyperbolicity.P.PolynomialFrameWeightRestriction
import P.Hyperbolicity.P.ProjectiveLossWeightDefinition
import P.Hyperbolicity.U.UnitDiscLeviMaximumPrinciple
import P.Hyperbolicity.N.NormalizedPolynomialWeightRegularity
import P.Hyperbolicity.U.UniformLogFrameLeviLowerBound

noncomputable section

open MeasureTheory Metric Set Filter Topology Complex
open scoped ContDiff ComplexOrder

namespace ArithmeticCore.Hyperbolic2.RestrictedWeightLeviBounds

open FrameWeightRestriction LossWeightDefinitions

variable {N n R : ℕ}


private theorem analytic_at_mv_polynomial_eval8 {ι : Type} [Fintype ι] {g : ℂ → ι → ℂ} {t : ℂ} (hg : AnalyticAt ℂ g t)
    (p : MvPolynomial ι ℂ) : AnalyticAt ℂ (fun s => MvPolynomial.eval (g s) p) t := by
  induction p using MvPolynomial.induction_on with
  | C a => simpa using analyticAt_const
  | add p q hp hq =>
    simp only [map_add]
    exact hp.add hq
  | mul_X p i hp =>
    simp only [map_mul, MvPolynomial.eval_X]
    exact hp.mul (analyticAt_pi_iff.1 hg i)

private theorem analytic_at_matrix_det {k : ℕ} {M : ℂ → Matrix (Fin k) (Fin k) ℂ} {t : ℂ}
    (h : ∀ i j, AnalyticAt ℂ (fun s => M s i j) t) : AnalyticAt ℂ (fun s => (M s).det) t := by
  simp only [Matrix.det_apply']
  exact Finset.analyticAt_fun_sum _ fun σ _ => analyticAt_const.mul (Finset.analyticAt_fun_prod _ fun i _ => h _ _)

private theorem analytic_at_matrix_inv_apply {k : ℕ} {M : ℂ → Matrix (Fin k) (Fin k) ℂ} {t : ℂ}
    (h : ∀ i j, AnalyticAt ℂ (fun s => M s i j) t) (hd : (M t).det ≠ 0) (i j : Fin k) :
    AnalyticAt ℂ (fun s => (M s)⁻¹ i j) t := by
  simp only [Matrix.inv_def, Ring.inverse_eq_inv', Matrix.smul_apply, smul_eq_mul, Matrix.adjugate_apply]
  refine ((analytic_at_matrix_det h).inv hd).mul (analytic_at_matrix_det fun a b => ?_)
  by_cases hab : a = j
  · simp only [hab, Matrix.updateRow_self]
    exact analyticAt_const
  · simp only [Matrix.updateRow_ne hab]
    exact h a b

private theorem cont_diff_norm_sq3 {k : ℕ} {m : WithTop ℕ∞} : ContDiff ℝ m (normSq2 : ComplexVec k → ℝ) := by
  unfold normSq2
  exact ContDiff.sum fun i _ => (contDiff_norm_sq ℝ).comp (contDiff_apply ℝ ℂ i)

private theorem norm_sq_pos4 {k : ℕ} {v : ComplexVec k} (hWitness : v ≠ 0) : 0 < normSq2 v := by
  obtain ⟨i, hi⟩ := Function.ne_iff.1 hWitness
  have : 0 < ‖v i‖ ^ 2 := pow_pos (norm_pos_iff.2 hi) 2
  exact lt_of_lt_of_le this (Finset.single_le_sum (f := fun i => ‖v i‖ ^ 2) (fun i _ => by positivity)
    (Finset.mem_univ i))

private theorem quad_form_conj_transpose_mul_mul {m k : ℕ} (S : Matrix (Fin m) (Fin k) ℂ) (M : Matrix (Fin m) (Fin m) ℂ)
    (x : ComplexVec k) : realQuadraticForm (S.conjTranspose * M * S) x = realQuadraticForm M (S.mulVec x) := by
  unfold realQuadraticForm
  rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec, ← Matrix.star_mulVec]

private theorem quad_form_conj_transpose_mul_self {k : ℕ} (U : Matrix (Fin k) (Fin k) ℂ) (x : ComplexVec k) :
    realQuadraticForm (U.conjTranspose * U) x = normSq2 (U.mulVec x) := by
  have h := quad_form_conj_transpose_mul_mul U 1 x
  rw [Matrix.mul_one] at h
  rw [h]
  unfold realQuadraticForm normSq2
  simp only [Matrix.one_mulVec, dotProduct, Pi.star_apply, Complex.star_def, Complex.conj_mul', Complex.re_sum]
  norm_cast

private theorem quad_form_pos_of_pos_def {k : ℕ} {M : Matrix (Fin k) (Fin k) ℂ} (hM : M.PosDef) {x : ComplexVec k} (hx : x ≠ 0) :
    0 < realQuadraticForm M x :=
  (Complex.pos_iff.1 (hM.dotProduct_mulVec_pos hx)).1

private theorem levi_form_add8 {u w : ℂ → ℝ} {z : ℂ} (hu : ContDiffAt ℝ 2 u z) (hw : ContDiffAt ℝ 2 w z) :
    leviForm2 (fun x => u x + w x) z 1 = leviForm2 u z 1 + leviForm2 w z 1 := by
  have hFderivEq2 : fderiv ℝ (fun x => u x + w x) =ᶠ[𝓝 z] fderiv ℝ u + fderiv ℝ w := by
    filter_upwards [hu.eventually (by simp), hw.eventually (by simp)] with x hDiffU hwx
    exact fderiv_add (hDiffU.differentiableAt (by norm_num)) (hwx.differentiableAt (by norm_num))
  have hdu : DifferentiableAt ℝ (fderiv ℝ u) z := (hu.fderiv_right (m := 1) (by norm_num)).differentiableAt (by norm_num)
  have hDiffAt : DifferentiableAt ℝ (fderiv ℝ w) z := (hw.fderiv_right (m := 1) (by norm_num)).differentiableAt (by norm_num)
  unfold leviForm2
  rw [hFderivEq2.fderiv_eq, fderiv_add hdu hDiffAt]
  simp only [add_apply]
  ring

private theorem levi_form_const_mul5 (a : ℝ) {u : ℂ → ℝ} {z : ℂ} (hu : ContDiffAt ℝ 2 u z) :
    leviForm2 (fun x => a * u x) z 1 = a * leviForm2 u z 1 := by
  have hFderivEq2 : fderiv ℝ (fun x => a * u x) =ᶠ[𝓝 z] a • fderiv ℝ u := by
    filter_upwards [hu.eventually (by simp)] with x hDiffU
    exact fderiv_const_mul (hDiffU.differentiableAt (by norm_num)) a
  have hdu : DifferentiableAt ℝ (fderiv ℝ u) z := (hu.fderiv_right (m := 1) (by norm_num)).differentiableAt (by norm_num)
  unfold leviForm2
  rw [hFderivEq2.fderiv_eq, fderiv_const_smul hdu]
  simp only [smul_apply, smul_eq_mul]
  ring

private theorem cont_diff_at_quad_form {k : ℕ} {M : ℂ → Matrix (Fin k) (Fin k) ℂ} {v : ℂ → ComplexVec k} {t : ℂ}
    {m : WithTop ℕ∞} (hM : ∀ i j, ContDiffAt ℝ m (fun s => M s i j) t) (hWitness : ∀ i, ContDiffAt ℝ m (fun s => v s i) t) :
    ContDiffAt ℝ m (fun s => realQuadraticForm (M s) (v s)) t := by
  have h : ContDiffAt ℝ m (fun s => ∑ i, star (v s i) * ∑ j, M s i j * v s j) t :=
    ContDiffAt.sum fun i _ => ((Complex.conjCLE.contDiff.contDiffAt).comp t (hWitness i)).mul
      (ContDiffAt.sum fun j _ => (hM i j).mul (hWitness j))
  exact Complex.reCLM.contDiff.contDiffAt.comp t h

theorem exists_log_quad_form_levi_lower_bound (gramExists : GramExistenceAndDeterminantChange) (hIdempotence3 : ConeGeometry3) (initialBase2 : LogHermitianFormLeviLowerBound) {C : MetricCone3 N n} {δ : ℝ}
    {φ : ComplexVec N → ℝ} {e : ℕ} {σ : Fin R → Fin N → MvPolynomial (Fin N) ℂ}
    {c : Fin R → Fin R → MvPolynomial (Fin N × Fin N) ℂ} (hc : C.isFrameCertificate δ φ e σ c) :
    ∃ β : ℕ, 1 ≤ β ∧ ∀ (X : ℂ → ComplexVec N) (η : ℂ → ComplexVec R) (z : ℂ), AnalyticAt ℂ X z → AnalyticAt ℂ η z →
      η z ≠ 0 → X z ∈ C.periodPoints2 →
        -(β : ℝ) * projectiveMetricSq (X z) (deriv X z) ≤ leviForm2 (fun t => Real.log (realQuadraticForm (normalizedWeightMatrix c (X t)) (η t))) z 1 := by
  obtain ⟨b, hbPos, hb⟩ := LogFrameLeviBound.exists_uniform_log_frame_levi_bound hIdempotence3 initialBase2 hc
  refine ⟨⌈b⌉₊ + 1, le_add_self, fun X η z hX hη hEtaNe8 hZSpec => le_trans ?_ (hb X η z hX hη hEtaNe8 hZSpec)⟩
  have hf : 0 ≤ projectiveMetricSq (X z) (deriv X z) := (((gramExists N 0).2 (X z) hZSpec.1).2 (deriv X z)).2.1
  have : b ≤ ((⌈b⌉₊ + 1 : ℕ) : ℝ) := by push_cast; linarith [Nat.le_ceil b]
  nlinarith

theorem weighted_quad_form_le_norm_sq_mul_vec (hL : leviFormCalculus) (hG : diskGreenFormulas) (gramExists : GramExistenceAndDeterminantChange) {C : Cone N n}
    {σ : Fin R → Fin N → MvPolynomial (Fin N) ℂ} {c : Fin R → Fin R → MvPolynomial (Fin N × Fin N) ℂ} {β : ℕ}
    (hβ : ∀ (X : ℂ → ComplexVec N) (η : ℂ → ComplexVec R) (z : ℂ), AnalyticAt ℂ X z → AnalyticAt ℂ η z →
      η z ≠ 0 → X z ∈ C.periodPoints2 →
        -(β : ℝ) * projectiveMetricSq (X z) (deriv X z) ≤ leviForm2 (fun t => Real.log (realQuadraticForm (normalizedWeightMatrix c (X t)) (η t))) z 1)
    {T : ℝ} {X : ℂ → ComplexVec N} {B : ℂ → Fin n → ComplexVec N} {L : ℂ → Fin (n + 1) → ComplexVec N}
    (hX : C.IsBoundedDualFrame T X B L) (hX1 : ∀ z ∈ sphere (0 : ℂ) 1, normSq2 (X z) = 1)
    (hpd : ∀ z ∈ closedBall (0 : ℂ) 1, (Matrix.of (restrictedWeightMatrix σ c L X z)).PosDef)
    {U : ℂ → Fin n → Fin n → ℂ} (hU : AnalyticOnNhd ℂ U (closedBall 0 1))
    (hDetNe38 : ∀ z ∈ closedBall (0 : ℂ) 1, (Matrix.of (U z)).det ≠ 0)
    (hGramEq13 : ∀ z ∈ sphere (0 : ℂ) 1,
      (Matrix.of (U z)).conjTranspose * Matrix.of (U z) = Matrix.of (restrictedWeightMatrix σ c L X z)) :
    ∀ z ∈ closedBall (0 : ℂ) 1, ∀ w,
      normSq2 (X z) ^ β * realQuadraticForm (Matrix.of (restrictedWeightMatrix σ c L X z)) w ≤ normSq2 ((Matrix.of (U z)).mulVec w) := by
  intro z₀ hz₀ w
  by_cases hw : w = 0
  · subst hw
    simp [realQuadraticForm, normSq2]
  have hunit : ∀ t ∈ closedBall (0 : ℂ) 1, IsUnit (Matrix.of (U t)).det := fun t ht =>
    isUnit_iff_ne_zero.2 (hDetNe38 t ht)
  set V : ComplexVec n := (Matrix.of (U z₀)).mulVec w with hV
  have hV0 : V ≠ 0 := by
    intro h0
    apply hw
    have h1 := congrArg (fun v => ((Matrix.of (U z₀))⁻¹).mulVec v) h0
    simpa [hV, Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul _ (hunit z₀ hz₀)] using h1
  set η : ℂ → ComplexVec R := fun t => (evalPairingMatrix σ L X t).mulVec (((Matrix.of (U t))⁻¹).mulVec V) with hη
  have hXMem : ∀ t ∈ closedBall (0 : ℂ) 1, X t ∈ C.periodPoints2 := fun t ht => (hX.1 t ht).1.1
  have hXNe2 : ∀ t ∈ closedBall (0 : ℂ) 1, X t ≠ 0 := fun t ht => (hXMem t ht).1
  have hNormPos2 : ∀ t ∈ closedBall (0 : ℂ) 1, 0 < normSq2 (X t) := fun t ht => norm_sq_pos4 (hXNe2 t ht)
  have hMulVecNe : ∀ t ∈ closedBall (0 : ℂ) 1, ((Matrix.of (U t))⁻¹).mulVec V ≠ 0 := by
    intro t ht h0
    apply hV0
    have h1 := congrArg (fun v => (Matrix.of (U t)).mulVec v) h0
    simpa [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ (hunit t ht)] using h1
  have hq : ∀ t, realQuadraticForm (normalizedWeightMatrix c (X t)) (η t) =
      realQuadraticForm (Matrix.of (restrictedWeightMatrix σ c L X t)) (((Matrix.of (U t))⁻¹).mulVec V) := fun t =>
    (quad_form_conj_transpose_mul_mul _ _ _).symm
  have hNormPos : ∀ t ∈ closedBall (0 : ℂ) 1, 0 < realQuadraticForm (normalizedWeightMatrix c (X t)) (η t) := fun t ht => by
    rw [hq]
    exact quad_form_pos_of_pos_def (hpd t ht) (hMulVecNe t ht)
  have hXAnalytic : ∀ t ∈ closedBall (0 : ℂ) 1, AnalyticAt ℂ X t := fun t ht => hX.2.1.1 t ht
  have hLAnalytic : ∀ t ∈ closedBall (0 : ℂ) 1, AnalyticAt ℂ L t := fun t ht => hX.2.2.2.1 t ht
  have hUAnalytic : ∀ t ∈ closedBall (0 : ℂ) 1, ∀ i j, AnalyticAt ℂ (fun s => Matrix.of (U s) i j) t := fun t ht i j =>
    analyticAt_pi_iff.1 (analyticAt_pi_iff.1 (hU t ht) i) j
  have hEtaAnalytic : ∀ t ∈ closedBall (0 : ℂ) 1, AnalyticAt ℂ η t := by
    intro t ht
    refine analyticAt_pi_iff.2 fun i => ?_
    simp only [Matrix.mulVec, dotProduct, evalPairingMatrix, Matrix.of_apply]
    refine Finset.analyticAt_fun_sum _ fun a _ => AnalyticAt.mul ?_
      (Finset.analyticAt_fun_sum _ fun b _ => (analytic_at_matrix_inv_apply (hUAnalytic t ht) (hDetNe38 t ht) a b).mul analyticAt_const)
    exact Finset.analyticAt_fun_sum _ fun k _ =>
      (analyticAt_pi_iff.1 (analyticAt_pi_iff.1 (hLAnalytic t ht) a.succ) k).mul (analytic_at_mv_polynomial_eval8 (hXAnalytic t ht) _)
  have hXC : ∀ t ∈ closedBall (0 : ℂ) 1, ContDiffAt ℝ ∞ X t := fun t ht =>
    (hXAnalytic t ht).contDiffAt.restrict_scalars ℝ
  have hContDiff : ∀ t ∈ closedBall (0 : ℂ) 1, ContDiffAt ℝ 2 (fun s => realQuadraticForm (normalizedWeightMatrix c (X s)) (η s)) t := by
    intro t ht
    have hMatrixSmooth : ContDiffAt ℝ ∞ (fun s => fun i j => normalizedWeightMatrix c (X s) i j) t :=
      ((PolynomialWeightRegularity.contDiffOn_weight_matrix c).contDiffAt (isOpen_compl_singleton.mem_nhds (hXNe2 t ht))).comp t (hXC t ht)
    refine (cont_diff_at_quad_form (M := fun s => normalizedWeightMatrix c (X s)) (fun i j => contDiffAt_pi.1 (contDiffAt_pi.1 hMatrixSmooth i) j)
      fun i => contDiffAt_pi.1 ((hEtaAnalytic t ht).contDiffAt.restrict_scalars ℝ) i).of_le ?_
    norm_num
  have hNormSmooth : ∀ t ∈ closedBall (0 : ℂ) 1, ContDiffAt ℝ 2 (fun s => normSq2 (X s)) t := fun t ht =>
    cont_diff_norm_sq3.contDiffAt.comp t ((hXC t ht).of_le (by norm_num))
  set u : ℂ → ℝ := fun s => Real.log (realQuadraticForm (normalizedWeightMatrix c (X s)) (η s)) + (β : ℝ) * Real.log (normSq2 (X s)) with hu
  have hUSmooth : ∀ t ∈ closedBall (0 : ℂ) 1, ContDiffAt ℝ 2 u t := fun t ht =>
    ((hContDiff t ht).log (hNormPos t ht).ne').add (contDiffAt_const.mul ((hNormSmooth t ht).log (hNormPos2 t ht).ne'))
  have hLaplaceNonneg : ∀ t ∈ ball (0 : ℂ) 1, 0 ≤ leviForm2 u t 1 := by
    intro t ht
    have ht' := ball_subset_closedBall ht
    have h1 := (hContDiff t ht').log (hNormPos t ht').ne'
    have h2 := (hNormSmooth t ht').log (hNormPos2 t ht').ne'
    rw [hu, levi_form_add8 h1 (contDiffAt_const.mul h2), levi_form_const_mul5 _ h2]
    have hLogMassEq : leviForm2 (fun s => Real.log (normSq2 (X s))) t 1 = projectiveMetricSq (X t) (deriv X t) := by
      have hf : ContDiffAt ℝ 2 (fun y : ComplexVec N => Real.log (normSq2 y)) (X t) :=
        cont_diff_norm_sq3.contDiffAt.log (hNormPos2 t ht').ne'
      have h3 := hL.2.1 ℂ (ComplexVec N) (fun y => Real.log (normSq2 y)) X t 1 hf (hXAnalytic t ht')
      rw [show (fun s => Real.log (normSq2 (X s))) = (fun y : ComplexVec N => Real.log (normSq2 y)) ∘ X from rfl, h3]
      exact (((gramExists N 0).2 (X t) (hXNe2 t ht')).2 (deriv X t)).1
    rw [hLogMassEq]
    have hEtaNe8 : η t ≠ 0 := by
      intro h0
      have h4 := hNormPos t ht'
      rw [h0] at h4
      simp [realQuadraticForm] at h4
    have h5 := hβ X η t (hXAnalytic t ht') (hEtaAnalytic t ht') hEtaNe8 (hXMem t ht')
    linarith
  have hBoundarySphere : ∀ t ∈ sphere (0 : ℂ) 1, u t ≤ Real.log (normSq2 V) := by
    intro t ht
    have ht' := sphere_subset_closedBall ht
    simp only [hu]
    rw [hq, ← hGramEq13 t ht, quad_form_conj_transpose_mul_self, Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ (hunit t ht'),
      Matrix.one_mulVec, hX1 t ht, Real.log_one, mul_zero, add_zero]
  have hmax := DiscLeviMaximumPrinciple.le_on_closedDisc_of_levi_nonneg hL hG hUSmooth hLaplaceNonneg hBoundarySphere z₀ hz₀
  have hw' : ((Matrix.of (U z₀))⁻¹).mulVec V = w := by
    rw [hV, Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul _ (hunit z₀ hz₀), Matrix.one_mulVec]
  have hqz := hq z₀
  rw [hw'] at hqz
  have hpos := hNormPos z₀ hz₀
  rw [hqz] at hpos
  have hLogBound : Real.log (realQuadraticForm (Matrix.of (restrictedWeightMatrix σ c L X z₀)) w) + (β : ℝ) * Real.log (normSq2 (X z₀)) ≤
      Real.log (normSq2 V) := by
    have huEq : u z₀ = Real.log (realQuadraticForm (normalizedWeightMatrix c (X z₀)) (η z₀)) + (β : ℝ) * Real.log (normSq2 (X z₀)) := rfl
    rw [huEq, hqz] at hmax
    exact hmax
  have hVNormPos : 0 < normSq2 V := norm_sq_pos4 hV0
  have hPowPos : 0 < normSq2 (X z₀) ^ β := pow_pos (hNormPos2 z₀ hz₀) β
  rw [← Real.log_pow, ← Real.log_mul hpos.ne' hPowPos.ne'] at hLogBound
  have h7 := (Real.log_le_log_iff (mul_pos hpos hPowPos) hVNormPos).1 hLogBound
  linarith

end ArithmeticCore.Hyperbolic2.RestrictedWeightLeviBounds
