/- Reading edition
Proves that real analyticity is preserved by conjugation, sums and polynomial evaluation.
Shows restricted coordinate maps are injective, so the pulled-back certificate matrix is
analytic and positive definite on the disc.
-/

import P.Hyperbolicity.R.RestrictedFrameMatrices
import P.Hyperbolicity.N.NormalizedPolynomialWeightRegularity

noncomputable section

open MeasureTheory Metric Set Filter Topology Complex
open scoped ContDiff ComplexOrder

namespace ArithmeticCore.Hyperbolic2.Log2.CertificateMatrixRegularity

open ArithmeticCore.Hyperbolic2.FrameWeightRestriction (normalizedWeightMatrix)
open ArithmeticCore.Hyperbolic2.PolynomialWeightRegularity ArithmeticCore.Hyperbolic2.Log2.RestrictedFrameMatrices

variable {N n : ℕ}

private theorem analyticAt_star {f : ℂ → ℂ} {z : ℂ} (hf : AnalyticAt ℝ f z) :
    AnalyticAt ℝ (fun t => star (f t)) z := by
  have h := (Complex.conjCLE.toContinuousLinearMap.analyticAt (f z)).comp hf
  convert h using 1
  funext t
  simp

private theorem analyticAt_finset_sum {ι : Type} (s : Finset ι) {f : ι → ℂ → ℂ} {z : ℂ}
    (hf : ∀ i ∈ s, AnalyticAt ℝ (f i) z) : AnalyticAt ℝ (fun t => ∑ i ∈ s, f i t) z := by
  have h := Finset.analyticAt_sum s hf
  simpa [Finset.sum_fn] using h

private theorem analyticAt_real_mvPolynomial_eval_comp {ι : Type} {g : ι → ℂ → ℂ} {z : ℂ} (hg : ∀ i, AnalyticAt ℝ (g i) z)
    (p : MvPolynomial ι ℂ) : AnalyticAt ℝ (fun t => MvPolynomial.eval (fun i => g i t) p) z := by
  induction p using MvPolynomial.induction_on with
  | C a => simpa using (analyticAt_const : AnalyticAt ℝ (fun _ : ℂ => a) z)
  | add p q hp hq => simpa using hp.fun_add hq
  | mul_X p i hp => simpa using hp.fun_mul (hg i)

private theorem ofReal_sq_norm_eq_sum_mul_star (y : ComplexVec N) : ((normSq2 y : ℝ) : ℂ) = ∑ l, y l * star (y l) := by
  simp only [normSq2, Complex.ofReal_sum, Complex.ofReal_pow]
  refine Finset.sum_congr rfl fun l _ => ?_
  rw [Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq, Complex.ofReal_pow]

private theorem normSq_smul (a : ℂ) (y : ComplexVec N) : normSq2 (a • y) = ‖a‖ ^ 2 * normSq2 y := by
  simp only [normSq2, Pi.smul_apply, smul_eq_mul, norm_mul, mul_pow, Finset.mul_sum]

private theorem normSq_pos2 {y : ComplexVec N} (hy : y ≠ 0) : 0 < normSq2 y := by
  obtain ⟨i, hi⟩ := Function.ne_iff.mp hy
  exact Finset.sum_pos' (fun j _ => by positivity) ⟨i, Finset.mem_univ _, by positivity⟩

private theorem exists_rescale_unit_sq_norm {y : ComplexVec N} (hy : y ≠ 0) :
    ∃ r : ℝ, 0 < r ∧ normSq2 (((r⁻¹ : ℝ) : ℂ) • y) = 1 := by
  have hp := normSq_pos2 hy
  refine ⟨Real.sqrt (normSq2 y), Real.sqrt_pos.mpr hp, ?_⟩
  rw [normSq_smul, Complex.norm_real, Real.norm_eq_abs, abs_inv, abs_of_pos (Real.sqrt_pos.mpr hp), inv_pow,
    Real.sq_sqrt hp.le, inv_mul_cancel₀ hp.ne']

private theorem restrictCoordinates_mulVec_injective {C : Pair N n} {T : ℝ} {X : ℂ → ComplexVec N} {c : ℂ → Fin n → ComplexVec C.R}
    {L : ℂ → Fin (n + 1) → ComplexVec C.P} (hX : C.isBoundedDiskWithDualFrame T X c L) {z : ℂ} (hz : z ∈ closedBall (0 : ℂ) 1) :
    Function.Injective (evalPairingMatrix C.value L X z).mulVec := by
  have hMatInj : ∀ w : Fin n → ℂ, (evalPairingMatrix C.value L X z).mulVec w = 0 → w = 0 := by
    intro w hw
    set ℓ : ComplexVec C.P := ∑ a, w a • L z a.succ with hEllDef
    have hℓ : ∀ i, ℓ ⬝ᵥ (fun l => MvPolynomial.eval (X z) (C.value i l)) = 0 := by
      intro i
      have hi := congrFun hw i
      simp only [Matrix.mulVec, evalPairingMatrix, dotProduct, Matrix.of_apply, Pi.zero_apply] at hi
      rw [hEllDef, sum_dotProduct]
      simp only [smul_dotProduct, smul_eq_mul]
      rw [← hi]
      refine Finset.sum_congr rfl fun a _ => ?_
      simp only [dotProduct]
      ring
    funext b
    have hEllDot : ℓ ⬝ᵥ evalFieldCombination C.value (X z) (c z b) = 0 := by
      simp only [evalFieldCombination, dotProduct, Finset.mul_sum]
      rw [Finset.sum_comm]
      refine Finset.sum_eq_zero fun i _ => ?_
      have := hℓ i
      simp only [dotProduct] at this
      calc ∑ l, ℓ l * (c z b i * MvPolynomial.eval (X z) (C.value i l))
          = c z b i * ∑ l, ℓ l * MvPolynomial.eval (X z) (C.value i l) := by
            rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ => by ring
        _ = 0 := by rw [this, mul_zero]
    have hDotDelta : ∀ a, L z a.succ ⬝ᵥ evalFieldCombination C.value (X z) (c z b) = if a = b then 1 else 0 := by
      intro a
      have h := (hX.1 z hz).2 a.succ b.succ
      simpa [Pair.valueFrame, Fin.succ_inj] using h
    rw [hEllDef, sum_dotProduct] at hEllDot
    simp only [smul_dotProduct, hDotDelta, smul_eq_mul, mul_ite, mul_one, mul_zero,
      Finset.sum_ite_eq', Finset.mem_univ, ite_true] at hEllDot
    simpa using hEllDot
  intro w w' h
  have := hMatInj (w - w') (by rw [Matrix.mulVec_sub, h, sub_self])
  exact sub_eq_zero.mp this

theorem certificate_matrix_analytic_posDef (hCone9 : ConeGeometry3) {C : MetricCone3 N n} {δ : ℝ} {φ : ComplexVec N → ℝ}
    {h : Fin C.R → Fin C.R → MvPolynomial (Fin N × Fin N) ℂ} (hc : C.isFrameCertificate δ φ h) {T : ℝ}
    {X : ℂ → ComplexVec N} {c : ℂ → Fin n → ComplexVec C.R} {L : ℂ → Fin (n + 1) → ComplexVec C.P} (hX : C.isBoundedDiskWithDualFrame T X c L) :
    AnalyticOnNhd ℝ (restrictedWeightMatrix C.value h L X) (sphere 0 1) ∧
      ∀ z ∈ closedBall (0 : ℂ) 1, (Matrix.of (restrictedWeightMatrix C.value h L X z)).PosDef := by
  have hXStep : ∀ z ∈ closedBall (0 : ℂ) 1, AnalyticAt ℂ X z := hX.2.1.1
  have haAux2 : ∀ z ∈ closedBall (0 : ℂ) 1, AnalyticAt ℂ L z := hX.2.2.2.1
  constructor
  · intro z hz
    have hzClosed : z ∈ closedBall (0 : ℂ) 1 := sphere_subset_closedBall hz
    have hCoordNondeg : ∀ l, AnalyticAt ℝ (fun t => X t l) z := fun l =>
      (((ContinuousLinearMap.proj l : ComplexVec N →L[ℂ] ℂ).analyticAt _).comp (hXStep z hzClosed)).restrictScalars
    have hLc : ∀ a l, AnalyticAt ℝ (fun t => L t a l) z := fun a l =>
      (((ContinuousLinearMap.proj l : ComplexVec C.P →L[ℂ] ℂ).analyticAt _).comp
        (((ContinuousLinearMap.proj a : (Fin (n + 1) → ComplexVec C.P) →L[ℂ] ComplexVec C.P).analyticAt _).comp
          (haAux2 z hzClosed))).restrictScalars
    have hAnalyticEntry : ∀ i a, AnalyticAt ℝ (fun t => evalPairingMatrix C.value L X t i a) z := fun i a => by
      simp only [evalPairingMatrix, Matrix.of_apply, dotProduct]
      exact analyticAt_finset_sum _ fun l _ =>
        (hLc _ l).fun_mul (analyticAt_real_mvPolynomial_eval_comp (g := fun m t => X t m) hCoordNondeg (C.value i l))
    have hSqAux : AnalyticAt ℝ (fun t => ((normSq2 (X t) : ℝ) : ℂ)) z := by
      simp only [ofReal_sq_norm_eq_sum_mul_star]
      exact analyticAt_finset_sum _ fun l _ => (hCoordNondeg l).fun_mul (analyticAt_star (hCoordNondeg l))
    have hNormCastNe : ((normSq2 (X z) : ℝ) : ℂ) ≠ 0 := by
      exact_mod_cast (normSq_pos2 (hX.1 z hzClosed).1.1).ne'
    have hPoint4 : ∀ p : Fin N × Fin N,
        AnalyticAt ℝ (fun t => X t p.1 * star (X t p.2) / ((normSq2 (X t) : ℝ) : ℂ)) z := fun p =>
      ((hCoordNondeg p.1).fun_mul (analyticAt_star (hCoordNondeg p.2))).fun_div hSqAux hNormCastNe
    have hAnalyticH : ∀ i k, AnalyticAt ℝ (fun t => normalizedWeightMatrix h (X t) i k) z := by
      intro i k
      have h := analyticAt_real_mvPolynomial_eval_comp (g := fun p t => X t p.1 * star (X t p.2) / ((normSq2 (X t) : ℝ) : ℂ)) hPoint4 (h i k)
      beta_reduce at h
      unfold normalizedWeightMatrix
      simp only [Matrix.of_apply]
      exact h
    refine AnalyticAt.pi fun a => AnalyticAt.pi fun b => ?_
    simp only [restrictedWeightMatrix, Matrix.mul_apply, Matrix.conjTranspose_apply]
    exact analyticAt_finset_sum _ fun k _ =>
      (analyticAt_finset_sum _ fun i _ => (analyticAt_star (hAnalyticEntry i a)).fun_mul (hAnalyticH i k)).fun_mul (hAnalyticEntry k b)
  · intro z hz
    have hy : X z ∈ C.periodPoints2 := (hX.1 z hz).1
    obtain ⟨r, hr, hrSpec⟩ := exists_rescale_unit_sq_norm hy.1
    have hr0 : ((r⁻¹ : ℝ) : ℂ) ≠ 0 := by exact_mod_cast (inv_pos.mpr hr).ne'
    have hu : ((r⁻¹ : ℝ) : ℂ) • X z ∈ C.periodPoints2 := (((hCone9 N n C.toCone).2.2 _ hy).1 _ hr0).1
    have hpos := (hc _ hu hrSpec).1
    have hScaledEval : normalizedWeightMatrix h (X z) = Matrix.of fun i j =>
        MvPolynomial.eval (fun p => (((r⁻¹ : ℝ) : ℂ) • X z) p.1 * star ((((r⁻¹ : ℝ) : ℂ) • X z) p.2)) (h i j) := by
      rw [← weight_matrix_smul h hr0 (X z), weight_matrix_of_sq_norm_eq_one h hrSpec]
    have hP := Matrix.PosDef.conjTranspose_mul_mul_same (hScaledEval ▸ hpos) (restrictCoordinates_mulVec_injective hX hz)
    convert hP using 1
    ext a b
    rfl

end ArithmeticCore.Hyperbolic2.Log2.CertificateMatrixRegularity
