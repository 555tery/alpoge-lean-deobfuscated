/- Reading edition
Shows that the restricted weight matrix built from a certificate and a Gaussian witness is
real analytic near the unit circle and positive definite there, given unit norm boundary
values.
-/

import P.Hyperbolicity.A.AnalyticImplicationsForPeriodWeights
import P.Hyperbolicity.P.PolynomialFrameWeightRestriction

noncomputable section

open MeasureTheory Metric Set Filter Topology Complex
open scoped ContDiff ComplexOrder

namespace ArithmeticCore.Hyperbolic2.RestrictedWeightPositivity

open FrameWeightRestriction

variable {N n : ℕ}


private theorem real_analytic_at_star {f : ℂ → ℂ} {z : ℂ} (hf : AnalyticAt ℝ f z) :
    AnalyticAt ℝ (fun t => star (f t)) z := by
  have h := (Complex.conjCLE.toContinuousLinearMap.analyticAt (f z)).comp hf
  convert h using 1
  funext t
  simp

private theorem real_analytic_at_finset_sum {ι : Type} (s : Finset ι) {f : ι → ℂ → ℂ} {z : ℂ}
    (hf : ∀ i ∈ s, AnalyticAt ℝ (f i) z) : AnalyticAt ℝ (fun t => ∑ i ∈ s, f i t) z := by
  have h := Finset.analyticAt_sum s hf
  simpa [Finset.sum_fn] using h

private theorem real_analytic_at_mv_polynomial_eval_comp {ι : Type} {g : ι → ℂ → ℂ} {z : ℂ} (hg : ∀ i, AnalyticAt ℝ (g i) z)
    (p : MvPolynomial ι ℂ) : AnalyticAt ℝ (fun t => MvPolynomial.eval (fun i => g i t) p) z := by
  induction p using MvPolynomial.induction_on with
  | C a => simpa using (analyticAt_const : AnalyticAt ℝ (fun _ : ℂ => a) z)
  | add p q hp hq => simpa using hp.fun_add hq
  | mul_X p i hp => simpa using hp.fun_mul (hg i)

private theorem of_real_sum_norm_sq_eq_sum_mul_star (y : ComplexVec N) : ((normSq2 y : ℝ) : ℂ) = ∑ l, y l * star (y l) := by
  simp only [normSq2, Complex.ofReal_sum, Complex.ofReal_pow]
  refine Finset.sum_congr rfl fun l _ => ?_
  rw [Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq, Complex.ofReal_pow]

theorem restrictedWeight_analytic_posDef {C : MetricCone3 N n} {δ : ℝ} {φ : ComplexVec N → ℝ} {R e : ℕ} {σ : Fin R → Fin N → MvPolynomial (Fin N) ℂ}
    {c : Fin R → Fin R → MvPolynomial (Fin N × Fin N) ℂ} (hc : C.isFrameCertificate δ φ e σ c) {T : ℝ} {X : ℂ → ComplexVec N}
    {B : ℂ → Fin n → ComplexVec N} {L : ℂ → Fin (n + 1) → ComplexVec N} (hX : C.IsBoundedDualFrame T X B L)
    (h1 : ∀ z ∈ sphere (0 : ℂ) 1, normSq2 (X z) = 1) :
    AnalyticOnNhd ℝ (restrictedWeightMatrix σ c L X) (sphere 0 1) ∧
      ∀ z ∈ sphere (0 : ℂ) 1, (Matrix.of (restrictedWeightMatrix σ c L X z)).PosDef := by
  have hXStep : ∀ z ∈ closedBall (0 : ℂ) 1, AnalyticAt ℂ X z := hX.2.1.1
  have haAux2 : ∀ z ∈ closedBall (0 : ℂ) 1, AnalyticAt ℂ L z := hX.2.2.2.1
  constructor
  · intro z hz
    have hzClosedBall : z ∈ closedBall (0 : ℂ) 1 := sphere_subset_closedBall hz
    have hCoordNondeg : ∀ l, AnalyticAt ℝ (fun t => X t l) z := fun l =>
      (((ContinuousLinearMap.proj l : ComplexVec N →L[ℂ] ℂ).analyticAt _).comp (hXStep z hzClosedBall)).restrictScalars
    have hLc : ∀ a l, AnalyticAt ℝ (fun t => L t a l) z := fun a l =>
      (((ContinuousLinearMap.proj l : ComplexVec N →L[ℂ] ℂ).analyticAt _).comp
        (((ContinuousLinearMap.proj a : (Fin (n + 1) → ComplexVec N) →L[ℂ] ComplexVec N).analyticAt _).comp
          (haAux2 z hzClosedBall))).restrictScalars
    have hCoordAux2 : ∀ i a, AnalyticAt ℝ (fun t => evalPairingMatrix σ L X t i a) z := fun i a => by
      simp only [evalPairingMatrix, Matrix.of_apply, dotProduct]
      exact real_analytic_at_finset_sum _ fun l _ => (hLc _ l).fun_mul (real_analytic_at_mv_polynomial_eval_comp (g := fun m t => X t m) hCoordNondeg (σ i l))
    have hSqAux : AnalyticAt ℝ (fun t => ((normSq2 (X t) : ℝ) : ℂ)) z := by
      simp only [of_real_sum_norm_sq_eq_sum_mul_star]
      exact real_analytic_at_finset_sum _ fun l _ => (hCoordNondeg l).fun_mul (real_analytic_at_star (hCoordNondeg l))
    have hNonzero : ((normSq2 (X z) : ℝ) : ℂ) ≠ 0 := by simp [h1 z hz]
    have hPoint4 : ∀ p : Fin N × Fin N,
        AnalyticAt ℝ (fun t => X t p.1 * star (X t p.2) / ((normSq2 (X t) : ℝ) : ℂ)) z := fun p =>
      ((hCoordNondeg p.1).fun_mul (real_analytic_at_star (hCoordNondeg p.2))).fun_div hSqAux hNonzero
    have hSmooth : ∀ i k, AnalyticAt ℝ (fun t => normalizedWeightMatrix c (X t) i k) z := by
      intro i k
      have h := real_analytic_at_mv_polynomial_eval_comp (g := fun p t => X t p.1 * star (X t p.2) / ((normSq2 (X t) : ℝ) : ℂ)) hPoint4 (c i k)
      beta_reduce at h
      unfold normalizedWeightMatrix
      simp only [Matrix.of_apply]
      exact h
    refine AnalyticAt.pi fun a => AnalyticAt.pi fun b => ?_
    simp only [restrictedWeightMatrix, Matrix.mul_apply, Matrix.conjTranspose_apply]
    exact real_analytic_at_finset_sum _ fun k _ =>
      (real_analytic_at_finset_sum _ fun i _ => (real_analytic_at_star (hCoordAux2 i a)).fun_mul (hSmooth i k)).fun_mul (hCoordAux2 k b)
  · intro z hz
    have hzClosedBall : z ∈ closedBall (0 : ℂ) 1 := sphere_subset_closedBall hz
    have hfr := hX.1 z hzClosedBall
    obtain ⟨_, hSpan, hpos, _⟩ := hc.2 (X z) hfr.1.1 (h1 z hz)
    have hMemA : normalizedWeightMatrix c (X z) =
        Matrix.of fun i j => MvPolynomial.eval (fun p => X z p.1 * star (X z p.2)) (c i j) := by
      ext i j
      simp [normalizedWeightMatrix, h1 z hz]
    have hZeroTerm : ∀ w : Fin n → ℂ, (evalPairingMatrix σ L X z).mulVec w = 0 → w = 0 := by
      intro w hw
      set ℓ : ComplexVec N := ∑ a, w a • L z a.succ with hEllDef
      have hℓ : ∀ i, ℓ ⬝ᵥ (fun l => MvPolynomial.eval (X z) (σ i l)) = 0 := by
        intro i
        have hi := congrFun hw i
        simp only [Matrix.mulVec, evalPairingMatrix, dotProduct, Matrix.of_apply, Pi.zero_apply] at hi
        rw [hEllDef, sum_dotProduct]
        simp only [smul_dotProduct, smul_eq_mul]
        rw [← hi]
        refine Finset.sum_congr rfl fun a _ => ?_
        simp only [dotProduct]
        ring
      have hSpanEval : ∀ V ∈ Submodule.span ℂ (Set.range fun i l => MvPolynomial.eval (X z) (σ i l)),
          ℓ ⬝ᵥ V = 0 := by
        intro V hV
        induction hV using Submodule.span_induction with
        | mem x hx => obtain ⟨i, rfl⟩ := hx; exact hℓ i
        | zero => simp
        | add x y _ _ hx hy => simp [dotProduct_add, hx, hy]
        | smul a x _ hx => simp [dotProduct_smul, hx]
      funext b
      have htan : C.IsTangent2 (X z) (B z b) := by
        simpa using hfr.1.2.1 b.succ
      have h0 := hSpanEval _ (hSpan _ htan)
      rw [hEllDef, sum_dotProduct] at h0
      have hDual : ∀ a, L z a.succ ⬝ᵥ B z b = if a = b then 1 else 0 := by
        intro a
        simpa [Fin.succ_inj] using hfr.2 a.succ b.succ
      simp only [smul_dotProduct, hDual, smul_eq_mul, mul_ite, mul_one, mul_zero,
        Finset.sum_ite_eq', Finset.mem_univ, ite_true] at h0
      simpa using h0
    have hinj : Function.Injective (evalPairingMatrix σ L X z).mulVec := by
      intro w w' h
      have := hZeroTerm (w - w') (by rw [Matrix.mulVec_sub, h, sub_self])
      exact sub_eq_zero.mp this
    have hP := Matrix.PosDef.conjTranspose_mul_mul_same (hMemA ▸ hpos) hinj
    convert hP using 1
    ext a b
    rfl


end ArithmeticCore.Hyperbolic2.RestrictedWeightPositivity
