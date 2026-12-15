/- Reading edition
Combines homogeneous polynomial tangent generators with Hermitian matrix identities to
construct certificates satisfying positivity, trace and projected matrix inequalities.
-/

import P.Hyperbolicity.A.AnalyticImplicationsForPeriodWeights
import P.Hyperbolicity.W.WeightedOuterProductsAndPrincipalMinors
import P.Hyperbolicity.P.ProjectedFrameTraceAndGramIdentities
import P.Hyperbolicity.P.PositiveMatrixDeterminantBounds
import P.Hyperbolicity.P.PhaseInvariantPolynomialSelection
import P.Hyperbolicity.H.HermitianFormsAndProjectedFactorization
import P.Hyperbolicity.Q.QuadraticLowerBoundStability

noncomputable section
open MeasureTheory Metric Set Filter Topology Complex Matrix
open scoped ComplexOrder
open ArithmeticCore.Hyperbolic2.ComplexBranchEstimates.CertificateOfIdempotenceAndForms.WeightedOuterProductsAndPrincipalMinors

namespace ArithmeticCore.Hyperbolic2

open ArithmeticCore.Hyperbolic2.ComplexBranchEstimates.CertificateOfIdempotenceAndForms.ProjectedFrameIdentities
open ArithmeticCore.Hyperbolic2.ComplexBranchEstimates.CertificateOfIdempotenceAndForms.PositiveMatrixDeterminantBounds
open ArithmeticCore.Hyperbolic2.ComplexBranchEstimates.CertificateOfIdempotenceAndForms.PhaseInvariantPolynomialSelection
open ArithmeticCore.Hyperbolic2.ComplexBranchEstimates.CertificateOfIdempotenceAndForms.HermitianFormsAndProjectedFactorization
open ArithmeticCore.Hyperbolic2.ComplexBranchEstimates.CertificateOfIdempotenceAndForms.QuadraticLowerBoundStability

private def IsAdmissibleMatrix {N R : ℕ} (n : ℕ) (H : ComplexVec N → Fin N → Fin N → ℂ)
    (σ : Fin R → Fin N → MvPolynomial (Fin N) ℂ) (φ : ComplexVec N → ℝ) (y : ComplexVec N)
    (c : Matrix (Fin R) (Fin R) ℂ) : Prop :=
  (∃ m > 0, ∀ x : ComplexVec R, m * normSq2 x ≤ (star x ⬝ᵥ c *ᵥ x).re) ∧
  (Matrix.of (H y) * weightedOuterSum (fun i l => MvPolynomial.eval y (σ i l)) c).trace.re < n ∧
  Real.exp (-φ y) <
    principalMinorSum n (orthogonalProj y * weightedOuterSum (fun i l => MvPolynomial.eval y (σ i l)) c * orthogonalProj y)

private theorem induced_matrix_add {N R : ℕ} (s : Fin R → ComplexVec N) (c₁ c₂ : Matrix (Fin R) (Fin R) ℂ) :
    weightedOuterSum s (c₁ + c₂) = weightedOuterSum s c₁ + weightedOuterSum s c₂ := by
  simp only [weightedOuterSum, Matrix.add_apply, add_smul, Finset.sum_add_distrib]

private theorem induced_matrix_real_smul {N R : ℕ} (s : Fin R → ComplexVec N) (t : ℝ) (c : Matrix (Fin R) (Fin R) ℂ) :
    weightedOuterSum s (t • c) = t • weightedOuterSum s c := by
  simp only [weightedOuterSum, Matrix.smul_apply, Finset.smul_sum, smul_assoc]

private theorem quadratic_form_conj_transpose_mul {k R : ℕ} (S : Matrix (Fin k) (Fin R) ℂ) (w : ComplexVec R) :
    realQuadraticForm (Sᴴ * S) w = normSq2 (S *ᵥ w) := by
  unfold realQuadraticForm normSq2
  rw [← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec, ← Matrix.star_mulVec]
  simp only [dotProduct, Pi.star_apply, Complex.re_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [Complex.sq_norm, Complex.normSq_apply, Complex.mul_re, Complex.star_def, Complex.conj_re, Complex.conj_im]
  ring

private theorem is_hermitian_real_smul {R : ℕ} {c : Matrix (Fin R) (Fin R) ℂ} (hc : c.IsHermitian) (t : ℝ) :
    (t • c).IsHermitian := by
  rw [Matrix.IsHermitian, Matrix.conjTranspose_smul, hc.eq, star_trivial]

private theorem re_quadratic_form_linear_combination {R : ℕ} (c₁ c₂ : Matrix (Fin R) (Fin R) ℂ) (a b : ℝ) (x : ComplexVec R) :
    (star x ⬝ᵥ (a • c₁ + b • c₂) *ᵥ x).re = a * (star x ⬝ᵥ c₁ *ᵥ x).re + b * (star x ⬝ᵥ c₂ *ᵥ x).re := by
  rw [Matrix.add_mulVec, Matrix.smul_mulVec, Matrix.smul_mulVec, dotProduct_add, dotProduct_smul,
    dotProduct_smul, Complex.add_re, Complex.smul_re, Complex.smul_re, smul_eq_mul, smul_eq_mul]

private theorem re_trace_induced_matrix_linear_combination {N R : ℕ} (A : Matrix (Fin N) (Fin N) ℂ) (s : Fin R → ComplexVec N)
    (c₁ c₂ : Matrix (Fin R) (Fin R) ℂ) (a b : ℝ) :
    (A * weightedOuterSum s (a • c₁ + b • c₂)).trace.re = a * (A * weightedOuterSum s c₁).trace.re + b * (A * weightedOuterSum s c₂).trace.re := by
  rw [induced_matrix_add, induced_matrix_real_smul, induced_matrix_real_smul, Matrix.mul_add, Matrix.mul_smul, Matrix.mul_smul,
    Matrix.trace_add, Matrix.trace_smul, Matrix.trace_smul, Complex.add_re, Complex.smul_re, Complex.smul_re,
    smul_eq_mul, smul_eq_mul]


theorem aux_poly_exists_step : CertificateOfIdempotenceAndForms := by
  intro hInitial4 hIdem3 formHeight2 N n C δ φ hsup
  obtain ⟨hCompact4, ⟨R, e, σ, hhom, hSpan⟩, hPoint4⟩ := hIdem3 N n C.toCone
  obtain ⟨⟨H, hHEstimate, hH⟩, ⟨prodB, hNonneg6⟩, -, -⟩ := formHeight2 N n C δ φ hsup.1
  set S : Set (ComplexVec N) := {y ∈ C.periodPoints2 | normSq2 y = 1} with hS4
  set s : ComplexVec N → Fin R → ComplexVec N := fun y i l => MvPolynomial.eval y (σ i l) with hsDef
  have hConeMap : ∀ y ∈ C.periodPoints2, ∀ i, C.IsTangent2 y (s y i) := fun y hy i =>
    (hSpan y hy _).2 (Submodule.subset_span ⟨i, rfl⟩)
  have hHeightEq3 : ∀ y ∈ C.periodPoints2, Matrix.of (H y) *ᵥ y = 0 := by
    intro y hy
    refine mulVec_eq_zero_of_translation_invariant ((hH y hy).1) fun V a => ?_
    have := ((hNonneg6 y hy).2 V).2.2 1 a one_ne_zero
    rw [one_smul, one_smul, (hH y hy).2, (hH y hy).2] at this
    exact this
  have hconv : ∀ y ∈ S, Convex ℝ {c | c.IsHermitian ∧ IsAdmissibleMatrix n H σ φ y c} := by
    rintro y ⟨hy, hy1⟩ c₁ ⟨hh₁, ⟨m₁, hm₁, hMatrixOne⟩, hΦ₁, hFirstStage3⟩ c₂ ⟨hh₂, ⟨m₂, hm₂, hMatrixTwo⟩, hΦ₂, hSecondStage2⟩ a b ha hb hab
    obtain ⟨V, hV⟩ := (hPoint4 y hy).2.1
    have hSetMem : ∀ i, s y i ∈ Submodule.span ℂ (Set.range (Fin.cons y V : Fin (n + 1) → ComplexVec N)) :=
      fun i => (hPoint4 y hy).2.2.1 _ hV _ (hConeMap y hy i)
    obtain ⟨U, M, hNegBlockLeM⟩ := exists_projected_outer_factorization hy1 hSetMem
    refine ⟨(is_hermitian_real_smul hh₁ a).add (is_hermitian_real_smul hh₂ b), ⟨a * m₁ + b * m₂, ?_, fun x => ?_⟩, ?_, ?_⟩
    · rcases ha.lt_or_eq with ha' | ha'
      · positivity
      · subst ha'; simp only [zero_add] at hab; subst hab; simpa using hm₂
    · rw [re_quadratic_form_linear_combination]
      nlinarith [mul_le_mul_of_nonneg_left (hMatrixOne x) ha, mul_le_mul_of_nonneg_left (hMatrixTwo x) hb]
    · show (Matrix.of (H y) * weightedOuterSum (s y) (a • c₁ + b • c₂)).trace.re < n
      rw [re_trace_induced_matrix_linear_combination]
      have h1 : a * (Matrix.of (H y) * weightedOuterSum (s y) c₁).trace.re ≤ a * n := mul_le_mul_of_nonneg_left hΦ₁.le ha
      have h2 : b * (Matrix.of (H y) * weightedOuterSum (s y) c₂).trace.re ≤ b * n := mul_le_mul_of_nonneg_left hΦ₂.le hb
      rcases ha.lt_or_eq with ha' | ha'
      · nlinarith [mul_lt_mul_of_pos_left hΦ₁ ha']
      · subst ha'; simp only [zero_add] at hab; subst hab; simpa using hΦ₂
    · have hX : ∀ c : Matrix (Fin R) (Fin R) ℂ, c.IsHermitian → (∃ m > 0, ∀ x : ComplexVec R,
          m * normSq2 x ≤ (star x ⬝ᵥ c *ᵥ x).re) → (Mᴴ * cᵀ * M).PosSemidef := by
        rintro c hc ⟨m, hm, hMEq11⟩
        exact (posDef_of_quadratic_lower_bound hc hm hMEq11).posSemidef.transpose.conjTranspose_mul_mul_same M
      have hPosSemidefEq : ∀ c : Matrix (Fin R) (Fin R) ℂ, (Mᴴ * cᵀ * M).PosSemidef →
          principalMinorSum n (orthogonalProj y * weightedOuterSum (s y) c * orthogonalProj y) =
            (Mᴴ * cᵀ * M).det.re * blockMinGram (N := N) (fun a l => U l a) := fun c hc => by
        rw [hNegBlockLeM c, minor_sum_congruence_eq_det_mul_gram hInitial4 U hc]
      have hP₁ := hX c₁ hh₁ ⟨m₁, hm₁, hMatrixOne⟩
      have hP₂ := hX c₂ hh₂ ⟨m₂, hm₂, hMatrixTwo⟩
      have hGammaOne := hPosSemidefEq c₁ hP₁ ▸ hFirstStage3
      have hGammaTwo := hPosSemidefEq c₂ hP₂ ▸ hSecondStage2
      have hDetNeZero2 : 0 ≤ (Mᴴ * c₁ᵀ * M).det.re := by
        have := hP₁.det_nonneg
        exact (Complex.nonneg_iff.1 this).1
      have hg : 0 < blockMinGram (N := N) (fun a l => U l a) := by
        by_contra hg
        push Not at hg
        have := mul_nonpos_of_nonneg_of_nonpos hDetNeZero2 hg
        linarith [Real.exp_pos (-φ y)]
      have hsum : Mᴴ * (a • c₁ + b • c₂)ᵀ * M = ∑ i : Fin 2, ![a, b] i • ![Mᴴ * c₁ᵀ * M, Mᴴ * c₂ᵀ * M] i := by
        simp [Matrix.transpose_add, Matrix.transpose_smul, Matrix.mul_add, Matrix.add_mul, Matrix.mul_smul,
          Matrix.smul_mul]
      have hlt := det_convex_combination_gt (n := n) Finset.univ ![a, b] ![Mᴴ * c₁ᵀ * M, Mᴴ * c₂ᵀ * M]
        (fun i _ => by fin_cases i <;> simp [ha, hb]) (by simp [hab])
        (fun i _ => by fin_cases i <;> simp [hP₁, hP₂]) (div_pos (Real.exp_pos (-φ y)) hg)
        (fun i _ => by
          fin_cases i
          · simpa using (div_lt_iff₀ hg).2 hGammaOne
          · simpa using (div_lt_iff₀ hg).2 hGammaTwo)
      have hEvalP : (Mᴴ * (a • c₁ + b • c₂)ᵀ * M).PosSemidef := hsum ▸ by
        simpa using (hP₁.smul ha).add (hP₂.smul hb)
      show Real.exp (-φ y) < principalMinorSum n (orthogonalProj y * weightedOuterSum (s y) (a • c₁ + b • c₂) * orthogonalProj y)
      rw [hPosSemidefEq _ hEvalP, hsum]
      exact (div_lt_iff₀ hg).1 hlt
  have hopen : ∀ y ∈ S, ∀ c, IsAdmissibleMatrix n H σ φ y c →
      ∀ᶠ p in 𝓝 (y, c), p.1 ∈ S → IsAdmissibleMatrix n H σ φ p.1 p.2 := by
    rintro y ⟨hy, hy1⟩ c ⟨⟨m, hm, hMEq11⟩, hΦ, hΓ⟩
    have hFourK : Continuous fun p : ComplexVec N × Matrix (Fin R) (Fin R) ℂ => s p.1 :=
      continuous_pi fun i => continuous_pi fun l => (MvPolynomial.continuous_eval (σ i l)).comp continuous_fst
    have hF : Continuous fun p : ComplexVec N × Matrix (Fin R) (Fin R) ℂ => weightedOuterSum (s p.1) p.2 :=
      continuous_weighted_outer_sum.comp (hFourK.prodMk continuous_snd)
    have hT : ∀ p ∈ {p : ComplexVec N × Matrix (Fin R) (Fin R) ℂ | p.1 ∈ S}, p.1 ∈ C.periodPoints2 := fun p hp => hp.1
    have hEigen : ContinuousWithinAt (fun p : ComplexVec N × Matrix (Fin R) (Fin R) ℂ => Matrix.of (H p.1))
        {p | p.1 ∈ S} (y, c) :=
      ContinuousWithinAt.comp (f := Prod.fst) (x := (y, c)) (hHEstimate y hy) continuous_fst.continuousWithinAt hT
    have hCoeMul : Continuous fun q : Matrix (Fin N) (Fin N) ℂ × Matrix (Fin N) (Fin N) ℂ =>
        (q.1 * q.2).trace.re :=
      Complex.continuous_re.comp ((continuous_fst.matrix_mul continuous_snd).matrix_trace)
    have hConj6 : ContinuousWithinAt (fun p : ComplexVec N × Matrix (Fin R) (Fin R) ℂ =>
        (Matrix.of (H p.1) * weightedOuterSum (s p.1) p.2).trace.re) {p | p.1 ∈ S} (y, c) :=
      ContinuousAt.comp_continuousWithinAt (x := (y, c))
        (f := fun p : ComplexVec N × Matrix (Fin R) (Fin R) ℂ =>
          ((Matrix.of (H p.1) : Matrix (Fin N) (Fin N) ℂ), weightedOuterSum (s p.1) p.2))
        hCoeMul.continuousAt (hEigen.prodMk hF.continuousWithinAt)
    have hφw : ContinuousWithinAt (fun p : ComplexVec N × Matrix (Fin R) (Fin R) ℂ => Real.exp (-φ p.1))
        {p | p.1 ∈ S} (y, c) := by
      have : ContinuousWithinAt φ C.periodPoints2 y :=
        (hsup.1.1.continuousOn.mono fun z hz => hz.1) y hy
      exact (this.comp continuous_fst.continuousWithinAt hT).neg.rexp
    have hCircleLift2 : Continuous fun p : ComplexVec N × Matrix (Fin R) (Fin R) ℂ =>
        principalMinorSum n (orthogonalProj p.1 * weightedOuterSum (s p.1) p.2 * orthogonalProj p.1) :=
      continuous_principal_minor_sum.comp
        (((continuous_orthogonal_proj.comp continuous_fst).matrix_mul hF).matrix_mul (continuous_orthogonal_proj.comp continuous_fst))
    have h1 : ∀ᶠ p in 𝓝[{p : ComplexVec N × Matrix (Fin R) (Fin R) ℂ | p.1 ∈ S}] (y, c),
        (Matrix.of (H p.1) * weightedOuterSum (s p.1) p.2).trace.re < n :=
      hConj6.eventually_lt continuousWithinAt_const hΦ
    have h2 : ∀ᶠ p in 𝓝[{p : ComplexVec N × Matrix (Fin R) (Fin R) ℂ | p.1 ∈ S}] (y, c),
        Real.exp (-φ p.1) < principalMinorSum n (orthogonalProj p.1 * weightedOuterSum (s p.1) p.2 * orthogonalProj p.1) :=
      hφw.eventually_lt hCircleLift2.continuousWithinAt hΓ
    have h3 := (continuous_snd.tendsto (y, c)).eventually (eventually_half_quadratic_lower_bound hm hMEq11)
    have h12 := eventually_nhdsWithin_iff.1 (h1.and h2)
    filter_upwards [h12, h3] with p hp hp3 hpS
    exact ⟨⟨m / 2, by positivity, hp3⟩, (hp hpS).1, (hp hpS).2⟩
  have hNonzero : ∀ y ∈ S, ∃ c, c.IsHermitian ∧ IsAdmissibleMatrix n H σ φ y c := by
    rintro y ⟨hy, hy1⟩
    obtain ⟨V, hV, hVDerivZero, hVSpan⟩ := hsup.2 y hy
    have hVs : ∀ j, V j ∈ Submodule.span ℂ (Set.range (s y)) := fun j =>
      (hSpan y hy (V j)).1 (by simpa using hV.2.1 j.succ)
    choose Sc hSc using fun j => (Submodule.mem_span_range_iff_exists_fun ℂ).1 (hVs j)
    set S' : Matrix (Fin n) (Fin R) ℂ := Matrix.of Sc
    have hξ : ∀ ξ : ComplexVec N, ξ ⬝ᵥ y = 0 → normSq2 (fun j => ξ ⬝ᵥ V j) = realQuadraticForm (S'ᴴ * S') fun i => ξ ⬝ᵥ s y i := by
      intro ξ _
      rw [quadratic_form_conj_transpose_mul]
      congr 1
      funext j
      rw [← hSc j, dotProduct_sum]
      simp only [Matrix.mulVec, dotProduct, S', Matrix.of_apply]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun l _ => ?_
      simp only [Pi.smul_apply, smul_eq_mul]
      ring
    have hHermitian : (S'ᴴ * S').IsHermitian := Matrix.isHermitian_conjTranspose_mul_self S'
    have hPhi := sum_quadratic_forms_eq_trace_re2 hy1 (hH y hy).1 (hHeightEq3 y hy) hHermitian hξ
    have hCardPos := gram_cons_eq_projected_minor_sum hInitial4 hy1 hHermitian hξ
    simp only [(hH y hy).2] at hVDerivZero
    rw [hPhi] at hVDerivZero
    rw [hy1, one_pow, mul_one, hCardPos] at hVSpan
    have hcont : Continuous fun t : ℝ => S'ᴴ * S' + t • (1 : Matrix (Fin R) (Fin R) ℂ) :=
      continuous_const.add (continuous_id.smul continuous_const)
    have hEvalEq37 : ∀ᶠ t in 𝓝 (0 : ℝ), (Matrix.of (H y) * weightedOuterSum (s y) (S'ᴴ * S' + t • 1)).trace.re < n := by
      have : Continuous fun t : ℝ => (Matrix.of (H y) * weightedOuterSum (s y) (S'ᴴ * S' + t • 1)).trace.re :=
        Complex.continuous_re.comp ((continuous_const.matrix_mul
          (continuous_weighted_outer_sum.comp (continuous_const.prodMk hcont))).matrix_trace)
      exact this.continuousAt.eventually_lt continuousAt_const (by simpa using hVDerivZero)
    have hEventuallyLt : ∀ᶠ t in 𝓝 (0 : ℝ), Real.exp (-φ y) <
        principalMinorSum n (orthogonalProj y * weightedOuterSum (s y) (S'ᴴ * S' + t • 1) * orthogonalProj y) := by
      have : Continuous fun t : ℝ => principalMinorSum n (orthogonalProj y * weightedOuterSum (s y) (S'ᴴ * S' + t • 1) *
          orthogonalProj y) :=
        continuous_principal_minor_sum.comp ((continuous_const.matrix_mul
          (continuous_weighted_outer_sum.comp (continuous_const.prodMk hcont))).matrix_mul continuous_const)
      exact continuousAt_const.eventually_lt this.continuousAt (by simpa using hVSpan)
    have hRealization : ∀ᶠ t in 𝓝[>] (0 : ℝ), _ := nhdsWithin_le_nhds (hEvalEq37.and hEventuallyLt)
    obtain ⟨t, ⟨htEval, htMem3⟩, ht⟩ := (hRealization.and self_mem_nhdsWithin).exists
    refine ⟨S'ᴴ * S' + t • 1, hHermitian.add (is_hermitian_real_smul Matrix.isHermitian_one t), ⟨t, ht, fun x => ?_⟩, htEval, htMem3⟩
    have := quadratic_form_conj_transpose_mul S' x
    unfold realQuadraticForm at this
    have hx : 0 ≤ normSq2 (S' *ᵥ x) := Finset.sum_nonneg fun _ _ => by positivity
    have hxx : (star x ⬝ᵥ x).re = normSq2 x := by
      simp only [normSq2, dotProduct, Pi.star_apply, Complex.re_sum]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [Complex.sq_norm, Complex.normSq_apply, Complex.mul_re, Complex.star_def, Complex.conj_re,
        Complex.conj_im]
      ring
    rw [Matrix.add_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec, dotProduct_add, dotProduct_smul, Complex.add_re,
      Complex.smul_re, smul_eq_mul, hxx]
    linarith
  have hUnitScale : ∀ y ∈ S, ∀ c, IsAdmissibleMatrix n H σ φ y c → ∀ a : ℂ, ‖a‖ = 1 → a • y ∈ S →
      IsAdmissibleMatrix n H σ φ (a • y) c := by
    rintro y ⟨hy, hy1⟩ c ⟨hMEq11, hΦ, hΓ⟩ a ha ⟨hay, -⟩
    have ha0 : a ≠ 0 := by rintro rfl; simp at ha
    have hsa : s (a • y) = fun i => a ^ e • s y i := by
      funext i l
      simp [s, eval_smul_of_is_homogeneous16 (hhom i l) a y, smul_eq_mul]
    have hae : ‖a ^ e‖ = 1 := by rw [norm_pow, ha, one_pow]
    have hHLocal : Matrix.of (H (a • y)) = Matrix.of (H y) := by
      refine hermitian_eq_of_quadratic_form_eq (hH _ hay).1 (hH y hy).1 fun V => ?_
      rw [← (hH _ hay).2, ← (hH y hy).2]
      have := ((hNonneg6 y hy).2 (a⁻¹ • V)).2.2 a 0 ha0
      rw [zero_smul, add_zero, smul_smul, mul_inv_cancel₀ ha0, one_smul] at this
      rw [this, (hH y hy).2, (hH y hy).2, hermitian_form_smul, norm_inv, ha, inv_one, one_pow, one_mul]
    have hφa : φ (a • y) = φ y := hsup.1.2 a y ha0
    refine ⟨hMEq11, ?_, ?_⟩
    · show (Matrix.of (H (a • y)) * weightedOuterSum (s (a • y)) c).trace.re < n
      rw [hHLocal, hsa, weighted_outer_sum_unit_smul _ _ hae]
      exact hΦ
    · show Real.exp (-φ (a • y)) < principalMinorSum n (orthogonalProj (a • y) * weightedOuterSum (s (a • y)) c * orthogonalProj (a • y))
      rw [hφa, hsa, weighted_outer_sum_unit_smul _ _ hae, orthogonal_proj_unit_smul _ ha]
      exact hΓ
  obtain ⟨c, hc⟩ := exists_hermitian_polynomial_selection hCompact4 (fun y hy => hy.2) _ hconv hopen hNonzero hUnitScale
  refine ⟨R, e, σ, c, hhom, fun y hy hy1 => ?_⟩
  have hyS : y ∈ S := ⟨hy, hy1⟩
  obtain ⟨hHermitian, ⟨m, hm, hMEq11⟩, hΦ, hΓ⟩ := hc y hyS
  refine ⟨hConeMap y hy, fun V hV => (hSpan y hy V).1 hV, posDef_of_quadratic_lower_bound hHermitian hm hMEq11, fun b _ hξ => ⟨?_, ?_⟩⟩
  · have := sum_quadratic_forms_eq_trace_re2 hy1 (hH y hy).1 (hHeightEq3 y hy) hHermitian hξ
    simp only [(hH y hy).2]
    rw [this]
    exact hΦ.le
  · rw [gram_cons_eq_projected_minor_sum hInitial4 hy1 hHermitian hξ]
    exact hΓ.le

end ArithmeticCore.Hyperbolic2
