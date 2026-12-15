/- Reading edition
Constructs a cone metric matrix from projected Jacobians of polynomial frame minors and
proves that its value is independent of the chosen tangent frame.
-/

import P.Hyperbolicity.A.AnalyticImplicationsForPeriodWeights
import P.Hyperbolicity.P.PolynomialJacobianAlongAnalyticCurves
import P.Hyperbolicity.F.FrameMinorsAndLogGramLeviForm
import P.Hyperbolicity.F.FrameProjectionsAndProjectiveMatrices

noncomputable section

open MeasureTheory Metric Set Filter Topology Complex Matrix
open scoped ContDiff ComplexOrder

namespace ArithmeticCore.Hyperbolic2

open ComplexBranchEstimates.MetricMatrixExistsOfBaseAndIdempotence.PolynomialJacobianCalculus ComplexBranchEstimates.MetricMatrixExistsOfBaseAndIdempotence.FrameMinorInvariance
  ComplexBranchEstimates.MetricMatrixExistsOfBaseAndIdempotence.FrameAndProjectiveMatrices MvPolynomial

variable {N n R : ℕ}

private def field (σ : Fin R → Fin N → MvPolynomial (Fin N) ℂ) (i : Fin R) (y : ComplexVec N) : ComplexVec N :=
  fun l => eval y (σ i l)

private def minorPolynomials (σ : Fin R → Fin N → MvPolynomial (Fin N) ℂ) (μ : Fin (n + 1) → Fin R) :
    Fin (Fintype.card (Fin (n + 1) → Fin N)) → MvPolynomial (Fin N) ℂ :=
  fun m => (Matrix.of fun a b => σ (μ a) ((Fintype.equivFin (Fin (n + 1) → Fin N)).symm m b)).det

private lemma eval_minor_polynomials_eq_block_minors (σ : Fin R → Fin N → MvPolynomial (Fin N) ℂ) (μ : Fin (n + 1) → Fin R)
    (y : ComplexVec N) : (fun m => eval y (minorPolynomials σ μ m)) = minorVector (fun a => field σ (μ a) y) := by
  funext m
  simp only [minorPolynomials, minorVector, columnMinor, field]
  rw [RingHom.map_det]
  rfl

private def minorProjectiveMetricSq (σ : Fin R → Fin N → MvPolynomial (Fin N) ℂ) (μ : Fin (n + 1) → Fin R) (y W : ComplexVec N) : ℝ :=
  projectiveMetricSq (minorVector fun a => field σ (μ a) y) (jacobianMatrix5 (minorPolynomials σ μ) y *ᵥ W)

private def projectedMinorMetricMatrix (σ : Fin R → Fin N → MvPolynomial (Fin N) ℂ) (μ : Fin (n + 1) → Fin R) (y : ComplexVec N) :
    Matrix (Fin N) (Fin N) ℂ :=
  (jacobianMatrix5 (minorPolynomials σ μ) y * frameProjection (fun a => field σ (μ a) y))ᴴ *
    projectiveFormMatrix (minorVector fun a => field σ (μ a) y) *
      (jacobianMatrix5 (minorPolynomials σ μ) y * frameProjection (fun a => field σ (μ a) y))

private lemma projected_minor_matrix_form_eq (σ : Fin R → Fin N → MvPolynomial (Fin N) ℂ) (μ : Fin (n + 1) → Fin R)
    (y V : ComplexVec N) : star V ⬝ᵥ projectedMinorMetricMatrix σ μ y *ᵥ V =
      (minorProjectiveMetricSq σ μ y (frameProjection (fun a => field σ (μ a) y) *ᵥ V) : ℂ) := by
  rw [projectedMinorMetricMatrix, quadratic_form_conj_transpose_mul2, projective_matrix_quadratic_form, minorProjectiveMetricSq,
    ← mulVec_mulVec]

private lemma projective_metric_smul_right3 (y V : ComplexVec N) (a : ℂ) : projectiveMetricSq y (a • V) = ‖a‖ ^ 2 * projectiveMetricSq y V := by
  simp only [projectiveMetricSq, normSq2, dotProduct_smul, Pi.smul_apply, smul_eq_mul, norm_mul, mul_pow, ← Finset.mul_sum]
  ring

private lemma minor_projective_metric_sq_smul (σ : Fin R → Fin N → MvPolynomial (Fin N) ℂ) (μ : Fin (n + 1) → Fin R)
    (y W : ComplexVec N) (a : ℂ) : minorProjectiveMetricSq σ μ y (a • W) = ‖a‖ ^ 2 * minorProjectiveMetricSq σ μ y W := by
  rw [minorProjectiveMetricSq, mulVec_smul, projective_metric_smul_right3, minorProjectiveMetricSq]

private lemma is_tangent_smul {C : Cone N n} {y V : ComplexVec N} (h : C.IsTangent2 y V) (a : ℂ) :
    C.IsTangent2 y (a • V) := fun j => by rw [dotProduct_smul, h j, smul_zero]

section Cone

variable {C : Cone N n} {σ : Fin R → Fin N → MvPolynomial (Fin N) ℂ} {μ ν : Fin (n + 1) → Fin R}

private lemma field_tangent_of_span (hs : ∀ y ∈ C.periodPoints2, ∀ V, C.IsTangent2 y V ↔ V ∈ Submodule.span ℂ (Set.range fun i => field σ i y))
    {y : ComplexVec N} (hy : y ∈ C.periodPoints2) (i : Fin R) : C.IsTangent2 y (field σ i y) :=
  (hs y hy _).2 (Submodule.subset_span ⟨i, rfl⟩)

private lemma mem_span_fields_iff_tangent (hC : ConeGeometry3)
    (hs : ∀ y ∈ C.periodPoints2, ∀ V, C.IsTangent2 y V ↔ V ∈ Submodule.span ℂ (Set.range fun i => field σ i y))
    {y : ComplexVec N} (hy : y ∈ C.periodPoints2) (hμ : LinearIndependent ℂ fun a => field σ (μ a) y) (W : ComplexVec N) :
    W ∈ Submodule.span ℂ (Set.range fun a => field σ (μ a) y) ↔ C.IsTangent2 y W := by
  refine ⟨fun hW => (hs y hy W).2 (Submodule.span_mono ?_ hW), fun hW =>
    ((hC N n C).2.2 y hy).2.2.1 _ ⟨hy, fun a => field_tangent_of_span hs hy _, hμ⟩ W hW⟩
  rintro _ ⟨a, rfl⟩
  exact ⟨μ a, rfl⟩

private lemma exists_independent_field_family (hC : ConeGeometry3)
    (hs : ∀ y ∈ C.periodPoints2, ∀ V, C.IsTangent2 y V ↔ V ∈ Submodule.span ℂ (Set.range fun i => field σ i y))
    {y : ComplexVec N} (hy : y ∈ C.periodPoints2) : ∃ μ : Fin (n + 1) → Fin R, LinearIndependent ℂ fun a => field σ (μ a) y := by
  obtain ⟨-, ⟨V, hV⟩, hSpan38, -⟩ := (hC N n C).2.2 y hy
  have homogeneous_eq_span_variable_pow : Submodule.span ℂ (Set.range fun i => field σ i y) =
      Submodule.span ℂ (Set.range (Fin.cons y V : Fin (n + 1) → ComplexVec N)) := by
    apply le_antisymm <;> rw [Submodule.span_le] <;> rintro _ ⟨i, rfl⟩
    · exact hSpan38 _ hV _ (field_tangent_of_span hs hy i)
    · exact (hs y hy _).1 (hV.2.1 i)
  obtain ⟨κ, a, ha, hSpanEq22, hli⟩ := exists_linearIndependent' (K := ℂ) (fun i => field σ i y)
  have : Finite κ := Finite.of_injective a ha
  have := Fintype.ofFinite κ
  have hcard : Fintype.card κ = n + 1 := by
    have h1 := finrank_span_eq_card hli
    have h2 := finrank_span_eq_card hV.2.2
    rw [hSpanEq22, homogeneous_eq_span_variable_pow, h2] at h1
    simpa using h1.symm
  refine ⟨a ∘ (Fintype.equivFinOfCardEq hcard).symm, ?_⟩
  exact hli.comp _ (Fintype.equivFinOfCardEq hcard).symm.injective

private lemma continuous_field_minors (σ : Fin R → Fin N → MvPolynomial (Fin N) ℂ) (μ : Fin (n + 1) → Fin R) :
    Continuous fun y => minorVector fun a => field σ (μ a) y := by
  have : (fun y => minorVector fun a => field σ (μ a) y) = fun y m => eval y (minorPolynomials σ μ m) :=
    funext fun y => (eval_minor_polynomials_eq_block_minors σ μ y).symm
  rw [this]
  exact continuous_pi fun m => MvPolynomial.continuous_eval _

private lemma eventually_linear_independent_fields (hG : GramExistenceAndDeterminantChange) {y : ComplexVec N} (hμ : LinearIndependent ℂ fun a => field σ (μ a) y) :
    ∀ᶠ x in 𝓝 y, LinearIndependent ℂ fun a => field σ (μ a) x :=
  ((continuous_field_minors σ μ).continuousAt.eventually_ne ((minors_ne_zero_iff_independent hG _).2 hμ)).mono
    fun _ hx => (minors_ne_zero_iff_independent hG _).1 hx

private lemma tangent_deriv_of_eventually_mem {X : ℂ → ComplexVec N} {z : ℂ} (hX : DifferentiableAt ℂ X z)
    (hEvPeriodic : ∀ᶠ t in 𝓝 z, X t ∈ C.periodPoints2) : C.IsTangent2 (X z) (deriv X z) := by
  intro j
  have h1 := has_deriv_at_eval_along_curve (C.eqn j) hX.hasDerivAt
  have h2 : (fun s => eval (X s) (C.eqn j)) =ᶠ[𝓝 z] fun _ => 0 := hEvPeriodic.mono fun t ht => ht.2 j
  rw [← h1.deriv, h2.deriv_eq]
  simp

private lemma eventually_field_frame (hG : GramExistenceAndDeterminantChange)
    (hs : ∀ y ∈ C.periodPoints2, ∀ V, C.IsTangent2 y V ↔ V ∈ Submodule.span ℂ (Set.range fun i => field σ i y))
    {X : ℂ → ComplexVec N} {z : ℂ} (hX : ContinuousAt X z) (hEvPeriodic : ∀ᶠ t in 𝓝 z, X t ∈ C.periodPoints2)
    (hμ : LinearIndependent ℂ fun a => field σ (μ a) (X z)) :
    ∀ᶠ t in 𝓝 z, C.IsFrame2 (X t) (fun a => field σ (μ a) (X t)) := by
  filter_upwards [hEvPeriodic, hX.tendsto.eventually (eventually_linear_independent_fields hG hμ)] with t ht hWitness
  exact ⟨ht, fun a => field_tangent_of_span hs ht _, hWitness⟩

private lemma levi_log_gram_eq_minor_form (hL : leviFormCalculus) (hG : GramExistenceAndDeterminantChange) (hC : ConeGeometry3)
    (hs : ∀ y ∈ C.periodPoints2, ∀ V, C.IsTangent2 y V ↔ V ∈ Submodule.span ℂ (Set.range fun i => field σ i y))
    {X : ℂ → ComplexVec N} {B : ℂ → Fin (n + 1) → ComplexVec N} {z : ℂ} (hX : AnalyticAt ℂ X z) (hB : AnalyticAt ℂ B z)
    (hF : ∀ᶠ t in 𝓝 z, C.IsFrame2 (X t) (B t)) (hμ : LinearIndependent ℂ fun a => field σ (μ a) (X z)) :
    leviForm2 (fun t => Real.log (blockMinGram (B t))) z 1 = minorProjectiveMetricSq σ μ (X z) (deriv X z) := by
  have hB' : AnalyticAt ℂ (fun t a => field σ (μ a) (X t)) z :=
    analyticAt_polynomial_array_eval (fun a l => σ (μ a) l) hX
  have hSpan : ∀ᶠ t in 𝓝 z, ∀ a, field σ (μ a) (X t) ∈ Submodule.span ℂ (Set.range (B t)) :=
    hF.mono fun t ht a => ((hC N n C).2.2 (X t) ht.1).2.2.1 (B t) ht _ (field_tangent_of_span hs ht.1 _)
  rw [levi_log_gram_eq_projective_minors hL hG hB hF.self_of_nhds.2.2,
    projective_minors_eq_of_local_span hG hB hB' hF.self_of_nhds.2.2 hμ hSpan]
  have : (fun t => minorVector fun a => field σ (μ a) (X t)) = fun t m => eval (X t) (minorPolynomials σ μ m) :=
    funext fun t => (eval_minor_polynomials_eq_block_minors σ μ (X t)).symm
  rw [this, (has_deriv_at_polynomial_family (minorPolynomials σ μ) hX.differentiableAt.hasDerivAt).deriv]
  rfl

private lemma exists_analytic_curve_with_deriv (hC : ConeGeometry3) {y W : ComplexVec N} (hy : y ∈ C.periodPoints2) (hW : C.IsTangent2 y W) :
    ∃ X : ℂ → ComplexVec N, AnalyticAt ℂ X 0 ∧ X 0 = y ∧ deriv X 0 = W ∧ ∀ᶠ t in 𝓝 0, X t ∈ C.periodPoints2 := by
  obtain ⟨-, ⟨V, hV⟩, hSpan38, hTransform4, -⟩ := (hC N n C).2.2 y hy
  obtain ⟨χ, hChiAnalytic, hInitial, hChiSpec4⟩ := hTransform4 V hV
  obtain ⟨c, hc⟩ := (Submodule.mem_span_range_iff_exists_fun ℂ).1 (hSpan38 _ hV W hW)
  set b : ComplexVec n := fun j => c j.succ
  have hChiNeZero : χ 0 = y := by simpa [chartFrame2] using congrFun hInitial 0
  have hb : b = ∑ j, b j • restrictToVar j := by
    ext i
    simp [restrictToVar, Pi.single_apply]
  have hDerivative : fderiv ℂ χ 0 b = ∑ j, c j.succ • V j := by
    conv_lhs => rw [hb]
    simp only [map_sum, map_smul]
    refine Finset.sum_congr rfl fun j _ => ?_
    congr 1
    simpa [chartFrame2] using congrFun hInitial j.succ
  have h1 : HasDerivAt (fun t : ℂ => 1 + t * c 0) (c 0) 0 := by
    simpa using ((hasDerivAt_id (0 : ℂ)).mul_const (c 0)).const_add 1
  have h2 : HasDerivAt (fun t : ℂ => t • b) ((1 : ℂ) • b) 0 := (hasDerivAt_id (0 : ℂ)).smul_const b
  have h3 : HasDerivAt (fun t : ℂ => χ (t • b)) (fderiv ℂ χ 0 ((1 : ℂ) • b)) 0 :=
    hChiAnalytic.differentiableAt.hasFDerivAt.comp_hasDerivAt_of_eq 0 h2 (by simp)
  have ht : Tendsto (fun t : ℂ => t • b) (𝓝 0) (𝓝 0) := by
    have hcont : Continuous fun t : ℂ => t • b := by fun_prop
    simpa using hcont.tendsto 0
  have hNonzero : ∀ᶠ t in 𝓝 (0 : ℂ), 1 + t * c 0 ≠ 0 :=
    ContinuousAt.eventually_ne (by fun_prop) (by simp)
  refine ⟨fun t => (1 + t * c 0) • χ (t • b), ?_, by simp [hChiNeZero], ?_, ?_⟩
  · exact (analyticAt_const.add (analyticAt_id.mul analyticAt_const)).smul
      (hChiAnalytic.comp_of_eq (analyticAt_id.smul analyticAt_const) (by simp))
  · have h4 : HasDerivAt (fun t : ℂ => (1 + t * c 0) • χ (t • b)) _ 0 := h1.smul h3
    rw [h4.deriv, ← hc, Fin.sum_univ_succ]
    simp [hChiNeZero, hDerivative, b, add_comm]
  · filter_upwards [ht.eventually hChiSpec4, hNonzero] with t h1 h2
    exact (((hC N n C).2.2 _ h1.1).1 _ h2).1

private lemma minor_form_eq_of_tangent (hL : leviFormCalculus) (hG : GramExistenceAndDeterminantChange) (hC : ConeGeometry3)
    (hs : ∀ y ∈ C.periodPoints2, ∀ V, C.IsTangent2 y V ↔ V ∈ Submodule.span ℂ (Set.range fun i => field σ i y))
    {y W : ComplexVec N} (hy : y ∈ C.periodPoints2) (hμ : LinearIndependent ℂ fun a => field σ (μ a) y)
    (hν : LinearIndependent ℂ fun a => field σ (ν a) y) (hW : C.IsTangent2 y W) :
    minorProjectiveMetricSq σ μ y W = minorProjectiveMetricSq σ ν y W := by
  obtain ⟨X, hX, hPointEq10, hDerivEq24, hEvMem2⟩ := exists_analytic_curve_with_deriv hC hy hW
  subst hPointEq10 hDerivEq24
  have hF := eventually_field_frame hG hs hX.continuousAt hEvMem2 hμ
  rw [← levi_log_gram_eq_minor_form hL hG hC hs hX (analyticAt_polynomial_array_eval (fun a l => σ (μ a) l) hX) hF hμ,
    ← levi_log_gram_eq_minor_form hL hG hC hs hX (analyticAt_polynomial_array_eval (fun a l => σ (μ a) l) hX) hF hν]

private lemma minor_form_eq_smul_of_tangent (hL : leviFormCalculus) (hG : GramExistenceAndDeterminantChange) (hC : ConeGeometry3)
    (hs : ∀ y ∈ C.periodPoints2, ∀ V, C.IsTangent2 y V ↔ V ∈ Submodule.span ℂ (Set.range fun i => field σ i y))
    {y W : ComplexVec N} {c : ℂ} (hc : c ≠ 0) (hy : y ∈ C.periodPoints2) (hμ : LinearIndependent ℂ fun a => field σ (μ a) y)
    (hν : LinearIndependent ℂ fun a => field σ (ν a) (c • y)) (hW : C.IsTangent2 y W) :
    minorProjectiveMetricSq σ μ y W = minorProjectiveMetricSq σ ν (c • y) (c • W) := by
  obtain ⟨X, hX, hPointEq10, hDerivEq24, hEvMem2⟩ := exists_analytic_curve_with_deriv hC hy hW
  subst hPointEq10 hDerivEq24
  have hF := eventually_field_frame hG hs hX.continuousAt hEvMem2 hμ
  have hB := analyticAt_polynomial_array_eval (fun a l => σ (μ a) l) hX
  have hF' : ∀ᶠ t in 𝓝 0, C.IsFrame2 (c • X t) (fun a => field σ (μ a) (X t)) := by
    filter_upwards [hF] with t ht
    have h := ((hC N n C).2.2 (X t) ht.1).1 c hc
    exact ⟨h.1, fun a => h.2 _ (ht.2.1 a), ht.2.2⟩
  have hConstLe : AnalyticAt ℂ (fun t => c • X t) 0 := hX.const_smul (c := c)
  have e := levi_log_gram_eq_minor_form (X := fun t => c • X t) (B := fun t a => field σ (μ a) (X t)) (μ := ν) hL hG hC hs
    hConstLe hB hF' hν
  rw [← deriv_const_smul c hX.differentiableAt]
  exact (levi_log_gram_eq_minor_form (B := fun t a => field σ (μ a) (X t)) hL hG hC hs hX hB hF hμ).symm.trans e

private lemma minor_form_self_eq_zero (hL : leviFormCalculus) (hG : GramExistenceAndDeterminantChange) (hC : ConeGeometry3)
    (hs : ∀ y ∈ C.periodPoints2, ∀ V, C.IsTangent2 y V ↔ V ∈ Submodule.span ℂ (Set.range fun i => field σ i y))
    {y : ComplexVec N} (hy : y ∈ C.periodPoints2) (hμ : LinearIndependent ℂ fun a => field σ (μ a) y) :
    minorProjectiveMetricSq σ μ y y = 0 := by
  have hNonzero : ∀ᶠ t in 𝓝 (0 : ℂ), 1 + t ≠ 0 := ContinuousAt.eventually_ne (by fun_prop) (by simp)
  have hF : ∀ᶠ t in 𝓝 (0 : ℂ), C.IsFrame2 ((1 + t) • y) (fun a => field σ (μ a) y) := by
    filter_upwards [hNonzero] with t ht
    have h := ((hC N n C).2.2 y hy).1 _ ht
    exact ⟨h.1, fun a => h.2 _ (field_tangent_of_span hs hy _), hμ⟩
  have hd : HasDerivAt (fun t : ℂ => (1 + t) • y) ((1 : ℂ) • y) 0 :=
    ((hasDerivAt_id (0 : ℂ)).const_add 1).smul_const y
  have e := levi_log_gram_eq_minor_form hL hG hC hs (X := fun t : ℂ => (1 + t) • y) (by fun_prop) analyticAt_const hF
    (by simpa using hμ)
  rw [hd.deriv] at e
  simpa [leviForm2] using e.symm

private lemma projection_mul_vec_is_tangent (hC : ConeGeometry3)
    (hs : ∀ y ∈ C.periodPoints2, ∀ V, C.IsTangent2 y V ↔ V ∈ Submodule.span ℂ (Set.range fun i => field σ i y))
    {y : ComplexVec N} (hy : y ∈ C.periodPoints2) (hμ : LinearIndependent ℂ fun a => field σ (μ a) y) (V : ComplexVec N) :
    C.IsTangent2 y (frameProjection (fun a => field σ (μ a) y) *ᵥ V) :=
  (mem_span_fields_iff_tangent hC hs hy hμ _).1 (frame_projection_mul_vec_mem_span _ V)

private lemma projection_mul_vec_eq_of_tangent (hC : ConeGeometry3)
    (hs : ∀ y ∈ C.periodPoints2, ∀ V, C.IsTangent2 y V ↔ V ∈ Submodule.span ℂ (Set.range fun i => field σ i y))
    {y W : ComplexVec N} (hy : y ∈ C.periodPoints2) (hμ : LinearIndependent ℂ fun a => field σ (μ a) y) (hW : C.IsTangent2 y W) :
    frameProjection (fun a => field σ (μ a) y) *ᵥ W = W :=
  frame_projection_fixes_span hμ ((mem_span_fields_iff_tangent hC hs hy hμ W).2 hW)

private lemma projection_eq_of_tangent_iff2 (hC : ConeGeometry3)
    (hs : ∀ y ∈ C.periodPoints2, ∀ V, C.IsTangent2 y V ↔ V ∈ Submodule.span ℂ (Set.range fun i => field σ i y))
    {y y' : ComplexVec N} (hy : y ∈ C.periodPoints2) (hy' : y' ∈ C.periodPoints2) (hμ : LinearIndependent ℂ fun a => field σ (μ a) y)
    (hν : LinearIndependent ℂ fun a => field σ (ν a) y') (h : ∀ W, C.IsTangent2 y W ↔ C.IsTangent2 y' W) :
    frameProjection (fun a => field σ (μ a) y) = frameProjection (fun a => field σ (ν a) y') :=
  frame_projection_eq_of_span_eq hμ hν (Submodule.ext fun W => by rw [mem_span_fields_iff_tangent hC hs hy hμ, mem_span_fields_iff_tangent hC hs hy' hν, h])

end Cone

open Classical in
private def tangentMetricMatrix (C : Cone N n) (σ : Fin R → Fin N → MvPolynomial (Fin N) ℂ) (y : ComplexVec N) :
    Matrix (Fin N) (Fin N) ℂ :=
  if h : y ∈ C.periodPoints2 ∧ ∃ μ : Fin (n + 1) → Fin R, LinearIndependent ℂ fun a => field σ (μ a) y then
    projectedMinorMetricMatrix σ h.2.choose y else 0

private lemma cone_metric_matrix_eq_projected_minor {C : Cone N n} {σ : Fin R → Fin N → MvPolynomial (Fin N) ℂ} {μ : Fin (n + 1) → Fin R}
    (hL : leviFormCalculus) (hG : GramExistenceAndDeterminantChange) (hC : ConeGeometry3)
    (hs : ∀ y ∈ C.periodPoints2, ∀ V, C.IsTangent2 y V ↔ V ∈ Submodule.span ℂ (Set.range fun i => field σ i y))
    {y : ComplexVec N} (hy : y ∈ C.periodPoints2) (hμ : LinearIndependent ℂ fun a => field σ (μ a) y) :
    tangentMetricMatrix C σ y = projectedMinorMetricMatrix σ μ y := by
  have h : y ∈ C.periodPoints2 ∧ ∃ μ : Fin (n + 1) → Fin R, LinearIndependent ℂ fun a => field σ (μ a) y := ⟨hy, μ, hμ⟩
  unfold tangentMetricMatrix
  split_ifs
  have hν := h.2.choose_spec
  apply matrix_eq_of_quadratic_forms_eq
  intro V
  rw [projected_minor_matrix_form_eq, projected_minor_matrix_form_eq, projection_eq_of_tangent_iff2 hC hs hy hy hν hμ fun _ => Iff.rfl,
    minor_form_eq_of_tangent hL hG hC hs hy hν hμ (projection_mul_vec_is_tangent hC hs hy hμ V)]

theorem base_input2 : MetricMatrixExistsOfBaseAndIdempotence := by
  intro hL hG hC N n C
  obtain ⟨-, ⟨R, e, σ, -, hs⟩, -⟩ := hC N n C
  have hOfEq : ∀ M : Matrix (Fin N) (Fin N) ℂ, Matrix.of (M : Fin N → Fin N → ℂ) = M := fun _ => rfl
  refine ⟨tangentMetricMatrix C σ, ?_, ?_, ?_⟩
  · intro y₀ hy₀
    obtain ⟨μ, hμ⟩ := exists_independent_field_family hC hs hy₀
    have heq : tangentMetricMatrix C σ =ᶠ[𝓝[C.periodPoints2] y₀] projectedMinorMetricMatrix σ μ := by
      filter_upwards [self_mem_nhdsWithin, (eventually_linear_independent_fields hG hμ).filter_mono nhdsWithin_le_nhds] with y hy hWitness
      exact cone_metric_matrix_eq_projected_minor hL hG hC hs hy hWitness
    refine (ContinuousAt.continuousWithinAt ?_).congr_of_eventuallyEq heq (cone_metric_matrix_eq_projected_minor hL hG hC hs hy₀ hμ)
    have hF : Continuous fun y => fun a => field σ (μ a) y :=
      continuous_pi fun a => continuous_pi fun l => MvPolynomial.continuous_eval _
    have hP := continuousAt_frame_projection hF.continuousAt hμ
    have hIndexJ := (continuous_polynomial_jacobian (minorPolynomials σ μ)).continuousAt (x := y₀)
    have hQ : ContinuousAt (fun y => projectiveFormMatrix (minorVector fun a => field σ (μ a) y)) y₀ :=
      (continuousAt_projective_form_matrix ((minors_ne_zero_iff_independent hG _).2 hμ)).comp
        (f := fun y => minorVector fun a => field σ (μ a) y) (continuous_field_minors σ μ).continuousAt
    unfold projectedMinorMetricMatrix
    fun_prop
  · intro y hy
    obtain ⟨μ, hμ⟩ := exists_independent_field_family hC hs hy
    have hK := cone_metric_matrix_eq_projected_minor hL hG hC hs hy hμ
    have hMinorPos : (projectedMinorMetricMatrix σ μ y).PosSemidef :=
      (projective_matrix_pos_semidef hG ((minors_ne_zero_iff_independent hG _).2 hμ)).conjTranspose_mul_mul_same _
    obtain ⟨hMapIdentity, ⟨V, hV⟩, -⟩ := (hC N n C).2.2 y hy
    refine ⟨by rw [hK]; exact hMinorPos, ?_, fun c hc => ?_⟩
    · have hyT : C.IsTangent2 y y := by simpa using hV.2.1 0
      rw [hK, hOfEq, ← hMinorPos.dotProduct_mulVec_zero_iff, projected_minor_matrix_form_eq,
        projection_mul_vec_eq_of_tangent hC hs hy              hμ hyT]
      simpa using minor_form_self_eq_zero hL hG hC    hs hy hμ
    · obtain ⟨hCoeff3, htan⟩ := hMapIdentity c hc
      obtain ⟨ν, hν⟩ := exists_independent_field_family hC hs hCoeff3
      have hiff : ∀ W, C.IsTangent2 (c • y) W ↔ C.IsTangent2 y W := fun W =>
        ⟨fun h => by simpa [smul_smul, inv_mul_cancel₀ hc] using ((hC N n C).2.2 _ hCoeff3).1 c⁻¹ (inv_ne_zero hc) |>.2 W h,
          htan W⟩
      rw [hK, cone_metric_matrix_eq_projected_minor hL hG hC hs hCoeff3 hν]
      have hm : projectedMinorMetricMatrix σ μ y = (‖c‖ ^ 2 : ℝ) • projectedMinorMetricMatrix σ ν (c • y) := by
        apply matrix_eq_of_quadratic_forms_eq
        intro W
        rw [Matrix.smul_mulVec, dotProduct_smul, projected_minor_matrix_form_eq, projected_minor_matrix_form_eq,
          projection_eq_of_tangent_iff2 hC hs hCoeff3 hy hν hμ hiff]
        have hT := projection_mul_vec_is_tangent hC hs hy hμ W
        have key := minor_form_eq_smul_of_tangent hL hG hC hs hc hy hμ hν (is_tangent_smul hT c⁻¹)
        rw [smul_inv_smul₀ hc, minor_projective_metric_sq_smul] at key
        rw [← key, Complex.real_smul, ← Complex.ofReal_mul, norm_inv, ← mul_assoc, ← mul_pow,
          mul_inv_cancel₀ (norm_ne_zero_iff.2 hc), one_pow, one_mul]
      exact hm
  · intro X B z hX hB hF
    have hy := hF.self_of_nhds.1
    obtain ⟨μ, hμ⟩ := exists_independent_field_family hC hs hy
    rw [realQuadraticForm, cone_metric_matrix_eq_projected_minor hL hG hC hs hy hμ, hOfEq, projected_minor_matrix_form_eq, Complex.ofReal_re,
      projection_mul_vec_eq_of_tangent hC hs hy hμ (tangent_deriv_of_eventually_mem hX.differentiableAt (hF.mono fun _ ht => ht.1))]
    exact levi_log_gram_eq_minor_form hL hG hC hs hX hB hF hμ

end ArithmeticCore.Hyperbolic2
