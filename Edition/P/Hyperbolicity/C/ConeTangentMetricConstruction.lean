/- Reading edition
Constructs a matrix from polynomial minors and tangent projections, proving independence
of the chosen frames, invariance under simultaneous rescaling and vanishing in the radial
direction.
-/

import P.Hyperbolicity.P.ProofStepInterfaceProps
import P.Hyperbolicity.P.PolynomialJacobianAlongAnalyticCurves
import P.Hyperbolicity.F.FrameMinorsAndLogGramLeviForm
import P.Hyperbolicity.F.FrameProjectionsAndProjectiveMatrices

noncomputable section

open MeasureTheory Metric Set Filter Topology Complex Matrix
open scoped ContDiff ComplexOrder

namespace ArithmeticCore.Hyperbolic2.Log2

open ComplexBranchEstimates.MetricMatrixExistsOfBaseAndIdempotence.PolynomialJacobianCalculus ComplexBranchEstimates.MetricMatrixExistsOfBaseAndIdempotence.FrameMinorInvariance
  ComplexBranchEstimates.MetricMatrixExistsOfBaseAndIdempotence.FrameAndProjectiveMatrices MvPolynomial

variable {N n R M : ℕ}

private def evalRow2 (σ : Fin R → Fin M → MvPolynomial (Fin N) ℂ) (i : Fin R) (y : ComplexVec N) : ComplexVec M :=
  fun l => eval y (σ i l)

private def minorPolynomials (σ : Fin R → Fin M → MvPolynomial (Fin N) ℂ) (μ : Fin (n + 1) → Fin R) :
    Fin (Fintype.card (Fin (n + 1) → Fin M)) → MvPolynomial (Fin N) ℂ :=
  fun m => (Matrix.of fun a b => σ (μ a) ((Fintype.equivFin (Fin (n + 1) → Fin M)).symm m b)).det

private lemma eval_minor_polynomials (σ : Fin R → Fin M → MvPolynomial (Fin N) ℂ) (μ : Fin (n + 1) → Fin R)
    (y : ComplexVec N) : (fun m => eval y (minorPolynomials σ μ m)) = minorVector (fun a => evalRow2 σ (μ a) y) := by
  funext m
  simp only [minorPolynomials, minorVector, columnMinor, evalRow2]
  rw [RingHom.map_det]
  rfl

private lemma continuous_evaluated_minors (σ : Fin R → Fin M → MvPolynomial (Fin N) ℂ) (μ : Fin (n + 1) → Fin R) :
    Continuous fun y => minorVector fun a => evalRow2 σ (μ a) y := by
  have : (fun y => minorVector fun a => evalRow2 σ (μ a) y) = fun y m => eval y (minorPolynomials σ μ m) :=
    funext fun y => (eval_minor_polynomials σ μ y).symm
  rw [this]
  exact continuous_pi fun m => MvPolynomial.continuous_eval _

private lemma eventually_independent_rows (hG : GramExistenceAndDeterminantChange) {σ : Fin R → Fin M → MvPolynomial (Fin N) ℂ}
    {μ : Fin (n + 1) → Fin R} {y : ComplexVec N} (hμ : LinearIndependent ℂ fun a => evalRow2 σ (μ a) y) :
    ∀ᶠ x in 𝓝 y, LinearIndependent ℂ fun a => evalRow2 σ (μ a) x :=
  ((continuous_evaluated_minors σ μ).continuousAt.eventually_ne ((minors_ne_zero_iff_independent hG _).2 hμ)).mono
    fun _ hx => (minors_ne_zero_iff_independent hG _).1 hx

private lemma eval_smul_of_homogeneous28 {p : MvPolynomial (Fin N) ℂ} {d : ℕ} (hp : p.IsHomogeneous d) (c : ℂ)
    (y : ComplexVec N) : eval (c • y) p = c ^ d * eval y p := by
  rw [eval_eq, eval_eq, Finset.mul_sum]
  refine Finset.sum_congr rfl fun s hs => ?_
  simp only [Pi.smul_apply, smul_eq_mul, mul_pow, Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum]
  rw [← hp.degree_eq_sum_deg_support hs]
  ring

private lemma eval_row_smul {σ : Fin R → Fin M → MvPolynomial (Fin N) ℂ} {d : ℕ} (hσ : ∀ i l, (σ i l).IsHomogeneous d)
    (c : ℂ) (y : ComplexVec N) (i : Fin R) : evalRow2 σ i (c • y) = c ^ d • evalRow2 σ i y := by
  funext l
  simp [evalRow2, eval_smul_of_homogeneous28 (hσ i l)]

private def minorForm (σ : Fin R → Fin M → MvPolynomial (Fin N) ℂ) (μ : Fin (n + 1) → Fin R) (y W : ComplexVec N) : ℝ :=
  projectiveMetricSq (minorVector fun a => evalRow2 σ (μ a) y) (jacobianMatrix5 (minorPolynomials σ μ) y *ᵥ W)

private def projectedMinorMatrix (ρ : Fin R → Fin M → MvPolynomial (Fin N) ℂ) (μ : Fin (n + 1) → Fin R) {S : ℕ}
    (σ : Fin S → Fin N → MvPolynomial (Fin N) ℂ) (ν : Fin (n + 1) → Fin S) (y : ComplexVec N) :
    Matrix (Fin N) (Fin N) ℂ :=
  (jacobianMatrix5 (minorPolynomials ρ μ) y * frameProjection (fun a => evalRow2 σ (ν a) y))ᴴ *
    projectiveFormMatrix (minorVector fun a => evalRow2 ρ (μ a) y) *
      (jacobianMatrix5 (minorPolynomials ρ μ) y * frameProjection (fun a => evalRow2 σ (ν a) y))

private lemma projected_minor_matrix_apply (ρ : Fin R → Fin M → MvPolynomial (Fin N) ℂ) (μ : Fin (n + 1) → Fin R)
    {S : ℕ} (σ : Fin S → Fin N → MvPolynomial (Fin N) ℂ) (ν : Fin (n + 1) → Fin S) (y V : ComplexVec N) :
    star V ⬝ᵥ projectedMinorMatrix ρ μ σ ν y *ᵥ V = (minorForm ρ μ y (frameProjection (fun a => evalRow2 σ (ν a) y) *ᵥ V) : ℂ) := by
  rw [projectedMinorMatrix, quadratic_form_conj_transpose_mul2, projective_matrix_quadratic_form, minorForm,
    ← mulVec_mulVec]

private lemma projective_form_smul_vector2 (y V : ComplexVec N) (a : ℂ) : projectiveMetricSq y (a • V) = ‖a‖ ^ 2 * projectiveMetricSq y V := by
  simp only [projectiveMetricSq, normSq2, dotProduct_smul, Pi.smul_apply, smul_eq_mul, norm_mul, mul_pow, ← Finset.mul_sum]
  ring

private lemma minor_form_smul_vector (σ : Fin R → Fin M → MvPolynomial (Fin N) ℂ) (μ : Fin (n + 1) → Fin R)
    (y W : ComplexVec N) (a : ℂ) : minorForm σ μ y (a • W) = ‖a‖ ^ 2 * minorForm σ μ y W := by
  rw [minorForm, mulVec_smul, projective_form_smul_vector2, minorForm]

private lemma levi_log_gram_eq_minor_form (hL : leviFormCalculus) (hG : GramExistenceAndDeterminantChange) {σ : Fin R → Fin M → MvPolynomial (Fin N) ℂ}
    {μ : Fin (n + 1) → Fin R} {X : ℂ → ComplexVec N} {B : ℂ → Fin (n + 1) → ComplexVec M} {z : ℂ} (hX : AnalyticAt ℂ X z)
    (hB : AnalyticAt ℂ B z) (hli : LinearIndependent ℂ (B z))
    (hμ : LinearIndependent ℂ fun a => evalRow2 σ (μ a) (X z))
    (hSpan : ∀ᶠ t in 𝓝 z, ∀ a, evalRow2 σ (μ a) (X t) ∈ Submodule.span ℂ (Set.range (B t))) :
    leviForm2 (fun t => Real.log (blockMinGram (B t))) z 1 = minorForm σ μ (X z) (deriv X z) := by
  have hB' : AnalyticAt ℂ (fun t a => evalRow2 σ (μ a) (X t)) z :=
    analyticAt_polynomial_array_eval (fun a l => σ (μ a) l) hX
  rw [levi_log_gram_eq_projective_minors hL hG hB hli, projective_minors_eq_of_local_span hG hB hB' hli hμ hSpan]
  have : (fun t => minorVector fun a => evalRow2 σ (μ a) (X t)) = fun t m => eval (X t) (minorPolynomials σ μ m) :=
    funext fun t => (eval_minor_polynomials σ μ (X t)).symm
  rw [this, (has_deriv_at_polynomial_family (minorPolynomials σ μ) hX.differentiableAt.hasDerivAt).deriv]
  rfl

private lemma tangent_smul {C : Cone N n} {y V : ComplexVec N} (h : C.IsTangent2 y V) (a : ℂ) :
    C.IsTangent2 y (a • V) := fun j => by rw [dotProduct_smul, h j, smul_zero]

section Cone

variable {C : Cone N n} {σ : Fin R → Fin N → MvPolynomial (Fin N) ℂ} {ν : Fin (n + 1) → Fin R}

private lemma eval_row_tangent
    (hs : ∀ y ∈ C.periodPoints2, ∀ V, C.IsTangent2 y V ↔ V ∈ Submodule.span ℂ (Set.range fun i => evalRow2 σ i y))
    {y : ComplexVec N} (hy : y ∈ C.periodPoints2) (i : Fin R) : C.IsTangent2 y (evalRow2 σ i y) :=
  (hs y hy _).2 (Submodule.subset_span ⟨i, rfl⟩)

private lemma mem_frame_span_iff_tangent (hC : ConeGeometry3)
    (hs : ∀ y ∈ C.periodPoints2, ∀ V, C.IsTangent2 y V ↔ V ∈ Submodule.span ℂ (Set.range fun i => evalRow2 σ i y))
    {y : ComplexVec N} (hy : y ∈ C.periodPoints2) (hν : LinearIndependent ℂ fun a => evalRow2 σ (ν a) y) (W : ComplexVec N) :
    W ∈ Submodule.span ℂ (Set.range fun a => evalRow2 σ (ν a) y) ↔ C.IsTangent2 y W := by
  refine ⟨fun hW => (hs y hy W).2 (Submodule.span_mono ?_ hW), fun hW =>
    ((hC N n C).2.2 y hy).2.2.1 _ ⟨hy, fun a => eval_row_tangent hs hy _, hν⟩ W hW⟩
  rintro _ ⟨a, rfl⟩
  exact ⟨ν a, rfl⟩

private lemma exists_independent_tangent_rows (hC : ConeGeometry3)
    (hs : ∀ y ∈ C.periodPoints2, ∀ V, C.IsTangent2 y V ↔ V ∈ Submodule.span ℂ (Set.range fun i => evalRow2 σ i y))
    {y : ComplexVec N} (hy : y ∈ C.periodPoints2) : ∃ ν : Fin (n + 1) → Fin R, LinearIndependent ℂ fun a => evalRow2 σ (ν a) y := by
  obtain ⟨-, ⟨V, hV⟩, hClosed27, -⟩ := (hC N n C).2.2 y hy
  have homogeneous_eq_span_variable_pow : Submodule.span ℂ (Set.range fun i => evalRow2 σ i y) =
      Submodule.span ℂ (Set.range (Fin.cons y V : Fin (n + 1) → ComplexVec N)) := by
    apply le_antisymm <;> rw [Submodule.span_le] <;> rintro _ ⟨i, rfl⟩
    · exact hClosed27 _ hV _ (eval_row_tangent hs hy i)
    · exact (hs y hy _).1 (hV.2.1 i)
  obtain ⟨κ, a, ha, hSpanEq22, hli⟩ := exists_linearIndependent' (K := ℂ) (fun i => evalRow2 σ i y)
  have : Finite κ := Finite.of_injective a ha
  have := Fintype.ofFinite κ
  have hcard : Fintype.card κ = n + 1 := by
    have h1 := finrank_span_eq_card hli
    have h2 := finrank_span_eq_card hV.2.2
    rw [hSpanEq22, homogeneous_eq_span_variable_pow, h2] at h1
    simpa using h1.symm
  exact ⟨a ∘ (Fintype.equivFinOfCardEq hcard).symm, hli.comp _ (Fintype.equivFinOfCardEq hcard).symm.injective⟩

private lemma deriv_tangent {X : ℂ → ComplexVec N} {z : ℂ} (hX : DifferentiableAt ℂ X z)
    (hEventually44 : ∀ᶠ t in 𝓝 z, X t ∈ C.periodPoints2) : C.IsTangent2 (X z) (deriv X z) := by
  intro j
  have h1 := has_deriv_at_eval_along_curve (C.eqn j) hX.hasDerivAt
  have h2 : (fun s => eval (X s) (C.eqn j)) =ᶠ[𝓝 z] fun _ => 0 := hEventually44.mono fun t ht => ht.2 j
  rw [← h1.deriv, h2.deriv_eq]
  simp

private lemma exists_analytic_tangent_curve (hC : ConeGeometry3) {y W : ComplexVec N} (hy : y ∈ C.periodPoints2) (hW : C.IsTangent2 y W) :
    ∃ X : ℂ → ComplexVec N, AnalyticAt ℂ X 0 ∧ X 0 = y ∧ deriv X 0 = W ∧ ∀ᶠ t in 𝓝 0, X t ∈ C.periodPoints2 := by
  obtain ⟨-, ⟨V, hV⟩, hClosed27, hTransform4, -⟩ := (hC N n C).2.2 y hy
  obtain ⟨χ, hChiAnalytic, hInitial, hChiSpec4⟩ := hTransform4 V hV
  obtain ⟨c, hc⟩ := (Submodule.mem_span_range_iff_exists_fun ℂ).1 (hClosed27 _ hV W hW)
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

private lemma projection_tangent (hC : ConeGeometry3)
    (hs : ∀ y ∈ C.periodPoints2, ∀ V, C.IsTangent2 y V ↔ V ∈ Submodule.span ℂ (Set.range fun i => evalRow2 σ i y))
    {y : ComplexVec N} (hy : y ∈ C.periodPoints2) (hν : LinearIndependent ℂ fun a => evalRow2 σ (ν a) y) (V : ComplexVec N) :
    C.IsTangent2 y (frameProjection (fun a => evalRow2 σ (ν a) y) *ᵥ V) :=
  (mem_frame_span_iff_tangent hC hs hy hν _).1 (frame_projection_mul_vec_mem_span _ V)

private lemma projection_eq_self_of_tangent (hC : ConeGeometry3)
    (hs : ∀ y ∈ C.periodPoints2, ∀ V, C.IsTangent2 y V ↔ V ∈ Submodule.span ℂ (Set.range fun i => evalRow2 σ i y))
    {y W : ComplexVec N} (hy : y ∈ C.periodPoints2) (hν : LinearIndependent ℂ fun a => evalRow2 σ (ν a) y) (hW : C.IsTangent2 y W) :
    frameProjection (fun a => evalRow2 σ (ν a) y) *ᵥ W = W :=
  frame_projection_fixes_span hν ((mem_frame_span_iff_tangent hC hs hy hν W).2 hW)

private lemma projection_eq_of_tangent_iff (hC : ConeGeometry3)
    (hs : ∀ y ∈ C.periodPoints2, ∀ V, C.IsTangent2 y V ↔ V ∈ Submodule.span ℂ (Set.range fun i => evalRow2 σ i y))
    {ν' : Fin (n + 1) → Fin R} {y y' : ComplexVec N} (hy : y ∈ C.periodPoints2) (hy' : y' ∈ C.periodPoints2)
    (hν : LinearIndependent ℂ fun a => evalRow2 σ (ν a) y) (hν' : LinearIndependent ℂ fun a => evalRow2 σ (ν' a) y')
    (h : ∀ W, C.IsTangent2 y W ↔ C.IsTangent2 y' W) :
    frameProjection (fun a => evalRow2 σ (ν a) y) = frameProjection (fun a => evalRow2 σ (ν' a) y') :=
  frame_projection_eq_of_span_eq hν hν' (Submodule.ext fun W => by rw [mem_frame_span_iff_tangent hC hs hy hν, mem_frame_span_iff_tangent hC hs hy' hν', h])

end Cone

section Pair

variable {C : Pair N n}

private lemma finrank_value_row_span {y : ComplexVec N} (hy : y ∈ C.periodPoints2) :
    Module.finrank ℂ (Submodule.span ℂ (Set.range fun i => evalRow2 C.value i y)) = n + 1 := by
  have h := (C.fibre y hy).2.1
  rw [Matrix.rank_eq_finrank_span_row] at h
  exact h

private lemma exists_independent_value_rows {y : ComplexVec N} (hy : y ∈ C.periodPoints2) :
    ∃ μ : Fin (n + 1) → Fin C.R, LinearIndependent ℂ fun a => evalRow2 C.value (μ a) y := by
  obtain ⟨κ, a, ha, hSpanEq22, hli⟩ := exists_linearIndependent' (K := ℂ) (fun i => evalRow2 C.value i y)
  have : Finite κ := Finite.of_injective a ha
  have := Fintype.ofFinite κ
  have hcard : Fintype.card κ = n + 1 := by
    have h1 := finrank_span_eq_card hli
    rw [hSpanEq22, finrank_value_row_span hy] at h1
    exact h1.symm
  exact ⟨a ∘ (Fintype.equivFinOfCardEq hcard).symm, hli.comp _ (Fintype.equivFinOfCardEq hcard).symm.injective⟩

private lemma value_row_mem_selected_span {y : ComplexVec N} {μ : Fin (n + 1) → Fin C.R} (hy : y ∈ C.periodPoints2)
    (hμ : LinearIndependent ℂ fun a => evalRow2 C.value (μ a) y) (i : Fin C.R) :
    evalRow2 C.value i y ∈ Submodule.span ℂ (Set.range fun a => evalRow2 C.value (μ a) y) := by
  have hle : Submodule.span ℂ (Set.range fun a => evalRow2 C.value (μ a) y) ≤
      Submodule.span ℂ (Set.range fun i => evalRow2 C.value i y) :=
    Submodule.span_mono (by rintro _ ⟨a, rfl⟩; exact ⟨μ a, rfl⟩)
  rw [Submodule.eq_of_le_of_finrank_eq hle (by
    rw [finrank_span_eq_card hμ, finrank_value_row_span hy, Fintype.card_fin])]
  exact Submodule.subset_span ⟨i, rfl⟩

private lemma value_row_mem_frame_span (hP : PairFrameProperties) {y : ComplexVec N} {c : Fin n → ComplexVec C.R}
    (hc : C.IsPolyBasis y c) (i : Fin C.R) : evalRow2 C.value i y ∈ Submodule.span ℂ (Set.range (C.valueFrame y c)) := by
  obtain ⟨a₀, a, h, -⟩ := ((hP N n C y hc.1).2.1 c hc).1 (Pi.single i 1)
  have hAction4 : evalFieldCombination C.value y (Pi.single i 1) = evalRow2 C.value i y := by
    funext l
    simp [evalFieldCombination, evalRow2, Pi.single_apply]
  rw [← hAction4, h]
  refine Submodule.add_mem _ (Submodule.smul_mem _ _ (Submodule.subset_span ⟨0, rfl⟩))
    (Submodule.sum_mem _ fun j _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨j.succ, ?_⟩))
  simp [Pair.valueFrame]

private lemma analyticAt_polynomial_eval2 (p : MvPolynomial (Fin N) ℂ) {X : ℂ → ComplexVec N} {z : ℂ}
    (hX : AnalyticAt ℂ X z) : AnalyticAt ℂ (fun t => eval (X t) p) z := by
  rw [analyticAt_iff_eventually_differentiableAt]
  filter_upwards [hX.eventually_analyticAt] with s hs
  exact (has_deriv_at_eval_along_curve p hs.differentiableAt.hasDerivAt).differentiableAt

private lemma analyticAt_value_frame {X : ℂ → ComplexVec N} {c : ℂ → Fin n → ComplexVec C.R} {z : ℂ} (hX : AnalyticAt ℂ X z)
    (hc : AnalyticAt ℂ c z) : AnalyticAt ℂ (fun t => C.valueFrame (X t) (c t)) z := by
  rw [analyticAt_pi_iff]
  intro a
  rw [analyticAt_pi_iff]
  intro l
  cases a using Fin.cases with
  | zero => simpa [Pair.valueFrame] using analyticAt_polynomial_eval2 (C.euler l) hX
  | succ j =>
    simp only [Pair.valueFrame, Fin.cons_succ, evalFieldCombination]
    exact Finset.analyticAt_fun_sum _ fun i _ =>
      (analyticAt_pi_iff.1 (analyticAt_pi_iff.1 hc j) i).mul (analyticAt_polynomial_eval2 _ hX)

private lemma minor_form_independent_of_frame (hL : leviFormCalculus) (hG : GramExistenceAndDeterminantChange) (hC : ConeGeometry3) {μ μ' : Fin (n + 1) → Fin C.R}
    {y W : ComplexVec N} (hy : y ∈ C.periodPoints2) (hμ : LinearIndependent ℂ fun a => evalRow2 C.value (μ a) y)
    (hμ' : LinearIndependent ℂ fun a => evalRow2 C.value (μ' a) y) (hW : C.IsTangent2 y W) :
    minorForm C.value μ y W = minorForm C.value μ' y W := by
  obtain ⟨X, hX, hStartEq2, hDerivEq20, hEventually45⟩ := exists_analytic_tangent_curve hC hy hW
  subst hStartEq2 hDerivEq20
  have hB : AnalyticAt ℂ (fun t a => evalRow2 C.value (μ a) (X t)) 0 :=
    analyticAt_polynomial_array_eval (fun a l => C.value (μ a) l) hX
  have hEventually43 : ∀ᶠ t in 𝓝 0, X t ∈ C.periodPoints2 ∧ LinearIndependent ℂ fun a => evalRow2 C.value (μ a) (X t) :=
    hEventually45.and (hX.continuousAt.tendsto.eventually (eventually_independent_rows hG hμ))
  rw [← levi_log_gram_eq_minor_form hL hG hX hB hμ hμ (hEventually43.mono fun t ht a => value_row_mem_selected_span ht.1 ht.2 _),
    ← levi_log_gram_eq_minor_form hL hG hX hB hμ hμ' (hEventually43.mono fun t ht a => value_row_mem_selected_span ht.1 ht.2 _)]

private lemma minor_form_rescale (hL : leviFormCalculus) (hG : GramExistenceAndDeterminantChange) (hC : ConeGeometry3) {μ ν : Fin (n + 1) → Fin C.R}
    {y W : ComplexVec N} {c : ℂ} (hy : y ∈ C.periodPoints2) (hμ : LinearIndependent ℂ fun a => evalRow2 C.value (μ a) y)
    (hν : LinearIndependent ℂ fun a => evalRow2 C.value (ν a) (c • y)) (hW : C.IsTangent2 y W) :
    minorForm C.value μ y W = minorForm C.value ν (c • y) (c • W) := by
  obtain ⟨X, hX, hStartEq2, hDerivEq20, hEventually45⟩ := exists_analytic_tangent_curve hC hy hW
  subst hStartEq2 hDerivEq20
  have hB : AnalyticAt ℂ (fun t a => evalRow2 C.value (μ a) (X t)) 0 :=
    analyticAt_polynomial_array_eval (fun a l => C.value (μ a) l) hX
  have hEventually43 : ∀ᶠ t in 𝓝 0, X t ∈ C.periodPoints2 ∧ LinearIndependent ℂ fun a => evalRow2 C.value (μ a) (X t) :=
    hEventually45.and (hX.continuousAt.tendsto.eventually (eventually_independent_rows hG hμ))
  have e1 := levi_log_gram_eq_minor_form hL hG hX hB hμ hμ (hEventually43.mono fun t ht a => value_row_mem_selected_span ht.1 ht.2 _)
  have e2 := levi_log_gram_eq_minor_form (X := fun t => c • X t) (μ := ν) hL hG (hX.const_smul (c := c)) hB hμ hν
    (hEventually43.mono fun t ht a => by
      rw [eval_row_smul C.degrees.2.1]
      exact Submodule.smul_mem _ _ (value_row_mem_selected_span ht.1 ht.2 _))
  rw [← deriv_const_smul c hX.differentiableAt]
  exact e1.symm.trans e2

private lemma minor_form_radial_zero (hL : leviFormCalculus) (hG : GramExistenceAndDeterminantChange) {μ : Fin (n + 1) → Fin C.R} {y : ComplexVec N}
    (hμ : LinearIndependent ℂ fun a => evalRow2 C.value (μ a) y) : minorForm C.value μ y y = 0 := by
  have hd : HasDerivAt (fun t : ℂ => (1 + t) • y) ((1 : ℂ) • y) 0 :=
    ((hasDerivAt_id (0 : ℂ)).const_add 1).smul_const y
  have hX : AnalyticAt ℂ (fun t : ℂ => (1 + t) • y) 0 := (analyticAt_const.add analyticAt_id).smul analyticAt_const
  have hB : AnalyticAt ℂ (fun (_ : ℂ) a => evalRow2 C.value (μ a) y) 0 := analyticAt_const
  have hμ0 : LinearIndependent ℂ fun a => evalRow2 C.value (μ a) ((1 + (0 : ℂ)) • y) := by
    rw [add_zero, one_smul]
    exact hμ
  have hSpan : ∀ᶠ t in 𝓝 (0 : ℂ), ∀ a, evalRow2 C.value (μ a) ((1 + t) • y) ∈
      Submodule.span ℂ (Set.range fun a => evalRow2 C.value (μ a) y) := Eventually.of_forall fun t a => by
    rw [eval_row_smul C.degrees.2.1]
    exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨a, rfl⟩)
  have e := levi_log_gram_eq_minor_form hL hG hX hB hμ hμ0 hSpan
  rw [hd.deriv] at e
  simpa [leviForm2] using e.symm

end Pair

open Classical in
private def coneMetricMatrix (C : Pair N n) (σ : Fin R → Fin N → MvPolynomial (Fin N) ℂ) (y : ComplexVec N) :
    Matrix (Fin N) (Fin N) ℂ :=
  if h : y ∈ C.periodPoints2 ∧ (∃ μ : Fin (n + 1) → Fin C.R, LinearIndependent ℂ fun a => evalRow2 C.value (μ a) y) ∧
      ∃ ν : Fin (n + 1) → Fin R, LinearIndependent ℂ fun a => evalRow2 σ (ν a) y then
    projectedMinorMatrix C.value h.2.1.choose σ h.2.2.choose y else 0

private lemma cone_metric_matrix_eq_projected {C : Pair N n} {σ : Fin R → Fin N → MvPolynomial (Fin N) ℂ} {μ : Fin (n + 1) → Fin C.R}
    {ν : Fin (n + 1) → Fin R} (hL : leviFormCalculus) (hG : GramExistenceAndDeterminantChange) (hC : ConeGeometry3)
    (hs : ∀ y ∈ C.periodPoints2, ∀ V, C.IsTangent2 y V ↔ V ∈ Submodule.span ℂ (Set.range fun i => evalRow2 σ i y))
    {y : ComplexVec N} (hy : y ∈ C.periodPoints2) (hμ : LinearIndependent ℂ fun a => evalRow2 C.value (μ a) y)
    (hν : LinearIndependent ℂ fun a => evalRow2 σ (ν a) y) : coneMetricMatrix C σ y = projectedMinorMatrix C.value μ σ ν y := by
  have h : y ∈ C.periodPoints2 ∧ (∃ μ : Fin (n + 1) → Fin C.R, LinearIndependent ℂ fun a => evalRow2 C.value (μ a) y) ∧
      ∃ ν : Fin (n + 1) → Fin R, LinearIndependent ℂ fun a => evalRow2 σ (ν a) y := ⟨hy, ⟨μ, hμ⟩, ν, hν⟩
  rw [coneMetricMatrix, dite_eq_left h]
  apply matrix_eq_of_quadratic_forms_eq
  intro V
  rw [projected_minor_matrix_apply, projected_minor_matrix_apply,
    projection_eq_of_tangent_iff hC hs hy hy h.2.2.choose_spec hν fun _ => Iff.rfl,
    minor_form_independent_of_frame hL hG hC hy h.2.1.choose_spec hμ (projection_tangent hC hs hy hν V)]

theorem base_input2 : MetricMatrixExistsOfBaseAndIdempotence := by
  intro hL hG hC hP N n C
  obtain ⟨-, ⟨R, e, σ, -, hs⟩, -⟩ := hC N n C.toCone
  have hOfEq : ∀ M : Matrix (Fin N) (Fin N) ℂ, Matrix.of (M : Fin N → Fin N → ℂ) = M := fun _ => rfl
  refine ⟨coneMetricMatrix C σ, ?_, ?_, ?_⟩
  · intro y₀ hy₀
    obtain ⟨μ, hμ⟩ := exists_independent_value_rows hy₀
    obtain ⟨ν, hν⟩ := exists_independent_tangent_rows hC hs hy₀
    have heq : coneMetricMatrix C σ =ᶠ[𝓝[C.periodPoints2] y₀] projectedMinorMatrix C.value μ σ ν := by
      filter_upwards [self_mem_nhdsWithin, (eventually_independent_rows hG hμ).filter_mono nhdsWithin_le_nhds,
        (eventually_independent_rows hG hν).filter_mono nhdsWithin_le_nhds] with y hy h1 h2
      exact cone_metric_matrix_eq_projected hL hG hC hs hy h1 h2
    refine (ContinuousAt.continuousWithinAt ?_).congr_of_eventuallyEq heq (cone_metric_matrix_eq_projected hL hG hC hs hy₀ hμ hν)
    have hF : Continuous fun y => fun a => evalRow2 σ (ν a) y :=
      continuous_pi fun a => continuous_pi fun l => MvPolynomial.continuous_eval _
    have hP := continuousAt_frame_projection hF.continuousAt hν
    have hIndexJ := (continuous_polynomial_jacobian (minorPolynomials C.value μ)).continuousAt (x := y₀)
    have hQ : ContinuousAt (fun y => projectiveFormMatrix (minorVector fun a => evalRow2 C.value (μ a) y)) y₀ :=
      (continuousAt_projective_form_matrix ((minors_ne_zero_iff_independent hG _).2 hμ)).comp
        (f := fun y => minorVector fun a => evalRow2 C.value (μ a) y) (continuous_evaluated_minors C.value μ).continuousAt
    unfold projectedMinorMatrix
    fun_prop
  · intro y hy
    obtain ⟨μ, hμ⟩ := exists_independent_value_rows hy
    obtain ⟨ν, hν⟩ := exists_independent_tangent_rows hC hs hy
    have hK := cone_metric_matrix_eq_projected hL hG hC hs hy hμ hν
    have hMinorPos : (projectedMinorMatrix C.value μ σ ν y).PosSemidef :=
      (projective_matrix_pos_semidef hG ((minors_ne_zero_iff_independent hG _).2 hμ)).conjTranspose_mul_mul_same _
    obtain ⟨hMapIdentity, ⟨V, hV⟩, -⟩ := (hC N n C.toCone).2.2 y hy
    refine ⟨by rw [hK]; exact hMinorPos, ?_, fun c hc => ?_⟩
    · have hyT : C.IsTangent2 y y := by simpa using hV.2.1 0
      rw [hK, hOfEq, ← hMinorPos.dotProduct_mulVec_zero_iff, projected_minor_matrix_apply,
        projection_eq_self_of_tangent hC hs hy              hν hyT]
      simpa using minor_form_radial_zero hL hG hμ
    · obtain ⟨hCoeff3, htan⟩ := hMapIdentity c hc
      obtain ⟨μ', hμ'⟩ := exists_independent_value_rows hCoeff3
      obtain ⟨ν', hν'⟩ := exists_independent_tangent_rows hC hs hCoeff3
      have hiff : ∀ W, C.IsTangent2 (c • y) W ↔ C.IsTangent2 y W := by
        intro W
        refine ⟨fun h => ?_, htan W⟩
        have h' := (((hC N n C.toCone).2.2 _ hCoeff3).1 c⁻¹ (inv_ne_zero hc)).2 W h
        simpa [smul_smul, inv_mul_cancel₀ hc] using h'
      rw [hK, cone_metric_matrix_eq_projected hL hG hC hs hCoeff3 hμ' hν']
      have hm : projectedMinorMatrix C.value μ σ ν y = (‖c‖ ^ 2 : ℝ) • projectedMinorMatrix C.value μ' σ ν' (c • y) := by
        apply matrix_eq_of_quadratic_forms_eq
        intro W
        rw [Matrix.smul_mulVec, dotProduct_smul, projected_minor_matrix_apply, projected_minor_matrix_apply,
          projection_eq_of_tangent_iff hC hs hCoeff3 hy hν' hν hiff]
        have hT := projection_tangent hC hs hy hν W
        have key := minor_form_rescale hL hG hC hy hμ hμ' (tangent_smul hT c⁻¹)
        rw [smul_inv_smul₀ hc, minor_form_smul_vector] at key
        rw [← key, Complex.real_smul, ← Complex.ofReal_mul, norm_inv, ← mul_assoc, ← mul_pow,
          mul_inv_cancel₀ (norm_ne_zero_iff.2 hc), one_pow, one_mul]
      exact hm
  · intro X c z hX hc hF
    have hy := hF.self_of_nhds.1
    obtain ⟨μ, hμ⟩ := exists_independent_value_rows hy
    obtain ⟨ν, hν⟩ := exists_independent_tangent_rows hC hs hy
    rw [realQuadraticForm, cone_metric_matrix_eq_projected hL hG hC hs hy hμ hν, hOfEq, projected_minor_matrix_apply, Complex.ofReal_re,
      projection_eq_self_of_tangent hC hs hy hν (deriv_tangent hX.differentiableAt (hF.mono fun _ ht => ht.1))]
    exact levi_log_gram_eq_minor_form hL hG hX (analyticAt_value_frame hX hc) hF.self_of_nhds.2 hμ
      (hF.mono fun t ht _ => value_row_mem_frame_span hP ht _)

end ArithmeticCore.Hyperbolic2.Log2
