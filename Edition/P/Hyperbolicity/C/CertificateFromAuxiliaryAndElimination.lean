/- Reading edition
Defines a strict certificate condition on Hermitian coefficient matrices using vector
normalization and weighted Gram sums, proves linearity lemmas, and assembles these into
existence of a certificate.
-/

import P.Hyperbolicity.P.ProofStepInterfaceProps
import P.Hyperbolicity.W.WeightedOuterProductsAndPrincipalMinors
import P.Hyperbolicity.P.ProjectedGramTraceIdentities
import P.Hyperbolicity.P.PositiveMatrixDeterminantBounds
import P.Hyperbolicity.P.PhaseInvariantPolynomialSelection
import P.Hyperbolicity.H.HermitianFormsAndProjectedFactorization
import P.Hyperbolicity.Q.QuadraticLowerBoundStability
import P.Hyperbolicity.H.HermitianTraceFromLinearRelationsPart2

noncomputable section
open MeasureTheory Metric Set Filter Topology Complex Matrix
open scoped ComplexOrder

namespace ArithmeticCore.Hyperbolic2.Log2

open ArithmeticCore.Hyperbolic2.ComplexBranchEstimates.CertificateOfIdempotenceAndForms.WeightedOuterProductsAndPrincipalMinors
open ArithmeticCore.Hyperbolic2.ComplexBranchEstimates.CertificateOfIdempotenceAndForms.ProjectedFrameIdentities
open ArithmeticCore.Hyperbolic2.ComplexBranchEstimates.CertificateOfIdempotenceAndForms.PositiveMatrixDeterminantBounds
open ArithmeticCore.Hyperbolic2.ComplexBranchEstimates.CertificateOfIdempotenceAndForms.PhaseInvariantPolynomialSelection
open ArithmeticCore.Hyperbolic2.ComplexBranchEstimates.CertificateOfIdempotenceAndForms.HermitianFormsAndProjectedFactorization
open ArithmeticCore.Hyperbolic2.ComplexBranchEstimates.CertificateOfIdempotenceAndForms.QuadraticLowerBoundStability
open ArithmeticCore.Hyperbolic2.Log2.ComplexBranchEstimates.CertificateOfIdempotenceAndForms.HermitianTraceIdentity

private def normalizeVector {P : ℕ} (u : ComplexVec P) : ComplexVec P := ((Real.sqrt (normSq2 u))⁻¹ : ℂ) • u

private theorem sq_norm_smul {P : ℕ} (a : ℂ) (u : ComplexVec P) : normSq2 (a • u) = ‖a‖ ^ 2 * normSq2 u := by
  unfold normSq2
  simp only [Pi.smul_apply, smul_eq_mul, norm_mul, mul_pow, Finset.mul_sum]

private theorem sq_norm_pos_of_ne_zero4 {P : ℕ} {u : ComplexVec P} (hu : u ≠ 0) : 0 < normSq2 u := by
  obtain ⟨i, hi⟩ := Function.ne_iff.1 hu
  unfold normSq2
  exact lt_of_lt_of_le (pow_pos (norm_pos_iff.2 hi) 2)
    (Finset.single_le_sum (f := fun j => ‖u j‖ ^ 2) (fun j _ => by positivity) (Finset.mem_univ i))

private theorem norm_sq_normalize {P : ℕ} {u : ComplexVec P} (hu : u ≠ 0) : normSq2 (normalizeVector u) = 1 := by
  have hp := sq_norm_pos_of_ne_zero4 hu
  unfold normalizeVector
  rw [sq_norm_smul, norm_inv, Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg _), inv_pow,
    Real.sq_sqrt hp.le, inv_mul_cancel₀ hp.ne']

private theorem eq_sqrt_norm_sq_smul_normalize {P : ℕ} {u : ComplexVec P} (hu : u ≠ 0) :
    u = (Real.sqrt (normSq2 u) : ℂ) • normalizeVector u := by
  have hs : (Real.sqrt (normSq2 u) : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.2 (Real.sqrt_pos.2 (sq_norm_pos_of_ne_zero4 hu)).ne'
  unfold normalizeVector
  rw [smul_smul, mul_inv_cancel₀ hs, one_smul]

private theorem normalize_unit_smul {P : ℕ} (u : ComplexVec P) {a : ℂ} (ha : ‖a‖ = 1) :
    normalizeVector (a • u) = a • normalizeVector u := by
  unfold normalizeVector
  rw [sq_norm_smul, ha, one_pow, one_mul, smul_comm]

private theorem continuousAt_normalize {P : ℕ} {u : ComplexVec P} (hu : u ≠ 0) : ContinuousAt normalizeVector u := by
  have hc : Continuous (normSq2 (ι := Fin P)) :=
    continuous_finsetSum _ fun i _ => ((continuous_apply i).norm).pow 2
  have hs : (Real.sqrt (normSq2 u) : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.2 (Real.sqrt_pos.2 (sq_norm_pos_of_ne_zero4 hu)).ne'
  show ContinuousAt (fun v : ComplexVec P => ((Real.sqrt (normSq2 v))⁻¹ : ℂ) • v) u
  exact ((Complex.continuous_ofReal.comp (Real.continuous_sqrt.comp hc)).continuousAt.inv₀ hs).smul
    continuousAt_id

private theorem volume_sq_cons_smul {N n : ℕ} (hG : GramExistenceAndDeterminantChange) (a : ℂ) (u : ComplexVec N) (V : Fin n → ComplexVec N) :
    blockMinGram (Fin.cons (a • u) V : Fin (n + 1) → ComplexVec N) = ‖a‖ ^ 2 * blockMinGram (Fin.cons u V : Fin (n + 1) → ComplexVec N) := by
  have h := ((hG N (n + 1)).1 (Fin.cons u V : Fin (n + 1) → ComplexVec N)).2.2
    (Matrix.diagonal (Fin.cons a fun _ => 1))
  have hB : (fun i => ∑ j, Matrix.diagonal (Fin.cons a fun _ => (1 : ℂ)) i j •
      (Fin.cons u V : Fin (n + 1) → ComplexVec N) j) = (Fin.cons (a • u) V : Fin (n + 1) → ComplexVec N) := by
    funext i
    rw [Finset.sum_eq_single i (fun j _ hj => by rw [Matrix.diagonal_apply_ne _ hj.symm, zero_smul]) (by simp),
      Matrix.diagonal_apply_eq]
    refine Fin.cases ?_ (fun j => ?_) i <;> simp
  rw [hB, Matrix.det_diagonal, Fin.prod_univ_succ] at h
  simpa using h


private theorem eval_combination_eq_sum {N R P : ℕ} (σ : Fin R → Fin P → MvPolynomial (Fin N) ℂ) (y : ComplexVec N)
    (c : ComplexVec R) : evalFieldCombination σ y c = ∑ i, c i • fun l => MvPolynomial.eval y (σ i l) := by
  funext l
  simp [evalFieldCombination, Finset.sum_apply]

private def fieldVector {N n : ℕ} (C : Pair N n) (y : ComplexVec N) (i : Fin C.R) : ComplexVec N :=
  fun l => MvPolynomial.eval y (C.field i l)

private def valueVector {N n : ℕ} (C : Pair N n) (y : ComplexVec N) (i : Fin C.R) : ComplexVec C.P :=
  fun a => MvPolynomial.eval y (C.value i a)

private def eulerVector {N n : ℕ} (C : Pair N n) (y : ComplexVec N) : ComplexVec C.P :=
  fun a => MvPolynomial.eval y (C.euler a)

private def IsStrictCertificate {N n : ℕ} (C : Pair N n) (H : ComplexVec N → Fin N → Fin N → ℂ) (φ : ComplexVec N → ℝ)
    (y : ComplexVec N) (h : Matrix (Fin C.R) (Fin C.R) ℂ) : Prop :=
  (∃ m > 0, ∀ x : ComplexVec C.R, m * normSq2 x ≤ (star x ⬝ᵥ h *ᵥ x).re) ∧
  (Matrix.of (H y) * weightedOuterSum (fieldVector C y) h).trace.re < n ∧
  Real.exp (-φ y) / normSq2 (eulerVector C y) < principalMinorSum n
    (orthogonalProj (normalizeVector (eulerVector C y)) * weightedOuterSum (valueVector C y) h * orthogonalProj (normalizeVector (eulerVector C y)))

private theorem weighted_matrix_add {N R : ℕ} (s : Fin R → ComplexVec N) (c₁ c₂ : Matrix (Fin R) (Fin R) ℂ) :
    weightedOuterSum s (c₁ + c₂) = weightedOuterSum s c₁ + weightedOuterSum s c₂ := by
  simp only [weightedOuterSum, Matrix.add_apply, add_smul, Finset.sum_add_distrib]

private theorem weighted_matrix_real_smul {N R : ℕ} (s : Fin R → ComplexVec N) (t : ℝ) (c : Matrix (Fin R) (Fin R) ℂ) :
    weightedOuterSum s (t • c) = t • weightedOuterSum s c := by
  simp only [weightedOuterSum, Matrix.smul_apply, Finset.smul_sum, smul_assoc]

private theorem gram_form_eq_norm_sq {k R : ℕ} (S : Matrix (Fin k) (Fin R) ℂ) (w : ComplexVec R) :
    realQuadraticForm (Sᴴ * S) w = normSq2 (S *ᵥ w) := by
  unfold realQuadraticForm normSq2
  rw [← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec, ← Matrix.star_mulVec]
  simp only [dotProduct, Pi.star_apply, Complex.re_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [Complex.sq_norm, Complex.normSq_apply, Complex.mul_re, Complex.star_def, Complex.conj_re, Complex.conj_im]
  ring

private theorem isHermitian_real_smul {R : ℕ} {c : Matrix (Fin R) (Fin R) ℂ} (hc : c.IsHermitian) (t : ℝ) :
    (t • c).IsHermitian := by
  rw [Matrix.IsHermitian, Matrix.conjTranspose_smul, hc.eq, star_trivial]

private theorem quadratic_re_linear_combination {R : ℕ} (c₁ c₂ : Matrix (Fin R) (Fin R) ℂ) (a b : ℝ) (x : ComplexVec R) :
    (star x ⬝ᵥ (a • c₁ + b • c₂) *ᵥ x).re = a * (star x ⬝ᵥ c₁ *ᵥ x).re + b * (star x ⬝ᵥ c₂ *ᵥ x).re := by
  rw [Matrix.add_mulVec, Matrix.smul_mulVec, Matrix.smul_mulVec, dotProduct_add, dotProduct_smul,
    dotProduct_smul, Complex.add_re, Complex.smul_re, Complex.smul_re, smul_eq_mul, smul_eq_mul]

private theorem trace_re_linear_combination {N R : ℕ} (A : Matrix (Fin N) (Fin N) ℂ) (s : Fin R → ComplexVec N)
    (c₁ c₂ : Matrix (Fin R) (Fin R) ℂ) (a b : ℝ) :
    (A * weightedOuterSum s (a • c₁ + b • c₂)).trace.re = a * (A * weightedOuterSum s c₁).trace.re + b * (A * weightedOuterSum s c₂).trace.re := by
  rw [weighted_matrix_add, weighted_matrix_real_smul, weighted_matrix_real_smul, Matrix.mul_add, Matrix.mul_smul, Matrix.mul_smul,
    Matrix.trace_add, Matrix.trace_smul, Matrix.trace_smul, Complex.add_re, Complex.smul_re, Complex.smul_re,
    smul_eq_mul, smul_eq_mul]

private theorem continuous_sq_norm {P : ℕ} : Continuous (normSq2 (ι := Fin P)) :=
  continuous_finsetSum _ fun i _ => (continuous_norm.comp (continuous_apply i)).pow 2


theorem aux_poly_exists_step : CertificateOfIdempotenceAndForms := by
  intro hInitial hIdem hPairing formHeight N n C δ φ hsup
  obtain ⟨hCompact, -, -⟩ := hIdem N n C.toPair.toCone
  obtain ⟨⟨H, hHEstimate, hH⟩, ⟨prodB, hNonneg6⟩, -, -⟩ := formHeight N n C δ φ hsup.1
  set S : Set (ComplexVec N) := {y ∈ C.periodPoints2 | normSq2 y = 1} with hS4
  have hcf : ∀ y c, evalFieldCombination C.field y c = ∑ i, c i • fieldVector C.toPair y i := fun y c => eval_combination_eq_sum _ _ _
  have hShiftedSum : ∀ y c, evalFieldCombination C.value y c = ∑ i, c i • valueVector C.toPair y i := fun y c => eval_combination_eq_sum _ _ _
  have hCoordsEq : ∀ y (c : Fin n → ComplexVec C.R), C.valueFrame y c =
      Fin.cons (eulerVector C.toPair y) fun j => ∑ i, c j i • valueVector C.toPair y i := by
    intro y c
    simp only [Pair.valueFrame, hShiftedSum]
    rfl
  have hHeightEq3 : ∀ y ∈ C.periodPoints2, Matrix.of (H y) *ᵥ y = 0 := by
    intro y hy
    refine mulVec_eq_zero_of_translation_invariant ((hH y hy).1) fun V a => ?_
    have := ((hNonneg6 y hy).2 V).2.2 1 a one_ne_zero
    rw [one_smul, one_smul, (hH y hy).2, (hH y hy).2] at this
    exact this
  have hu0 : ∀ y ∈ S, eulerVector C.toPair y ≠ 0 := by
    rintro y ⟨hy, hy1⟩ hu
    obtain ⟨-, -, hRelations7, ⟨c, hCSpec, hcu⟩, -⟩ := C.fibre y hy
    have h0 : evalFieldCombination C.field y c = 0 := hRelations7 c (hcu.trans hu)
    rw [hCSpec] at h0
    subst h0
    simp [normSq2] at hy1
  have hEulerNormPos : ∀ y ∈ S, 0 < normSq2 (eulerVector C.toPair y) := fun y hy => sq_norm_pos_of_ne_zero4 (hu0 y hy)
  have hv1 : ∀ y ∈ S, normSq2 (normalizeVector (eulerVector C.toPair y)) = 1 := fun y hy => norm_sq_normalize (hu0 y hy)
  have hOrthNormalize : ∀ y ∈ S, ∀ ξ : ComplexVec C.P, ξ ⬝ᵥ normalizeVector (eulerVector C.toPair y) = 0 → ξ ⬝ᵥ eulerVector C.toPair y = 0 := by
    intro y hy ξ hξ
    rw [eq_sqrt_norm_sq_smul_normalize (hu0 y hy), dotProduct_smul, hξ, smul_zero]
  have hGramCons : ∀ y ∈ S, ∀ V : Fin n → ComplexVec C.P, blockMinGram (Fin.cons (eulerVector C.toPair y) V : Fin (n + 1) → ComplexVec C.P) =
      normSq2 (eulerVector C.toPair y) * blockMinGram (Fin.cons (normalizeVector (eulerVector C.toPair y)) V : Fin (n + 1) → ComplexVec C.P) := by
    intro y hy V
    have h := volume_sq_cons_smul hInitial (Real.sqrt (normSq2 (eulerVector C.toPair y)) : ℂ) (normalizeVector (eulerVector C.toPair y)) V
    rw [← eq_sqrt_norm_sq_smul_normalize (hu0 y hy), Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg _),
      Real.sq_sqrt (hEulerNormPos y hy).le] at h
    exact h
  have hRelations7 : ∀ y ∈ C.periodPoints2, ∀ d : ComplexVec C.R, ∑ i, d i • valueVector C.toPair y i = 0 →
      ∑ i, d i • fieldVector C.toPair y i = 0 := by
    intro y hy d hd
    have := (C.fibre y hy).2.2.1 d
    rw [hcf, hShiftedSum] at this
    exact this hd
  have hNormalizeRep : ∀ y ∈ S, ∃ d : ComplexVec C.R, ∑ i, d i • valueVector C.toPair y i = normalizeVector (eulerVector C.toPair y) ∧
      Matrix.of (H y) *ᵥ ∑ i, d i • fieldVector C.toPair y i = 0 := by
    intro y hy
    obtain ⟨d, hDegEq20, hDegPos14⟩ := (C.fibre y hy.1).2.2.2.1
    rw [hcf] at hDegEq20
    rw [hShiftedSum] at hDegPos14
    refine ⟨((Real.sqrt (normSq2 (eulerVector C.toPair y)))⁻¹ : ℂ) • d, ?_, ?_⟩
    · simp only [Pi.smul_apply, smul_eq_mul, mul_smul, ← Finset.smul_sum]
      rw [hDegPos14]
      rfl
    · simp only [Pi.smul_apply, smul_eq_mul, mul_smul, ← Finset.smul_sum]
      rw [hDegEq20, Matrix.mulVec_smul, hHeightEq3 y hy.1, smul_zero]
  have hConvexity : ∀ y ∈ C.periodPoints2, ∀ (h : Matrix (Fin C.R) (Fin C.R) ℂ) (c : Fin n → ComplexVec C.R), y ∈ S → h.IsHermitian →
      (∀ ξ : ComplexVec C.P, ξ ⬝ᵥ normalizeVector (eulerVector C.toPair y) = 0 →
        normSq2 (fun j => ξ ⬝ᵥ ∑ i, c j i • valueVector C.toPair y i) = realQuadraticForm h fun i => ξ ⬝ᵥ valueVector C.toPair y i) →
      ∑ j, C.tripleForm δ φ y (evalFieldCombination C.field y (c j)) = (Matrix.of (H y) * weightedOuterSum (fieldVector C.toPair y) h).trace.re := by
    intro y hy h c hyS hh hξ
    simp only [(hH y hy).2, hcf]
    exact sum_quadratic_forms_eq_trace_re (hv1 y hyS) (hH y hy).1 hh (hRelations7 y hy) (hNormalizeRep y hyS) hξ
  have hΓ : ∀ y ∈ S, ∀ (h : Matrix (Fin C.R) (Fin C.R) ℂ) (c : Fin n → ComplexVec C.R), h.IsHermitian →
      (∀ ξ : ComplexVec C.P, ξ ⬝ᵥ normalizeVector (eulerVector C.toPair y) = 0 →
        normSq2 (fun j => ξ ⬝ᵥ ∑ i, c j i • valueVector C.toPair y i) = realQuadraticForm h fun i => ξ ⬝ᵥ valueVector C.toPair y i) →
      blockMinGram (C.valueFrame y c) = normSq2 (eulerVector C.toPair y) * principalMinorSum n (orthogonalProj (normalizeVector (eulerVector C.toPair y)) *
        weightedOuterSum (valueVector C.toPair y) h * orthogonalProj (normalizeVector (eulerVector C.toPair y))) := by
    intro y hy h c hh hξ
    rw [hCoordsEq, hGramCons y hy, gram_cons_eq_projected_minor_sum hInitial (hv1 y hy) hh hξ]
  have hconv : ∀ y ∈ S, Convex ℝ {h | h.IsHermitian ∧ IsStrictCertificate C.toPair H φ y h} := by
    rintro y hyS c₁ ⟨hh₁, ⟨m₁, hm₁, hMatrixOne⟩, hΦ₁, hFirstStage⟩ c₂ ⟨hh₂, ⟨m₂, hm₂, hMatrixTwo⟩, hΦ₂, hSecondStage⟩ a b ha hb hab
    have hy := hyS.1
    obtain ⟨c, hc⟩ := (hPairing N n C.toPair y hy).1
    have hValueInSpan : ∀ i, valueVector C.toPair y i ∈ Submodule.span ℂ (Set.range
        (Fin.cons (normalizeVector (eulerVector C.toPair y)) fun j => ∑ k, c j k • valueVector C.toPair y k :
          Fin (n + 1) → ComplexVec C.P)) := by
      intro i
      obtain ⟨a₀, a', hwa, -⟩ := ((hPairing N n C.toPair y hy).2.1 c hc).1 (Pi.single i 1)
      have hwi : evalFieldCombination C.value y (Pi.single i 1) = valueVector C.toPair y i := by
        rw [hShiftedSum]
        simp [Pi.single_apply]
      have hEulerInSpan : eulerVector C.toPair y ∈ Submodule.span ℂ (Set.range
          (Fin.cons (normalizeVector (eulerVector C.toPair y)) fun j => ∑ k, c j k • valueVector C.toPair y k :
            Fin (n + 1) → ComplexVec C.P)) := by
        have h0 : normalizeVector (eulerVector C.toPair y) ∈ Submodule.span ℂ (Set.range
            (Fin.cons (normalizeVector (eulerVector C.toPair y)) fun j => ∑ k, c j k • valueVector C.toPair y k :
              Fin (n + 1) → ComplexVec C.P)) := Submodule.subset_span ⟨0, by simp⟩
        have h1 := Submodule.smul_mem _ (Real.sqrt (normSq2 (eulerVector C.toPair y)) : ℂ) h0
        rwa [← eq_sqrt_norm_sq_smul_normalize (hu0 y hyS)] at h1
      rw [← hwi, hwa, hCoordsEq, Fin.cons_zero]
      refine Submodule.add_mem _ (Submodule.smul_mem _ _ hEulerInSpan)
        (Submodule.sum_mem _ fun j _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨j.succ, ?_⟩))
      simp [hShiftedSum]
    obtain ⟨U, M, hUMSpec⟩ := exists_projected_outer_factorization (hv1 y hyS) hValueInSpan
    have hpos : 0 < Real.exp (-φ y) / normSq2 (eulerVector C.toPair y) := div_pos (Real.exp_pos _) (hEulerNormPos y hyS)
    refine ⟨(isHermitian_real_smul hh₁ a).add (isHermitian_real_smul hh₂ b), ⟨a * m₁ + b * m₂, ?_, fun x => ?_⟩, ?_, ?_⟩
    · rcases ha.lt_or_eq with ha' | ha'
      · positivity
      · subst ha'; simp only [zero_add] at hab; subst hab; simpa using hm₂
    · rw [quadratic_re_linear_combination]
      nlinarith [mul_le_mul_of_nonneg_left (hMatrixOne x) ha, mul_le_mul_of_nonneg_left (hMatrixTwo x) hb]
    · show (Matrix.of (H y) * weightedOuterSum (fieldVector C.toPair y) (a • c₁ + b • c₂)).trace.re < n
      rw [trace_re_linear_combination]
      have h1 : a * (Matrix.of (H y) * weightedOuterSum (fieldVector C.toPair y) c₁).trace.re ≤ a * n :=
        mul_le_mul_of_nonneg_left hΦ₁.le ha
      have h2 : b * (Matrix.of (H y) * weightedOuterSum (fieldVector C.toPair y) c₂).trace.re ≤ b * n :=
        mul_le_mul_of_nonneg_left hΦ₂.le hb
      rcases ha.lt_or_eq with ha' | ha'
      · nlinarith [mul_lt_mul_of_pos_left hΦ₁ ha']
      · subst ha'; simp only [zero_add] at hab; subst hab; simpa using hΦ₂
    · have hX : ∀ c : Matrix (Fin C.R) (Fin C.R) ℂ, c.IsHermitian → (∃ m > 0, ∀ x : ComplexVec C.R,
          m * normSq2 x ≤ (star x ⬝ᵥ c *ᵥ x).re) → (Mᴴ * cᵀ * M).PosSemidef := by
        rintro c hc ⟨m, hm, hMSpec9⟩
        exact (posDef_of_quadratic_lower_bound hc hm hMSpec9).posSemidef.transpose.conjTranspose_mul_mul_same M
      have hPosSemidefImp : ∀ c : Matrix (Fin C.R) (Fin C.R) ℂ, (Mᴴ * cᵀ * M).PosSemidef →
          principalMinorSum n (orthogonalProj (normalizeVector (eulerVector C.toPair y)) * weightedOuterSum (valueVector C.toPair y) c *
            orthogonalProj (normalizeVector (eulerVector C.toPair y))) = (Mᴴ * cᵀ * M).det.re * blockMinGram (N := C.P) (fun a l => U l a) :=
        fun c hc => by rw [hUMSpec c, minor_sum_congruence_eq_det_mul_gram hInitial U hc]
      have hP₁ := hX c₁ hh₁ ⟨m₁, hm₁, hMatrixOne⟩
      have hP₂ := hX c₂ hh₂ ⟨m₂, hm₂, hMatrixTwo⟩
      have hGammaOne := hPosSemidefImp c₁ hP₁ ▸ hFirstStage
      have hGammaTwo := hPosSemidefImp c₂ hP₂ ▸ hSecondStage
      have hDetNeZero2 : 0 ≤ (Mᴴ * c₁ᵀ * M).det.re := by
        have := hP₁.det_nonneg
        exact (Complex.nonneg_iff.1 this).1
      have hg : 0 < blockMinGram (N := C.P) (fun a l => U l a) := by
        by_contra hg
        push Not at hg
        have := mul_nonpos_of_nonneg_of_nonpos hDetNeZero2 hg
        linarith
      have hsum : Mᴴ * (a • c₁ + b • c₂)ᵀ * M = ∑ i : Fin 2, ![a, b] i • ![Mᴴ * c₁ᵀ * M, Mᴴ * c₂ᵀ * M] i := by
        simp [Matrix.transpose_add, Matrix.transpose_smul, Matrix.mul_add, Matrix.add_mul, Matrix.mul_smul,
          Matrix.smul_mul]
      have hlt := det_convex_combination_gt (n := n) Finset.univ ![a, b] ![Mᴴ * c₁ᵀ * M, Mᴴ * c₂ᵀ * M]
        (fun i _ => by fin_cases i <;> simp [ha, hb]) (by simp [hab])
        (fun i _ => by fin_cases i <;> simp [hP₁, hP₂]) (div_pos hpos hg)
        (fun i _ => by
          fin_cases i
          · simpa using (div_lt_iff₀ hg).2 hGammaOne
          · simpa using (div_lt_iff₀ hg).2 hGammaTwo)
      have hEvalP : (Mᴴ * (a • c₁ + b • c₂)ᵀ * M).PosSemidef := hsum ▸ by
        simpa using (hP₁.smul ha).add (hP₂.smul hb)
      show Real.exp (-φ y) / normSq2 (eulerVector C.toPair y) < principalMinorSum n
        (orthogonalProj (normalizeVector (eulerVector C.toPair y)) * weightedOuterSum (valueVector C.toPair y) (a • c₁ + b • c₂) *
          orthogonalProj (normalizeVector (eulerVector C.toPair y)))
      rw [hPosSemidefImp _ hEvalP, hsum]
      exact (div_lt_iff₀ hg).1 hlt
  have hopen : ∀ y ∈ S, ∀ h, IsStrictCertificate C.toPair H φ y h →
      ∀ᶠ p in 𝓝 (y, h), p.1 ∈ S → IsStrictCertificate C.toPair H φ p.1 p.2 := by
    rintro y hyS h ⟨⟨m, hm, hMSpec9⟩, hΦ, hΓ⟩
    have hy := hyS.1
    have hFieldCont : Continuous fun p : ComplexVec N × Matrix (Fin C.R) (Fin C.R) ℂ => fieldVector C.toPair p.1 :=
      continuous_pi fun i => continuous_pi fun l => (MvPolynomial.continuous_eval (C.field i l)).comp continuous_fst
    have hwc : Continuous fun p : ComplexVec N × Matrix (Fin C.R) (Fin C.R) ℂ => valueVector C.toPair p.1 :=
      continuous_pi fun i => continuous_pi fun l => (MvPolynomial.continuous_eval (C.value i l)).comp continuous_fst
    have huc : Continuous fun p : ComplexVec N × Matrix (Fin C.R) (Fin C.R) ℂ => eulerVector C.toPair p.1 :=
      continuous_pi fun l => (MvPolynomial.continuous_eval (C.euler l)).comp continuous_fst
    have hF : Continuous fun p : ComplexVec N × Matrix (Fin C.R) (Fin C.R) ℂ => weightedOuterSum (fieldVector C.toPair p.1) p.2 :=
      (continuous_weighted_outer_sum (N := N) (R := C.R)).comp (hFieldCont.prodMk continuous_snd)
    have hOuterCont : Continuous fun p : ComplexVec N × Matrix (Fin C.R) (Fin C.R) ℂ => weightedOuterSum (valueVector C.toPair p.1) p.2 :=
      Continuous.comp (g := fun q : (Fin C.R → ComplexVec C.P) × Matrix (Fin C.R) (Fin C.R) ℂ => weightedOuterSum q.1 q.2)
        (f := fun p : ComplexVec N × Matrix (Fin C.R) (Fin C.R) ℂ => (valueVector C.toPair p.1, p.2))
        continuous_weighted_outer_sum (hwc.prodMk continuous_snd)
    have hT : ∀ p ∈ {p : ComplexVec N × Matrix (Fin C.R) (Fin C.R) ℂ | p.1 ∈ S}, p.1 ∈ C.periodPoints2 := fun p hp => hp.1
    have hHContWithin : ContinuousWithinAt (fun p : ComplexVec N × Matrix (Fin C.R) (Fin C.R) ℂ => Matrix.of (H p.1))
        {p | p.1 ∈ S} (y, h) :=
      ContinuousWithinAt.comp (f := Prod.fst) (x := (y, h)) (hHEstimate y hy) continuous_fst.continuousWithinAt hT
    have hCoeMul : Continuous fun q : Matrix (Fin N) (Fin N) ℂ × Matrix (Fin N) (Fin N) ℂ =>
        (q.1 * q.2).trace.re :=
      Complex.continuous_re.comp ((continuous_fst.matrix_mul continuous_snd).matrix_trace)
    have hProdContWithin : ContinuousWithinAt (fun p : ComplexVec N × Matrix (Fin C.R) (Fin C.R) ℂ =>
        (Matrix.of (H p.1) * weightedOuterSum (fieldVector C.toPair p.1) p.2).trace.re) {p | p.1 ∈ S} (y, h) :=
      ContinuousAt.comp_continuousWithinAt (x := (y, h))
        (f := fun p : ComplexVec N × Matrix (Fin C.R) (Fin C.R) ℂ =>
          ((Matrix.of (H p.1) : Matrix (Fin N) (Fin N) ℂ), weightedOuterSum (fieldVector C.toPair p.1) p.2))
        hCoeMul.continuousAt (hHContWithin.prodMk hF.continuousWithinAt)
    have hφw : ContinuousWithinAt (fun p : ComplexVec N × Matrix (Fin C.R) (Fin C.R) ℂ =>
        Real.exp (-φ p.1) / normSq2 (eulerVector C.toPair p.1)) {p | p.1 ∈ S} (y, h) := by
      have : ContinuousWithinAt φ C.periodPoints2 y :=
        (hsup.1.1.continuousOn.mono fun z hz => hz.1) y hy
      exact ((this.comp continuous_fst.continuousWithinAt hT).neg.rexp).div
        (continuous_sq_norm.comp huc).continuousWithinAt (hEulerNormPos y hyS).ne'
    have hN : ContinuousAt (fun p : ComplexVec N × Matrix (Fin C.R) (Fin C.R) ℂ => normalizeVector (eulerVector C.toPair p.1))
        (y, h) :=
      ContinuousAt.comp (g := normalizeVector) (f := fun p : ComplexVec N × Matrix (Fin C.R) (Fin C.R) ℂ => eulerVector C.toPair p.1)
        (x := (y, h)) (continuousAt_normalize (hu0 y hyS)) huc.continuousAt
    have hq : Continuous fun q : ComplexVec C.P × Matrix (Fin C.P) (Fin C.P) ℂ =>
        principalMinorSum n (orthogonalProj q.1 * q.2 * orthogonalProj q.1) :=
      continuous_principal_minor_sum.comp (((continuous_orthogonal_proj.comp continuous_fst).matrix_mul continuous_snd).matrix_mul
        (continuous_orthogonal_proj.comp continuous_fst))
    have hMinorCont : ContinuousAt (fun p : ComplexVec N × Matrix (Fin C.R) (Fin C.R) ℂ => principalMinorSum n
        (orthogonalProj (normalizeVector (eulerVector C.toPair p.1)) * weightedOuterSum (valueVector C.toPair p.1) p.2 *
          orthogonalProj (normalizeVector (eulerVector C.toPair p.1)))) (y, h) :=
      hq.continuousAt.comp (f := fun p : ComplexVec N × Matrix (Fin C.R) (Fin C.R) ℂ =>
        (normalizeVector (eulerVector C.toPair p.1), weightedOuterSum (valueVector C.toPair p.1) p.2)) (hN.prodMk hOuterCont.continuousAt)
    have h1 : ∀ᶠ p in 𝓝[{p : ComplexVec N × Matrix (Fin C.R) (Fin C.R) ℂ | p.1 ∈ S}] (y, h),
        (Matrix.of (H p.1) * weightedOuterSum (fieldVector C.toPair p.1) p.2).trace.re < n :=
      hProdContWithin.eventually_lt continuousWithinAt_const hΦ
    have h2 : ∀ᶠ p in 𝓝[{p : ComplexVec N × Matrix (Fin C.R) (Fin C.R) ℂ | p.1 ∈ S}] (y, h),
        Real.exp (-φ p.1) / normSq2 (eulerVector C.toPair p.1) < principalMinorSum n
          (orthogonalProj (normalizeVector (eulerVector C.toPair p.1)) * weightedOuterSum (valueVector C.toPair p.1) p.2 *
            orthogonalProj (normalizeVector (eulerVector C.toPair p.1))) :=
      hφw.eventually_lt hMinorCont.continuousWithinAt hΓ
    have h3 := (continuous_snd.tendsto (y, h)).eventually (eventually_half_quadratic_lower_bound hm hMSpec9)
    have h12 := eventually_nhdsWithin_iff.1 (h1.and h2)
    filter_upwards [h12, h3] with p hp hp3 hpS
    exact ⟨⟨m / 2, by positivity, hp3⟩, (hp hpS).1, (hp hpS).2⟩
  have hNonzero : ∀ y ∈ S, ∃ h, h.IsHermitian ∧ IsStrictCertificate C.toPair H φ y h := by
    intro y hyS
    have hy := hyS.1
    have hy1 := hyS.2
    obtain ⟨c, hc, hcBound, hcTrace⟩ := hsup.2 y hy
    set S' : Matrix (Fin n) (Fin C.R) ℂ := Matrix.of c with hS'
    have hξ : ∀ ξ : ComplexVec C.P, normSq2 (fun j => ξ ⬝ᵥ ∑ i, c j i • valueVector C.toPair y i) =
        realQuadraticForm (S'ᴴ * S') fun i => ξ ⬝ᵥ valueVector C.toPair y i := by
      intro ξ
      rw [gram_form_eq_norm_sq]
      congr 1
      funext j
      rw [dotProduct_sum]
      simp only [Matrix.mulVec, dotProduct, S', Matrix.of_apply, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
      exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun l _ => by ring
    have hHerm3 : (S'ᴴ * S').IsHermitian := Matrix.isHermitian_conjTranspose_mul_self S'
    rw [hConvexity y hy (S'ᴴ * S') c hyS hHerm3 fun ξ _ => hξ ξ] at hcBound
    rw [hy1, one_pow, mul_one, hΓ y hyS (S'ᴴ * S') c hHerm3 fun ξ _ => hξ ξ] at hcTrace
    have hExpLtMinor : Real.exp (-φ y) / normSq2 (eulerVector C.toPair y) < principalMinorSum n
        (orthogonalProj (normalizeVector (eulerVector C.toPair y)) * weightedOuterSum (valueVector C.toPair y) (S'ᴴ * S') *
          orthogonalProj (normalizeVector (eulerVector C.toPair y))) := by
      rw [div_lt_iff₀ (hEulerNormPos y hyS)]
      linarith
    have hcont : Continuous fun t : ℝ => S'ᴴ * S' + t • (1 : Matrix (Fin C.R) (Fin C.R) ℂ) :=
      continuous_const.add (continuous_id.smul continuous_const)
    have hTraceLt : ∀ᶠ t in 𝓝 (0 : ℝ),
        (Matrix.of (H y) * weightedOuterSum (fieldVector C.toPair y) (S'ᴴ * S' + t • 1)).trace.re < n := by
      have : Continuous fun t : ℝ => (Matrix.of (H y) * weightedOuterSum (fieldVector C.toPair y) (S'ᴴ * S' + t • 1)).trace.re :=
        Complex.continuous_re.comp ((continuous_const.matrix_mul
          (continuous_weighted_outer_sum.comp (continuous_const.prodMk hcont))).matrix_trace)
      exact this.continuousAt.eventually_lt continuousAt_const (by simpa using hcBound)
    have hExpLtEventually : ∀ᶠ t in 𝓝 (0 : ℝ), Real.exp (-φ y) / normSq2 (eulerVector C.toPair y) < principalMinorSum n
        (orthogonalProj (normalizeVector (eulerVector C.toPair y)) * weightedOuterSum (valueVector C.toPair y) (S'ᴴ * S' + t • 1) *
          orthogonalProj (normalizeVector (eulerVector C.toPair y))) := by
      have : Continuous fun t : ℝ => principalMinorSum n (orthogonalProj (normalizeVector (eulerVector C.toPair y)) *
          weightedOuterSum (valueVector C.toPair y) (S'ᴴ * S' + t • 1) * orthogonalProj (normalizeVector (eulerVector C.toPair y))) :=
        continuous_principal_minor_sum.comp ((continuous_const.matrix_mul
          (continuous_weighted_outer_sum.comp (continuous_const.prodMk hcont))).matrix_mul continuous_const)
      exact continuousAt_const.eventually_lt this.continuousAt (by simpa using hExpLtMinor)
    have hRealization : ∀ᶠ t in 𝓝[>] (0 : ℝ), _ := nhdsWithin_le_nhds (hTraceLt.and hExpLtEventually)
    obtain ⟨t, ⟨htEval, htMem3⟩, ht⟩ := (hRealization.and self_mem_nhdsWithin).exists
    refine ⟨S'ᴴ * S' + t • 1, hHerm3.add (isHermitian_real_smul Matrix.isHermitian_one t), ⟨t, ht, fun x => ?_⟩,
      htEval, htMem3⟩
    have := gram_form_eq_norm_sq S' x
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
  have hUnitScale : ∀ y ∈ S, ∀ h, IsStrictCertificate C.toPair H φ y h → ∀ a : ℂ, ‖a‖ = 1 → a • y ∈ S →
      IsStrictCertificate C.toPair H φ (a • y) h := by
    rintro y ⟨hy, hy1⟩ h ⟨hMSpec9, hΦ, hΓ⟩ a ha ⟨hay, -⟩
    have ha0 : a ≠ 0 := by rintro rfl; simp at ha
    obtain ⟨hDegEq20, hDegPos14, hde⟩ := C.degrees
    have hsa : fieldVector C.toPair (a • y) = fun i => a ^ C.e • fieldVector C.toPair y i := by
      funext i l
      simp [fieldVector, eval_smul_of_is_homogeneous16 (hDegEq20 i l) a y, smul_eq_mul]
    have hwa : valueVector C.toPair (a • y) = fun i => a ^ (C.e + C.k) • valueVector C.toPair y i := by
      funext i l
      simp [valueVector, eval_smul_of_is_homogeneous16 (hDegPos14 i l) a y, smul_eq_mul]
    have hua : eulerVector C.toPair (a • y) = a ^ (C.k + 1) • eulerVector C.toPair y := by
      funext l
      simp [eulerVector, eval_smul_of_is_homogeneous16 (hde l) a y, smul_eq_mul]
    have hae : ∀ m : ℕ, ‖a ^ m‖ = 1 := fun m => by rw [norm_pow, ha, one_pow]
    have hHLocal : Matrix.of (H (a • y)) = Matrix.of (H y) := by
      refine hermitian_eq_of_quadratic_form_eq (hH _ hay).1 (hH y hy).1 fun V => ?_
      rw [← (hH _ hay).2, ← (hH y hy).2]
      have := ((hNonneg6 y hy).2 (a⁻¹ • V)).2.2 a 0 ha0
      rw [zero_smul, add_zero, smul_smul, mul_inv_cancel₀ ha0, one_smul] at this
      rw [this, (hH y hy).2, (hH y hy).2, hermitian_form_smul, norm_inv, ha, inv_one, one_pow, one_mul]
    have hφa : φ (a • y) = φ y := hsup.1.2 a y ha0
    refine ⟨hMSpec9, ?_, ?_⟩
    · show (Matrix.of (H (a • y)) * weightedOuterSum (fieldVector C.toPair (a • y)) h).trace.re < n
      rw [hHLocal, hsa, weighted_outer_sum_unit_smul _ _ (hae _)]
      exact hΦ
    · show Real.exp (-φ (a • y)) / normSq2 (eulerVector C.toPair (a • y)) < principalMinorSum n
        (orthogonalProj (normalizeVector (eulerVector C.toPair (a • y))) * weightedOuterSum (valueVector C.toPair (a • y)) h *
          orthogonalProj (normalizeVector (eulerVector C.toPair (a • y))))
      rw [hφa, hua, normalize_unit_smul _ (hae _), orthogonal_proj_unit_smul _ (hae _), sq_norm_smul, hae, one_pow, one_mul, hwa,
        weighted_outer_sum_unit_smul _ _ (hae _)]
      exact hΓ
  obtain ⟨hc, hConvexAux⟩ := exists_hermitian_polynomial_selection hCompact (fun y hy => hy.2) _ hconv hopen hNonzero hUnitScale
  refine ⟨hc, fun y hy hy1 => ?_⟩
  have hyS : y ∈ S := ⟨hy, hy1⟩
  obtain ⟨hHerm3, ⟨m, hm, hMSpec9⟩, hΦ, hStageSpec⟩ := hConvexAux y hyS
  refine ⟨posDef_of_quadratic_lower_bound hHerm3 hm hMSpec9, fun c _ hξ => ⟨?_, ?_⟩⟩
  · have hKernel16 : ∀ ξ : ComplexVec C.P, ξ ⬝ᵥ normalizeVector (eulerVector C.toPair y) = 0 →
        normSq2 (fun j => ξ ⬝ᵥ ∑ i, c j i • valueVector C.toPair y i) =
          realQuadraticForm (Matrix.of fun i j => MvPolynomial.eval (fun p => y p.1 * star (y p.2)) (hc i j))
            fun i => ξ ⬝ᵥ valueVector C.toPair y i := fun ξ hOrth11 => by
      have := hξ ξ (hOrthNormalize y hyS ξ hOrth11)
      simp only [hShiftedSum] at this
      exact this
    rw [hConvexity y hy _ c hyS hHerm3 hKernel16]
    exact hΦ.le
  · have hKernel16 : ∀ ξ : ComplexVec C.P, ξ ⬝ᵥ normalizeVector (eulerVector C.toPair y) = 0 →
        normSq2 (fun j => ξ ⬝ᵥ ∑ i, c j i • valueVector C.toPair y i) =
          realQuadraticForm (Matrix.of fun i j => MvPolynomial.eval (fun p => y p.1 * star (y p.2)) (hc i j))
            fun i => ξ ⬝ᵥ valueVector C.toPair y i := fun ξ hOrth11 => by
      have := hξ ξ (hOrthNormalize y hyS ξ hOrth11)
      simp only [hShiftedSum] at this
      exact this
    rw [hΓ y hyS _ c hHerm3 hKernel16]
    rw [div_lt_iff₀ (hEulerNormPos y hyS)] at hStageSpec
    linarith

end ArithmeticCore.Hyperbolic2.Log2
