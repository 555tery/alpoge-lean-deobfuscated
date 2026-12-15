/- Reading edition
Expresses projective derivative sums of rotated frame vectors along a framed disc through
Gram matrices of polynomial sections, comparing them with a loss weight that is continuous
away from zero and bounded on the unit cone.
-/

import P.Hyperbolicity.A.AnalyticImplicationsForPeriodWeights
import P.Hyperbolicity.P.PolynomialFrameWeightRestriction
import P.Hyperbolicity.P.ProjectiveLossWeightDefinition
import P.Hyperbolicity.N.NormalizedPolynomialWeightRegularity

noncomputable section

open Metric

namespace ArithmeticCore.Hyperbolic2.LossWeightFrameBounds

open FrameWeightRestriction LossWeightDefinitions

variable {N n R : ℕ}

private theorem norm_sq_eq_re_star_dot_product_self (v : ComplexVec n) : normSq2 v = (star v ⬝ᵥ v).re := by
  simp only [normSq2, dotProduct, Pi.star_apply, Complex.re_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Complex.star_def, Complex.conj_mul']
  norm_cast

private theorem star_dot_product_self_eq_norm_sq (v : ComplexVec N) : star v ⬝ᵥ v = (normSq2 v : ℂ) := by
  simp only [normSq2, dotProduct, Pi.star_apply, Complex.ofReal_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Complex.star_def, Complex.conj_mul']
  norm_cast

private theorem norm_sq_pos6 {y : ComplexVec N} (hy : y ≠ 0) : 0 < normSq2 y := by
  obtain ⟨i, hi⟩ := Function.ne_iff.1 hy
  exact Finset.sum_pos' (fun _ _ => by positivity) ⟨i, Finset.mem_univ _, pow_pos (norm_pos_iff.2 hi) 2⟩

private theorem norm_sq_mul_vec_eq_quad_form (M : Matrix (Fin n) (Fin n) ℂ) (w : ComplexVec n) :
    normSq2 (M.mulVec w) = realQuadraticForm (M.conjTranspose * M) w := by
  rw [norm_sq_eq_re_star_dot_product_self, realQuadraticForm, ← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec (star w) M.conjTranspose,
    ← Matrix.star_mulVec]

private theorem quad_form_conj_transpose_mul_mul2 (s : Matrix (Fin R) (Fin n) ℂ) (c : Matrix (Fin R) (Fin R) ℂ)
    (w : ComplexVec n) : realQuadraticForm (s.conjTranspose * c * s) w = realQuadraticForm c (s.mulVec w) := by
  simp only [realQuadraticForm]
  rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec (star w) s.conjTranspose,
    ← Matrix.star_mulVec]

private theorem projection_row_dot_product (y V : ComplexVec N) (l : Fin N) :
    tangentProjection y l ⬝ᵥ V = V l - y l * ((star y ⬝ᵥ V) / (normSq2 y : ℂ)) := by
  simp only [tangentProjection, dotProduct, sub_mul, Finset.sum_sub_distrib, ite_mul, one_mul, zero_mul,
    Finset.sum_ite_eq, Finset.mem_univ, ite_true, Pi.star_apply, Finset.mul_sum, Finset.sum_div]
  congr 1
  refine Finset.sum_congr rfl fun k _ => ?_
  ring

private theorem projection_row_dot_product_self {y : ComplexVec N} (hy : y ≠ 0) (l : Fin N) : tangentProjection y l ⬝ᵥ y = 0 := by
  have hm : (normSq2 y : ℂ) ≠ 0 := by exact_mod_cast (norm_sq_pos6 hy).ne'
  rw [projection_row_dot_product, star_dot_product_self_eq_norm_sq, div_self hm, mul_one, sub_self]

private theorem projective_form_eq_sum_sq_div_norm_sq {y : ComplexVec N} (hy : y ≠ 0) (V : ComplexVec N) :
    projectiveMetricSq y V = (∑ l, ‖tangentProjection y l ⬝ᵥ V‖ ^ 2) / normSq2 y := by
  have hm := norm_sq_pos6 hy
  have aut_preserves_and_inverse : (normSq2 y : ℂ) ≠ 0 := by exact_mod_cast hm.ne'
  have key : ((∑ l, ‖tangentProjection y l ⬝ᵥ V‖ ^ 2 : ℝ) : ℂ) =
      (normSq2 V : ℂ) - (‖star y ⬝ᵥ V‖ ^ 2 : ℝ) / (normSq2 y : ℂ) := by
    rw [← star_dot_product_self_eq_norm_sq V]
    push_cast
    simp_rw [projection_row_dot_product, ← Complex.conj_mul', map_sub, map_mul, map_div₀, Complex.conj_ofReal]
    set p := star y ⬝ᵥ V
    have hp : ∑ l, starRingEnd ℂ (y l) * V l = p := rfl
    have hp' : ∑ l, starRingEnd ℂ (V l) * y l = starRingEnd ℂ p := by
      simp [p, dotProduct, map_sum, mul_comm]
    have hy2 : ∑ l, starRingEnd ℂ (y l) * y l = (normSq2 y : ℂ) := star_dot_product_self_eq_norm_sq y
    have e1 : ∀ l, (starRingEnd ℂ (V l) - starRingEnd ℂ (y l) * (starRingEnd ℂ p / (normSq2 y : ℂ))) *
        (V l - y l * (p / (normSq2 y : ℂ))) = starRingEnd ℂ (V l) * V l
          - (starRingEnd ℂ p / (normSq2 y : ℂ)) * (starRingEnd ℂ (y l) * V l)
          - (p / (normSq2 y : ℂ)) * (starRingEnd ℂ (V l) * y l)
          + (starRingEnd ℂ p / (normSq2 y : ℂ)) * (p / (normSq2 y : ℂ)) * (starRingEnd ℂ (y l) * y l) := fun l => by ring
    simp_rw [e1, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum, hp, hp', hy2]
    have hSqrtPos : ∑ l, starRingEnd ℂ (V l) * V l = star V ⬝ᵥ V := rfl
    rw [hSqrtPos]
    field_simp
    ring
  have hKey7 : (∑ l, ‖tangentProjection y l ⬝ᵥ V‖ ^ 2 : ℝ) = normSq2 V - ‖star y ⬝ᵥ V‖ ^ 2 / normSq2 y := by
    exact_mod_cast key
  rw [hKey7, projectiveMetricSq]
  field_simp

private theorem eq_sum_dual_frame_coords (idem2 : ConeGeometry3) {C : Cone N n} {X : ℂ → ComplexVec N} {B : ℂ → Fin n → ComplexVec N}
    {L : ℂ → Fin (n + 1) → ComplexVec N} (hX : C.IsDualFrameOnClosedDisk X B L) {z : ℂ} (hz : z ∈ closedBall (0 : ℂ) 1)
    {V : ComplexVec N} (hV : C.IsTangent2 (X z) V) :
    V = ∑ a, (L z a ⬝ᵥ V) • (Fin.cons (X z) (B z) : Fin (n + 1) → ComplexVec N) a := by
  obtain ⟨hF, hDual⟩ := hX z hz
  have hSpan := ((idem2 N n C).2.2 (X z) hF.1).2.2.1 _ hF V hV
  obtain ⟨μ, hμ⟩ := (Submodule.mem_span_range_iff_exists_fun ℂ).1 hSpan
  have hL : ∀ a, L z a ⬝ᵥ V = μ a := by
    intro a
    rw [← hμ, dotProduct_sum]
    simp_rw [dotProduct_smul, hDual, smul_eq_mul, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq,
      Finset.mem_univ, ite_true]
  simp_rw [hL]
  exact hμ.symm

private theorem section_pairing_eq_mulVec (idem2 : ConeGeometry3) {C : Cone N n}
    {σ : Fin R → Fin N → MvPolynomial (Fin N) ℂ}
    (hσ : ∀ y ∈ C.periodPoints2, ∀ i, C.IsTangent2 y fun l => MvPolynomial.eval y (σ i l))
    {X : ℂ → ComplexVec N} {B : ℂ → Fin n → ComplexVec N} {L : ℂ → Fin (n + 1) → ComplexVec N} (hX : C.IsDualFrameOnClosedDisk X B L)
    {z : ℂ} (hz : z ∈ closedBall (0 : ℂ) 1) {ξ : ComplexVec N} (hξ : ξ ⬝ᵥ X z = 0) :
    (fun i => ξ ⬝ᵥ fun l => MvPolynomial.eval (X z) (σ i l)) =
      (evalPairingMatrix σ L X z).mulVec fun a => ξ ⬝ᵥ B z a := by
  funext i
  show _ = ∑ a, evalPairingMatrix σ L X z i a * (ξ ⬝ᵥ B z a)
  conv_lhs => rw [eq_sum_dual_frame_coords idem2 hX hz (hσ _ (hX z hz).1.1 i)]
  simp only [Fin.sum_univ_succ, Fin.cons_zero, Fin.cons_succ, evalPairingMatrix, Matrix.of_apply]
  rw [dotProduct_add, dotProduct_smul, hξ, smul_zero, zero_add, dotProduct_sum]
  simp only [dotProduct_smul, smul_eq_mul]

private theorem rotated_frame_pairing_eq_mulVec (U : ℂ → Fin n → Fin n → ℂ) (B : ℂ → Fin n → ComplexVec N) (z : ℂ) (ξ : ComplexVec N) :
    (fun j => ξ ⬝ᵥ transformedFrame U B z j) = (Matrix.of (U z)).mulVec fun a => ξ ⬝ᵥ B z a := by
  funext j
  show _ = ∑ a, U z j a * (ξ ⬝ᵥ B z a)
  simp only [transformedFrame, dotProduct_sum, dotProduct_smul, smul_eq_mul]

private theorem sum_proj_deriv_rotated_frame_eq {X : ℂ → ComplexVec N} {z : ℂ} (hNonzero39 : X z ≠ 0) (U : ℂ → Fin n → Fin n → ℂ)
    (B : ℂ → Fin n → ComplexVec N) :
    ∑ j, projectiveMetricSq (X z) (transformedFrame U B z j) =
      (∑ l, normSq2 ((Matrix.of (U z)).mulVec fun a => tangentProjection (X z) l ⬝ᵥ B z a)) / normSq2 (X z) := by
  simp_rw [projective_form_eq_sum_sq_div_norm_sq hNonzero39, ← Finset.sum_div]
  rw [Finset.sum_comm]
  congr 1
  refine Finset.sum_congr rfl fun l _ => ?_
  rw [← rotated_frame_pairing_eq_mulVec]
  rfl

private theorem quad_form_projected_frame_eq (idem2 : ConeGeometry3) {C : Cone N n} {σ : Fin R → Fin N → MvPolynomial (Fin N) ℂ}
    (c : Fin R → Fin R → MvPolynomial (Fin N × Fin N) ℂ)
    (hσ : ∀ y ∈ C.periodPoints2, ∀ i, C.IsTangent2 y fun l => MvPolynomial.eval y (σ i l))
    {X : ℂ → ComplexVec N} {B : ℂ → Fin n → ComplexVec N} {L : ℂ → Fin (n + 1) → ComplexVec N} (hX : C.IsDualFrameOnClosedDisk X B L)
    {z : ℂ} (hz : z ∈ closedBall (0 : ℂ) 1) (l : Fin N) :
    realQuadraticForm (Matrix.of (restrictedWeightMatrix σ c L X z)) (fun a => tangentProjection (X z) l ⬝ᵥ B z a) =
      realQuadraticForm (normalizedWeightMatrix c (X z)) fun i => tangentProjection (X z) l ⬝ᵥ fun k => MvPolynomial.eval (X z) (σ i k) := by
  rw [section_pairing_eq_mulVec idem2 hσ hX hz (projection_row_dot_product_self (hX z hz).1.1.1 l)]
  exact quad_form_conj_transpose_mul_mul2 _ _ _

theorem weighted_loss_le_projective_sum {C : Cone N n}
    {σ : Fin R → Fin N → MvPolynomial (Fin N) ℂ} (c : Fin R → Fin R → MvPolynomial (Fin N × Fin N) ℂ)
    (hσ : ∀ y ∈ C.periodPoints2, ∀ i, C.IsTangent2 y fun l => MvPolynomial.eval y (σ i l))
    (idem2 : ConeGeometry3) {X : ℂ → ComplexVec N} {B : ℂ → Fin n → ComplexVec N} {L : ℂ → Fin (n + 1) → ComplexVec N}
    (hX : C.IsDualFrameOnClosedDisk X B L) {U : ℂ → Fin n → Fin n → ℂ} {z : ℂ} (hz : z ∈ closedBall (0 : ℂ) 1) {β : ℕ}
    (hle : ∀ w, normSq2 (X z) ^ β * realQuadraticForm (Matrix.of (restrictedWeightMatrix σ c L X z)) w ≤
      normSq2 ((Matrix.of (U z)).mulVec w)) :
    normSq2 (X z) ^ β * curvatureDensity σ c (X z) ≤ ∑ j, projectiveMetricSq (X z) (transformedFrame U B z j) := by
  have hNonzero39 := (hX z hz).1.1.1
  rw [sum_proj_deriv_rotated_frame_eq hNonzero39, curvatureDensity, mul_div_assoc', Finset.mul_sum]
  refine div_le_div_of_nonneg_right (Finset.sum_le_sum fun l _ => ?_) (norm_sq_pos6 hNonzero39).le
  rw [← quad_form_projected_frame_eq idem2 c hσ hX hz l]
  exact hle _

theorem projective_sum_eq_loss_weight {C : Cone N n}
    {σ : Fin R → Fin N → MvPolynomial (Fin N) ℂ} (c : Fin R → Fin R → MvPolynomial (Fin N × Fin N) ℂ)
    (hσ : ∀ y ∈ C.periodPoints2, ∀ i, C.IsTangent2 y fun l => MvPolynomial.eval y (σ i l))
    (idem2 : ConeGeometry3) {X : ℂ → ComplexVec N} {B : ℂ → Fin n → ComplexVec N} {L : ℂ → Fin (n + 1) → ComplexVec N}
    (hX : C.IsDualFrameOnClosedDisk X B L) {U : ℂ → Fin n → Fin n → ℂ} {z : ℂ} (hz : z ∈ closedBall (0 : ℂ) 1)
    (hGram6 : (Matrix.of (U z)).conjTranspose * Matrix.of (U z) = Matrix.of (restrictedWeightMatrix σ c L X z)) :
    ∑ j, projectiveMetricSq (X z) (transformedFrame U B z j) = curvatureDensity σ c (X z) := by
  rw [sum_proj_deriv_rotated_frame_eq (hX z hz).1.1.1, curvatureDensity]
  congr 1
  refine Finset.sum_congr rfl fun l _ => ?_
  rw [norm_sq_mul_vec_eq_quad_form, hGram6, quad_form_projected_frame_eq idem2 c hσ hX hz l]

private theorem continuousAt_lossWeight (σ : Fin R → Fin N → MvPolynomial (Fin N) ℂ)
    (c : Fin R → Fin R → MvPolynomial (Fin N × Fin N) ℂ) {y : ComplexVec N} (hy : y ≠ 0) :
    ContinuousAt (curvatureDensity σ c) y := by
  have hm : normSq2 y ≠ 0 := (norm_sq_pos6 hy).ne'
  have hSqAux : Continuous fun y : ComplexVec N => normSq2 y := by unfold normSq2; fun_prop
  have hSmooth : ∀ i j, ContinuousAt (fun y : ComplexVec N => normalizedWeightMatrix c y i j) y := by
    intro i j
    have h := ((PolynomialWeightRegularity.contDiffOn_weight_matrix c).continuousOn.continuousAt
      (isOpen_compl_singleton.mem_nhds hy))
    exact (continuous_apply j).continuousAt.comp ((continuous_apply i).continuousAt.comp h)
  have hRealization : ∀ i k, Continuous fun y : ComplexVec N => MvPolynomial.eval y (σ i k) :=
    fun i k => MvPolynomial.continuous_eval _
  have hAction4 : ∀ l k, ContinuousAt (fun y : ComplexVec N => tangentProjection y l k) y := by
    intro l k
    unfold tangentProjection
    have : ContinuousAt (fun y : ComplexVec N => ((normSq2 y : ℝ) : ℂ)) y :=
      (Complex.continuous_ofReal.comp hSqAux).continuousAt
    refine continuousAt_const.sub (ContinuousAt.div (by fun_prop) this (by exact_mod_cast hm))
  unfold curvatureDensity realQuadraticForm
  simp only [dotProduct, Matrix.mulVec, Pi.star_apply]
  refine ContinuousAt.div ?_ hSqAux.continuousAt hm
  fun_prop (disch := assumption)

theorem exists_loss_weight_bound_on_unit_sphere (idem2 : ConeGeometry3) (C : Cone N n) (σ : Fin R → Fin N → MvPolynomial (Fin N) ℂ)
    (c : Fin R → Fin R → MvPolynomial (Fin N × Fin N) ℂ) :
    ∃ A, ∀ y ∈ C.periodPoints2, normSq2 y = 1 → curvatureDensity σ c y ≤ A := by
  obtain ⟨A, hA⟩ := ((idem2 N n C).1.bddAbove_image (f := curvatureDensity σ c)
    fun y hy => (continuousAt_lossWeight σ c hy.1.1).continuousWithinAt)
  exact ⟨A, fun y hy h1 => hA ⟨y, ⟨hy, h1⟩, rfl⟩⟩

end ArithmeticCore.Hyperbolic2.LossWeightFrameBounds
