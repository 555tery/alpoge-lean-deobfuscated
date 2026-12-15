/- Reading edition
Expresses projective forms through orthogonal projections and combines frame coordinate
identities with matrix inequalities to bound the loss weight and establish equality under
factorization.
-/

import P.Hyperbolicity.R.RestrictedFrameMatrices
import P.Hyperbolicity.P.ProjectiveLossWeightDefinition

noncomputable section

open Metric

namespace ArithmeticCore.Hyperbolic2.Log2.ProjectiveLossWeightComparison

open ArithmeticCore.Hyperbolic2.LossWeightDefinitions ArithmeticCore.Hyperbolic2.Log2.RestrictedFrameMatrices

variable {N n R P : ℕ}

private theorem sq_norm_eq_re_star_dot (v : ComplexVec n) : normSq2 v = (star v ⬝ᵥ v).re := by
  simp only [normSq2, dotProduct, Pi.star_apply, Complex.re_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Complex.star_def, Complex.conj_mul']
  norm_cast

private theorem star_dot_self_eq_sq_norm2 (v : ComplexVec N) : star v ⬝ᵥ v = (normSq2 v : ℂ) := by
  simp only [normSq2, dotProduct, Pi.star_apply, Complex.ofReal_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Complex.star_def, Complex.conj_mul']
  norm_cast

private theorem normSq_pos10 {y : ComplexVec N} (hy : y ≠ 0) : 0 < normSq2 y := by
  obtain ⟨i, hi⟩ := Function.ne_iff.1 hy
  exact Finset.sum_pos' (fun _ _ => by positivity) ⟨i, Finset.mem_univ _, pow_pos (norm_pos_iff.2 hi) 2⟩

theorem sq_norm_mulVec_eq_gram_form (M : Matrix (Fin n) (Fin n) ℂ) (w : ComplexVec n) :
    normSq2 (M.mulVec w) = realQuadraticForm (M.conjTranspose * M) w := by
  rw [sq_norm_eq_re_star_dot, realQuadraticForm, ← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec (star w) M.conjTranspose,
    ← Matrix.star_mulVec]

theorem hermForm_conjTranspose_mul_mul (s : Matrix (Fin R) (Fin n) ℂ) (h : Matrix (Fin R) (Fin R) ℂ)
    (w : ComplexVec n) : realQuadraticForm (s.conjTranspose * h * s) w = realQuadraticForm h (s.mulVec w) := by
  simp only [realQuadraticForm]
  rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec (star w) s.conjTranspose,
    ← Matrix.star_mulVec]

private theorem projection_row_dot (y V : ComplexVec N) (l : Fin N) :
    tangentProjection y l ⬝ᵥ V = V l - y l * ((star y ⬝ᵥ V) / (normSq2 y : ℂ)) := by
  simp only [tangentProjection, dotProduct, sub_mul, Finset.sum_sub_distrib, ite_mul, one_mul, zero_mul,
    Finset.sum_ite_eq, Finset.mem_univ, ite_true, Pi.star_apply, Finset.mul_sum, Finset.sum_div]
  congr 1
  refine Finset.sum_congr rfl fun k _ => ?_
  ring

private theorem projection_row_dot_self {y : ComplexVec N} (hy : y ≠ 0) (l : Fin N) : tangentProjection y l ⬝ᵥ y = 0 := by
  have hm : (normSq2 y : ℂ) ≠ 0 := by exact_mod_cast (normSq_pos10 hy).ne'
  rw [projection_row_dot, star_dot_self_eq_sq_norm2, div_self hm, mul_one, sub_self]

private theorem projective_form_eq_projection_sum {y : ComplexVec N} (hy : y ≠ 0) (V : ComplexVec N) :
    projectiveMetricSq y V = (∑ l, ‖tangentProjection y l ⬝ᵥ V‖ ^ 2) / normSq2 y := by
  have hm := normSq_pos10 hy
  have aut_preserves_and_inverse : (normSq2 y : ℂ) ≠ 0 := by exact_mod_cast hm.ne'
  have key : ((∑ l, ‖tangentProjection y l ⬝ᵥ V‖ ^ 2 : ℝ) : ℂ) =
      (normSq2 V : ℂ) - (‖star y ⬝ᵥ V‖ ^ 2 : ℝ) / (normSq2 y : ℂ) := by
    rw [← star_dot_self_eq_sq_norm2 V]
    push_cast
    simp_rw [projection_row_dot, ← Complex.conj_mul', map_sub, map_mul, map_div₀, Complex.conj_ofReal]
    set p := star y ⬝ᵥ V
    have hp : ∑ l, starRingEnd ℂ (y l) * V l = p := rfl
    have hp' : ∑ l, starRingEnd ℂ (V l) * y l = starRingEnd ℂ p := by
      simp [p, dotProduct, map_sum, mul_comm]
    have hy2 : ∑ l, starRingEnd ℂ (y l) * y l = (normSq2 y : ℂ) := star_dot_self_eq_sq_norm2 y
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

theorem shiftedDetExpansion_sum_smul {K : ℕ} (σ : Fin R → Fin P → MvPolynomial (Fin N) ℂ) (y : ComplexVec N) (u : Fin K → ℂ)
    (b : Fin K → ComplexVec R) : evalFieldCombination σ y (∑ a, u a • b a) = ∑ a, u a • evalFieldCombination σ y (b a) := by
  funext l
  simp only [evalFieldCombination, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun i _ => by ring

theorem row_combination_single (σ : Fin R → Fin P → MvPolynomial (Fin N) ℂ) (y : ComplexVec N) (i : Fin R) :
    evalFieldCombination σ y (Pi.single i 1) = fun l => MvPolynomial.eval y (σ i l) := by
  funext l
  simp [evalFieldCombination, Pi.single_apply]

theorem linearIndependent_of_dual_family2 {k m : ℕ} {v : Fin k → ComplexVec m} {L : Fin k → ComplexVec m}
    (h : ∀ a b, L a ⬝ᵥ v b = if a = b then 1 else 0) : LinearIndependent ℂ v := by
  rw [Fintype.linearIndependent_iff]
  intro g hg a
  have := congrArg (fun w => L a ⬝ᵥ w) hg
  simpa [dotProduct_sum, dotProduct_smul, h] using this

theorem valid_frame_of_bounded_disc {C : Pair N n} {T : ℝ} {X : ℂ → ComplexVec N} {c : ℂ → Fin n → ComplexVec C.R}
    {L : ℂ → Fin (n + 1) → ComplexVec C.P} (hX : C.isBoundedDiskWithDualFrame T X c L) {z : ℂ} (hz : z ∈ closedBall (0 : ℂ) 1) :
    C.IsPolyBasis (X z) (c z) :=
  ⟨(hX.1 z hz).1, linearIndependent_of_dual_family2 (hX.1 z hz).2⟩

theorem exists_decomposition_field_eval (hPL : PairFrameProperties) {C : Pair N n} {T : ℝ} {X : ℂ → ComplexVec N} {c : ℂ → Fin n → ComplexVec C.R}
    {L : ℂ → Fin (n + 1) → ComplexVec C.P} (hX : C.isBoundedDiskWithDualFrame T X c L) {z : ℂ} (hz : z ∈ closedBall (0 : ℂ) 1)
    (i : Fin C.R) : ∃ a₀ : ℂ, (fun a => MvPolynomial.eval (X z) (C.value i a)) =
      a₀ • C.valueFrame (X z) (c z) 0 + ∑ k, evalPairingMatrix C.value L X z i k • evalFieldCombination C.value (X z) (c z k) ∧
      (fun l => MvPolynomial.eval (X z) (C.field i l)) =
      a₀ • X z + ∑ k, evalPairingMatrix C.value L X z i k • evalFieldCombination C.field (X z) (c z k) := by
  have hDual := (hX.1 z hz).2
  obtain ⟨a₀, a, hWitness, hf⟩ := ((hPL N n C (X z) (hX.1 z hz).1).2.1 (c z) (valid_frame_of_bounded_disc hX hz)).1
    (Pi.single i 1)
  have ha : ∀ k, a k = evalPairingMatrix C.value L X z i k := by
    intro k
    have h1 := congrArg (fun v => L z k.succ ⬝ᵥ v) hWitness
    have h2 : ∀ j, L z k.succ ⬝ᵥ evalFieldCombination C.value (X z) (c z j) = if k = j then 1 else 0 := fun j => by
      simpa [Pair.valueFrame, Fin.succ_inj] using hDual k.succ j.succ
    simp only [dotProduct_add, dotProduct_smul, dotProduct_sum, h2, hDual k.succ 0, row_combination_single] at h1
    simpa [evalPairingMatrix, Fin.succ_ne_zero] using h1.symm
  refine ⟨a₀, ?_, ?_⟩
  · rw [← row_combination_single, hWitness]
    simp only [ha]
  · rw [← row_combination_single, hf]
    simp only [ha]

theorem field_pairing_eq_restricted_mulVec (hPL : PairFrameProperties) {C : Pair N n} {T : ℝ} {X : ℂ → ComplexVec N}
    {c : ℂ → Fin n → ComplexVec C.R} {L : ℂ → Fin (n + 1) → ComplexVec C.P} (hX : C.isBoundedDiskWithDualFrame T X c L) {z : ℂ}
    (hz : z ∈ closedBall (0 : ℂ) 1) {ζ : ComplexVec N} (hζ : ζ ⬝ᵥ X z = 0) :
    (fun i => ζ ⬝ᵥ fun l => MvPolynomial.eval (X z) (C.field i l)) =
      (evalPairingMatrix C.value L X z).mulVec fun k => ζ ⬝ᵥ evalFieldCombination C.field (X z) (c z k) := by
  funext i
  obtain ⟨a₀, -, hf⟩ := exists_decomposition_field_eval hPL hX hz i
  show _ = ∑ k, evalPairingMatrix C.value L X z i k * (ζ ⬝ᵥ evalFieldCombination C.field (X z) (c z k))
  rw [hf, dotProduct_add, dotProduct_smul, hζ, smul_zero, zero_add, dotProduct_sum]
  simp only [dotProduct_smul, smul_eq_mul]

theorem value_pairing_eq_restricted_mulVec (hPL : PairFrameProperties) {C : Pair N n} {T : ℝ} {X : ℂ → ComplexVec N}
    {c : ℂ → Fin n → ComplexVec C.R} {L : ℂ → Fin (n + 1) → ComplexVec C.P} (hX : C.isBoundedDiskWithDualFrame T X c L) {z : ℂ}
    (hz : z ∈ closedBall (0 : ℂ) 1) {ξ : ComplexVec C.P}
    (hξ : (ξ ⬝ᵥ fun a => MvPolynomial.eval (X z) (C.euler a)) = 0) :
    (fun i => ξ ⬝ᵥ fun a => MvPolynomial.eval (X z) (C.value i a)) =
      (evalPairingMatrix C.value L X z).mulVec fun k => ξ ⬝ᵥ evalFieldCombination C.value (X z) (c z k) := by
  funext i
  obtain ⟨a₀, hWitness, -⟩ := exists_decomposition_field_eval hPL hX hz i
  show _ = ∑ k, evalPairingMatrix C.value L X z i k * (ξ ⬝ᵥ evalFieldCombination C.value (X z) (c z k))
  have h0 : C.valueFrame (X z) (c z) 0 = fun a => MvPolynomial.eval (X z) (C.euler a) := rfl
  rw [hWitness, dotProduct_add, dotProduct_smul, h0, hξ, smul_zero, zero_add, dotProduct_sum]
  simp only [dotProduct_smul, smul_eq_mul]

theorem field_pairing_transform {C : Pair N n} (U : ℂ → Fin n → Fin n → ℂ) (c : ℂ → Fin n → ComplexVec C.R) (z : ℂ)
    (y ζ : ComplexVec N) : (fun j => ζ ⬝ᵥ evalFieldCombination C.field y (subspaceBasisVec U c z j)) =
      (Matrix.of (U z)).mulVec fun a => ζ ⬝ᵥ evalFieldCombination C.field y (c z a) := by
  funext j
  show _ = ∑ a, U z j a * (ζ ⬝ᵥ evalFieldCombination C.field y (c z a))
  simp only [subspaceBasisVec, shiftedDetExpansion_sum_smul, dotProduct_sum, dotProduct_smul, smul_eq_mul]

private theorem projective_sum_eq_projected_norms {C : Pair N n} {X : ℂ → ComplexVec N} {z : ℂ} (hXNeZero4 : X z ≠ 0)
    (U : ℂ → Fin n → Fin n → ℂ) (c : ℂ → Fin n → ComplexVec C.R) :
    ∑ j, projectiveMetricSq (X z) (evalFieldCombination C.field (X z) (subspaceBasisVec U c z j)) =
      (∑ l, normSq2 ((Matrix.of (U z)).mulVec fun a => tangentProjection (X z) l ⬝ᵥ evalFieldCombination C.field (X z) (c z a))) /
        normSq2 (X z) := by
  simp_rw [projective_form_eq_projection_sum hXNeZero4, ← Finset.sum_div]
  rw [Finset.sum_comm]
  congr 1
  refine Finset.sum_congr rfl fun l _ => ?_
  rw [← field_pairing_transform]
  rfl

private theorem restricted_form_projection_eq (hPL : PairFrameProperties) {C : Pair N n} {T : ℝ}
    (h : Fin C.R → Fin C.R → MvPolynomial (Fin N × Fin N) ℂ) {X : ℂ → ComplexVec N} {c : ℂ → Fin n → ComplexVec C.R}
    {L : ℂ → Fin (n + 1) → ComplexVec C.P} (hX : C.isBoundedDiskWithDualFrame T X c L) {z : ℂ} (hz : z ∈ closedBall (0 : ℂ) 1)
    (l : Fin N) :
    realQuadraticForm (Matrix.of (restrictedWeightMatrix C.value h L X z)) (fun a => tangentProjection (X z) l ⬝ᵥ evalFieldCombination C.field (X z) (c z a)) =
      realQuadraticForm (FrameWeightRestriction.normalizedWeightMatrix h (X z)) fun i => tangentProjection (X z) l ⬝ᵥ fun k =>
        MvPolynomial.eval (X z) (C.field i k) := by
  rw [field_pairing_eq_restricted_mulVec hPL hX hz (projection_row_dot_self (hX.1 z hz).1.1 l)]
  exact hermForm_conjTranspose_mul_mul _ _ _

theorem weighted_loss_le_projective_sum (hPL : PairFrameProperties) {C : Pair N n} {T : ℝ}
    {h : Fin C.R → Fin C.R → MvPolynomial (Fin N × Fin N) ℂ}
    {X : ℂ → ComplexVec N} {c : ℂ → Fin n → ComplexVec C.R} {L : ℂ → Fin (n + 1) → ComplexVec C.P} (hX : C.isBoundedDiskWithDualFrame T X c L)
    {U : ℂ → Fin n → Fin n → ℂ} {z : ℂ} (hz : z ∈ closedBall (0 : ℂ) 1) {β : ℕ}
    (hle : ∀ w, normSq2 (X z) ^ β * realQuadraticForm (Matrix.of (restrictedWeightMatrix C.value h L X z)) w ≤
      normSq2 ((Matrix.of (U z)).mulVec w)) :
    normSq2 (X z) ^ β * curvatureDensity C.field h (X z) ≤ ∑ j, projectiveMetricSq (X z) (evalFieldCombination C.field (X z) (subspaceBasisVec U c z j)) := by
  have hXNeZero4 := (hX.1 z hz).1.1
  rw [projective_sum_eq_projected_norms hXNeZero4, curvatureDensity, mul_div_assoc', Finset.mul_sum]
  refine div_le_div_of_nonneg_right (Finset.sum_le_sum fun l _ => ?_) (normSq_pos10 hXNeZero4).le
  rw [← restricted_form_projection_eq hPL h hX hz l]
  exact hle _

theorem projective_sum_eq_loss_weight (hPL : PairFrameProperties) {C : Pair N n} {T : ℝ}
    {h : Fin C.R → Fin C.R → MvPolynomial (Fin N × Fin N) ℂ}
    {X : ℂ → ComplexVec N} {c : ℂ → Fin n → ComplexVec C.R} {L : ℂ → Fin (n + 1) → ComplexVec C.P} (hX : C.isBoundedDiskWithDualFrame T X c L)
    {U : ℂ → Fin n → Fin n → ℂ} {z : ℂ} (hz : z ∈ closedBall (0 : ℂ) 1)
    (hGram8 : (Matrix.of (U z)).conjTranspose * Matrix.of (U z) = Matrix.of (restrictedWeightMatrix C.value h L X z)) :
    ∑ j, projectiveMetricSq (X z) (evalFieldCombination C.field (X z) (subspaceBasisVec U c z j)) = curvatureDensity C.field h (X z) := by
  rw [projective_sum_eq_projected_norms (hX.1 z hz).1.1, curvatureDensity]
  congr 1
  refine Finset.sum_congr rfl fun l _ => ?_
  rw [sq_norm_mulVec_eq_gram_form, hGram8, restricted_form_projection_eq hPL h hX hz l]

end ArithmeticCore.Hyperbolic2.Log2.ProjectiveLossWeightComparison
