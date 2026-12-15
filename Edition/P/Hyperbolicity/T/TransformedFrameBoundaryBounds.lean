/- Reading edition
Shows that invertible coefficient transformations preserve valid frames and combines
boundary factorization with the frame certificate to bound the triple form sum and Gram
determinant.
-/

import P.Hyperbolicity.P.ProjectiveLossWeightComparison

noncomputable section

open Metric
open scoped ComplexOrder

namespace ArithmeticCore.Hyperbolic2.Log2.TransformedFrameBoundaryBounds

open ArithmeticCore.Hyperbolic2.Log2.RestrictedFrameMatrices ArithmeticCore.Hyperbolic2.Log2.ProjectiveLossWeightComparison

variable {N n : ℕ}

theorem value_frame_transform (C : Pair N n) (U : ℂ → Fin n → Fin n → ℂ) (c : ℂ → Fin n → ComplexVec C.R) (y : ComplexVec N)
    (z : ℂ) : C.valueFrame y (subspaceBasisVec U c z) =
      Fin.cons (C.valueFrame y (c z) 0) fun j => ∑ a, U z j a • C.valueFrame y (c z) a.succ := by
  unfold Pair.valueFrame
  congr 1
  funext j
  simp only [subspaceBasisVec, shiftedDetExpansion_sum_smul, Fin.cons_succ]

theorem valid_frame_of_invertible_transform {C : Pair N n} {T : ℝ} {X : ℂ → ComplexVec N} {c : ℂ → Fin n → ComplexVec C.R}
    {L : ℂ → Fin (n + 1) → ComplexVec C.P} (hX : C.isBoundedDiskWithDualFrame T X c L) {U : ℂ → Fin n → Fin n → ℂ} {z : ℂ}
    (hz : z ∈ closedBall (0 : ℂ) 1) (hDetNeZero21 : (Matrix.of (U z)).det ≠ 0) : C.IsPolyBasis (X z) (subspaceBasisVec U c z) := by
  refine ⟨(hX.1 z hz).1, ?_⟩
  have hd := (hX.1 z hz).2
  rw [value_frame_transform, Fintype.linearIndependent_iff]
  intro g hg
  have h0 := congrArg (fun v => L z 0 ⬝ᵥ v) hg
  simp only [Fin.sum_univ_succ, Fin.cons_zero, Fin.cons_succ, dotProduct_add, dotProduct_smul, dotProduct_sum,
    hd, smul_eq_mul, dotProduct_zero] at h0
  have hZeroSucc : ∀ a : Fin n, ((0 : Fin (n + 1)) = a.succ) = False := fun a => eq_false (Fin.succ_ne_zero a).symm
  simp only [hZeroSucc, ite_false, ite_true, mul_zero, mul_one, Finset.sum_const_zero, add_zero] at h0
  have hs : Matrix.vecMul (fun j => g j.succ) (Matrix.of (U z)) = 0 := by
    funext a
    have h1 := congrArg (fun v => L z a.succ ⬝ᵥ v) hg
    simp only [Fin.sum_univ_succ, Fin.cons_zero, Fin.cons_succ, dotProduct_add, dotProduct_smul, dotProduct_sum,
      hd, smul_eq_mul, dotProduct_zero, Fin.succ_inj] at h1
    simpa [Matrix.vecMul, dotProduct, Fin.succ_ne_zero, (Fin.succ_ne_zero a).symm] using h1
  have hz' := Matrix.eq_zero_of_vecMul_eq_zero hDetNeZero21 hs
  intro b
  exact Fin.cases h0 (fun j => congrFun hz' j) b

theorem value_pairing_transform {C : Pair N n} (U : ℂ → Fin n → Fin n → ℂ) (c : ℂ → Fin n → ComplexVec C.R) (z : ℂ)
    (y : ComplexVec N) (ξ : ComplexVec C.P) : (fun j => ξ ⬝ᵥ evalFieldCombination C.value y (subspaceBasisVec U c z j)) =
      (Matrix.of (U z)).mulVec fun a => ξ ⬝ᵥ evalFieldCombination C.value y (c z a) := by
  funext j
  show _ = ∑ a, U z j a * (ξ ⬝ᵥ evalFieldCombination C.value y (c z a))
  simp only [subspaceBasisVec, shiftedDetExpansion_sum_smul, dotProduct_sum, dotProduct_smul, smul_eq_mul]

theorem transformed_frame_boundary_bounds (hPL : PairFrameProperties) {C : MetricCone3 N n} {δ : ℝ} {φ : ComplexVec N → ℝ}
    {h : Fin C.R → Fin C.R → MvPolynomial (Fin N × Fin N) ℂ} (hc : C.isFrameCertificate δ φ h) {T : ℝ}
    {X : ℂ → ComplexVec N} {c : ℂ → Fin n → ComplexVec C.R} {L : ℂ → Fin (n + 1) → ComplexVec C.P} (hX : C.isBoundedDiskWithDualFrame T X c L)
    (hX1 : ∀ z ∈ sphere (0 : ℂ) 1, normSq2 (X z) = 1) {U : ℂ → Fin n → Fin n → ℂ}
    (hDetNeZero21 : ∀ z ∈ closedBall (0 : ℂ) 1, (Matrix.of (U z)).det ≠ 0)
    (hGram8 : ∀ z ∈ sphere (0 : ℂ) 1,
      (Matrix.of (U z)).conjTranspose * Matrix.of (U z) = Matrix.of (restrictedWeightMatrix C.value h L X z)) :
    (∀ z ∈ closedBall (0 : ℂ) 1, C.IsPolyBasis (X z) (subspaceBasisVec U c z)) ∧
      ∀ z ∈ sphere (0 : ℂ) 1, ∑ j, C.tripleForm δ φ (X z) (evalFieldCombination C.field (X z) (subspaceBasisVec U c z j)) ≤ n ∧
        Real.exp (-φ (X z)) ≤ blockMinGram (C.valueFrame (X z) (subspaceBasisVec U c z)) := by
  have hbasis : ∀ z ∈ closedBall (0 : ℂ) 1, C.IsPolyBasis (X z) (subspaceBasisVec U c z) := fun z hz =>
    valid_frame_of_invertible_transform hX hz (hDetNeZero21 z hz)
  refine ⟨hbasis, fun z hz => ?_⟩
  have hz' := sphere_subset_closedBall hz
  have hn1 := hX1 z hz
  refine (hc (X z) (hX.1 z hz').1 hn1).2 (subspaceBasisVec U c z) (hbasis z hz') fun ξ hξ => ?_
  have hEvalMat : FrameWeightRestriction.normalizedWeightMatrix h (X z) =
      Matrix.of fun i j => MvPolynomial.eval (fun p => X z p.1 * star (X z p.2)) (h i j) := by
    simp only [FrameWeightRestriction.normalizedWeightMatrix, hn1, Complex.ofReal_one, div_one]
  rw [value_pairing_transform, sq_norm_mulVec_eq_gram_form, hGram8 z hz, ← hEvalMat, value_pairing_eq_restricted_mulVec hPL hX hz' hξ]
  exact hermForm_conjTranspose_mul_mul _ _ _

end ArithmeticCore.Hyperbolic2.Log2.TransformedFrameBoundaryBounds
