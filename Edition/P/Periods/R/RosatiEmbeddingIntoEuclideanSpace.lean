/- Reading edition
Identifies real matrices with Euclidean space so that the inner product is the trace of
A·Bᵀ. Uses this to build trace-form embeddings of rings carrying a transpose-compatible
involution.
-/

import P.AdditionalResults.I.IntegralRingAndShortBasisStructures
import P.Periods.E.EndomorphismRingsAndPeriodLattices

namespace PeriodLatticeRealization

open Matrix Independence4

variable {κ : Type} [Fintype κ] [DecidableEq κ] {j : Matrix κ κ ℝ} {E : Matrix κ κ ℤ}

open RealInnerProductSpace MatrixOrder

private noncomputable def matrixEuclideanEquiv : Matrix κ κ ℝ ≃ₗ[ℝ] EuclideanSpace ℝ (κ × κ) :=
  (LinearEquiv.curry ℝ ℝ κ κ).symm.trans (WithLp.linearEquiv 2 ℝ _).symm

omit [DecidableEq κ] in
private theorem inner_matrixEuclid_eq_trace (A B : Matrix κ κ ℝ) : ⟪matrixEuclideanEquiv A, matrixEuclideanEquiv B⟫ = (A * Bᵀ).trace := by
  simp only [PiLp.inner_apply, Fintype.sum_prod_type, trace, diag, mul_apply, transpose_apply]
  exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun k _ => mul_comm (B i k) (A i k)

omit [DecidableEq κ] in
private theorem norm_matrixEuclid_mul_le (A B : Matrix κ κ ℝ) : ‖matrixEuclideanEquiv (A * B)‖ ≤ ‖matrixEuclideanEquiv A‖ * ‖matrixEuclideanEquiv B‖ := by
  have h : ∀ C : Matrix κ κ ℝ, ‖matrixEuclideanEquiv C‖ ^ 2 = ∑ i, ∑ k, C i k ^ 2 := fun C => by
    rw [EuclideanSpace.real_norm_sq_eq, Fintype.sum_prod_type]
    rfl
  refine (pow_le_pow_iff_left₀ (norm_nonneg _) (by positivity) two_ne_zero).1 ?_
  rw [mul_pow, h, h, h, Finset.sum_comm (f := fun i k => B i k ^ 2), Finset.sum_mul_sum]
  exact Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun k _ => Finset.sum_mul_sq_le_sq_mul_sq _ _ _

private theorem exists_traceEmbedding_of_injective {R : Type} [Ring R] (φ : R →+* Matrix κ κ ℝ) (hφ : Function.Injective φ)
    (adj : R → R) (hadj : ∀ a, φ (adj a) = (φ a)ᵀ) (hint : ∀ a, ∃ z : ℤ, (φ a).trace = z) :
    ∃ F : AdjointEmbedding R (EuclideanSpace ℝ (κ × κ)), F.adjoint = adj ∧ ∀ a, ‖F.embed a‖ ^ 2 = (φ (a * adj a)).trace := by
  let ι : R →+ EuclideanSpace ℝ (κ × κ) := matrixEuclideanEquiv.toAddEquiv.toAddMonoidHom.comp φ.toAddMonoidHom
  let α : R →+ EuclideanSpace ℝ (κ × κ) →ₗ[ℝ] EuclideanSpace ℝ (κ × κ) :=
    (matrixEuclideanEquiv.conj.toLinearMap.comp (LinearMap.mul ℝ _)).toAddMonoidHom.comp φ.toAddMonoidHom
  have hι : ∀ a, ι a = matrixEuclideanEquiv (φ a) := fun _ => rfl
  have hα : ∀ a B, α a (matrixEuclideanEquiv B) = matrixEuclideanEquiv (φ a * B) := fun a B => by simp [α, LinearEquiv.conj_apply]
  refine ⟨⟨ι, α, adj, fun a b => by rw [hι, hι, hα, map_mul], fun a u v => ?_, fun a b x => ?_, fun a v => ?_,
    fun a b => ?_, matrixEuclideanEquiv.injective.comp hφ⟩, rfl, fun a => ?_⟩
  · obtain ⟨u, rfl⟩ := matrixEuclideanEquiv.surjective u
    obtain ⟨v, rfl⟩ := matrixEuclideanEquiv.surjective v
    rw [hα, hα, inner_matrixEuclid_eq_trace, inner_matrixEuclid_eq_trace, hadj, transpose_mul, transpose_transpose, Matrix.mul_assoc, trace_mul_comm,
      Matrix.mul_assoc]
  · rw [hι, hι, hι, hι, inner_matrixEuclid_eq_trace, inner_matrixEuclid_eq_trace, map_mul, map_mul, hadj, transpose_mul, transpose_transpose,
      Matrix.mul_assoc]
  · obtain ⟨v, rfl⟩ := matrixEuclideanEquiv.surjective v
    rw [hα, hι]
    exact norm_matrixEuclid_mul_le _ _
  · rw [hι, hι, inner_matrixEuclid_eq_trace, ← hadj, ← map_mul]
    exact hint _
  · rw [← real_inner_self_eq_norm_sq]
    change ⟪ι a, ι a⟫ = _
    rw [hι, inner_matrixEuclid_eq_trace, map_mul, hadj]

theorem IsPrincipalPolarization.exists_adjoint_embedding2 (h : IsPrincipalPolarization j E) :
    ∃ F : AdjointEmbedding (endomorphismRing j) (EuclideanSpace ℝ (κ × κ)),
      (∀ a, (F.adjoint a : Matrix κ κ ℤ) = E⁻¹ * (a : Matrix κ κ ℤ)ᵀ * E) ∧ ∀ a, ‖F.embed a‖ ^ 2 = rosatiTrace E a := by
  let c : Matrix κ κ ℤ →+* Matrix κ κ ℝ := (Int.castRingHom ℝ).mapMatrix
  have hct : ∀ A, c Aᵀ = (c A)ᵀ := fun _ => rfl
  have hmem : ∀ A, A ∈ endomorphismRing j ↔ j * c A = c A * j := fun A => by
    simp only [endomorphismRing, Subring.mem_comap, Subring.mem_centralizer_iff, Set.mem_singleton_iff, forall_eq, c]
  have hpos : (jᵀ * c E).PosDef := h.positive
  obtain ⟨U, hU, hS⟩ := CStarAlgebra.isStrictlyPositive_iff_eq_star_mul_self.1 hpos.isStrictlyPositive
  rw [star_eq_conjTranspose, conjTranspose_eq_transpose_of_trivial] at hS
  have hsym : jᵀ * c E = -(c E * j) := by
    have e := hpos.isHermitian.eq
    rw [conjTranspose_eq_transpose_of_trivial, transpose_mul, transpose_transpose, ← hct, h.alternating, map_neg,
      neg_mul] at e
    exact e.symm
  have hE : ∀ A, c E * c (E⁻¹ * Aᵀ * E) = (c A)ᵀ * c E := fun A => by
    rw [← map_mul, ← Matrix.mul_assoc, ← Matrix.mul_assoc, mul_nonsing_inv _ h.detIsUnit, Matrix.one_mul, map_mul, hct]
  have hT : ∀ a : endomorphismRing j, jᵀ * (c a)ᵀ = (c a)ᵀ * jᵀ := fun a => by
    rw [← transpose_mul, ← transpose_mul, (hmem _).1 a.2]
  have hadj : ∀ a : endomorphismRing j, E⁻¹ * (a : Matrix κ κ ℤ)ᵀ * E ∈ endomorphismRing j := fun a => by
    refine (hmem _).2 ((((isUnit_iff_isUnit_det E).2 h.detIsUnit).map c).mul_left_cancel (neg_injective ?_))
    rw [← Matrix.mul_assoc, ← neg_mul, ← hsym, Matrix.mul_assoc, hE, ← Matrix.mul_assoc (c E), hE, Matrix.mul_assoc,
      ← mul_neg, ← hsym, ← Matrix.mul_assoc, ← Matrix.mul_assoc, hT]
  obtain ⟨U, rfl⟩ := hU
  let φ : endomorphismRing j →+* Matrix κ κ ℝ :=
    (MulSemiringAction.toRingHom _ _ (ConjAct.toConjAct U)).comp (c.comp (endomorphismRing j).subtype)
  have hφ : ∀ a, φ a = U * c a * (U⁻¹ :) := fun _ => rfl
  have hStepError : ∀ a, (φ a).trace = (a : Matrix κ κ ℤ).trace := fun a => by
    rw [hφ, trace_mul_cycle, Units.inv_mul, Matrix.one_mul]
    simp [c, trace]
  refine (exists_traceEmbedding_of_injective φ (fun a b hab => ?_) (fun a => ⟨_, hadj a⟩) (fun a => ?_)
    fun a => ⟨_, hStepError a⟩).imp fun F ⟨hF, hn⟩ => ⟨fun a => by rw [hF], fun a => by rw [hn, hStepError]; rfl⟩
  · rw [hφ, hφ, Units.mul_left_inj, Units.mul_right_inj] at hab
    exact Subtype.ext (map_injective Int.cast_injective hab)
  · refine ((isUnit_transpose _).2 U.isUnit).mul_left_cancel ?_
    have e : U.valᵀ * U.val * c (E⁻¹ * (a : Matrix κ κ ℤ)ᵀ * E) = (c a)ᵀ * (U.valᵀ * U.val) := by
      rw [← hS, Matrix.mul_assoc, hE, ← Matrix.mul_assoc, hT, Matrix.mul_assoc]
    rw [← transpose_mul, hφ, hφ, Units.inv_mul_cancel_right, transpose_mul, ← Matrix.mul_assoc, ← Matrix.mul_assoc, e,
      ← Matrix.mul_assoc, Units.mul_inv_cancel_right]

end PeriodLatticeRealization
