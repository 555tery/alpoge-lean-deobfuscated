/- Reading edition
Constructs the adjoint involution on integral matrices commuting with a complex structure
and realizes its trace pairing through a real matrix embedding.
-/

import P.AdditionalResults.H.HermitianTraceAndSimilitudeDefinitions
import P.Periods.E.EndomorphismRingsAndPeriodLattices

namespace PeriodLatticeRealization

open Matrix WeilHeight

variable {κ : Type} [Fintype κ] [DecidableEq κ] {j : Matrix κ κ ℝ} {E : Matrix κ κ ℤ} {N : ℕ}

private theorem mem_endomorphisms_iff_mul_eq {x : Matrix κ κ ℤ} :
    x ∈ endomorphismRing j ↔ j * x.map ((↑) : ℤ → ℝ) = x.map ((↑) : ℤ → ℝ) * j := by
  simp [endomorphismRing, Subring.mem_centralizer_iff]

omit [DecidableEq κ] in
private theorem map_intCast_mul6 (x y : Matrix κ κ ℤ) :
    (x * y).map ((↑) : ℤ → ℝ) = x.map (↑) * y.map (↑) :=
  Matrix.map_mul (f := Int.castRingHom ℝ)

private theorem IsPrincipalPolarization.transpose_mul_eq_neg_mul (h : IsPrincipalPolarization j E) :
    jᵀ * E.map ((↑) : ℤ → ℝ) = -(E.map ((↑) : ℤ → ℝ) * j) := by
  have h1 : (jᵀ * E.map ((↑) : ℤ → ℝ))ᵀ = jᵀ * E.map ((↑) : ℤ → ℝ) := by
    rw [← conjTranspose_eq_transpose_of_trivial]
    exact h.positive.1
  have h2 : (E.map ((↑) : ℤ → ℝ))ᵀ = -E.map ((↑) : ℤ → ℝ) := by
    rw [← transpose_map, h.alternating]
    ext a b
    simp
  rw [← h1, transpose_mul, transpose_transpose, h2, Matrix.neg_mul]

omit [DecidableEq κ] in
private theorem cast_adjoint_identity {x s : Matrix κ κ ℤ} (hs : E * s = xᵀ * E) :
    E.map ((↑) : ℤ → ℝ) * s.map (↑) = (x.map ((↑) : ℤ → ℝ))ᵀ * E.map (↑) := by
  rw [← map_intCast_mul6, hs, map_intCast_mul6, transpose_map]

private theorem IsPrincipalPolarization.exists_adjoint_endomorphism (h : IsPrincipalPolarization j E) (x : endomorphismRing j) :
    ∃ s : endomorphismRing j, E * s.1 = x.1ᵀ * E := by
  have hs : E * (E⁻¹ * (x.1ᵀ * E)) = x.1ᵀ * E := mul_nonsing_inv_cancel_left _ _ h.detIsUnit
  refine ⟨⟨_, mem_endomorphisms_iff_mul_eq.2 ?_⟩, hs⟩
  have hE : IsUnit (E.map ((↑) : ℤ → ℝ)) :=
    ((isUnit_iff_isUnit_det E).2 h.detIsUnit).map (Int.castRingHom ℝ).mapMatrix
  have h1 := cast_adjoint_identity hs
  have h2 := congrArg transpose (mem_endomorphisms_iff_mul_eq.1 x.2)
  have h3 : E.map ((↑) : ℤ → ℝ) * j = -(jᵀ * E.map (↑)) := by rw [h.transpose_mul_eq_neg_mul, neg_neg]
  rw [transpose_mul, transpose_mul] at h2
  refine hE.mul_left_cancel ?_
  generalize (E⁻¹ * (x.1ᵀ * E)).map ((↑) : ℤ → ℝ) = S at h1 ⊢
  rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, h1, Matrix.mul_assoc _ _ j, h3, Matrix.neg_mul, Matrix.mul_assoc, h1,
    Matrix.mul_neg, ← Matrix.mul_assoc, ← Matrix.mul_assoc, h2]

theorem IsPrincipalPolarization.exists_adjoint_star_ring (h : IsPrincipalPolarization j E) :
    ∃ _ : StarRing (endomorphismRing j), ∀ x : endomorphismRing j, E * (star x).1 = x.1ᵀ * E := by
  have hE : IsUnit E := (isUnit_iff_isUnit_det E).2 h.detIsUnit
  choose s hs using h.exists_adjoint_endomorphism
  have ext : ∀ x y : endomorphismRing j, E * x.1 = E * y.1 → x = y := fun x y e => Subtype.ext (hE.mul_left_cancel e)
  refine ⟨{ star := s, star_involutive := fun x => ext _ _ ?_, star_mul := fun x y => ext _ _ ?_,
            star_add := fun x y => ext _ _ ?_ }, hs⟩
  · have e := congrArg transpose (hs x)
    rw [transpose_mul, transpose_mul, transpose_transpose, h.alternating, Matrix.mul_neg, Matrix.neg_mul,
      neg_inj] at e
    exact (hs _).trans e
  · change E * (s (x * y)).1 = E * ((s y).1 * (s x).1)
    rw [hs, ← Matrix.mul_assoc, hs, Matrix.mul_assoc, hs, ← Matrix.mul_assoc, ← transpose_mul, Subring.coe_mul]
  · change E * (s (x + y)).1 = E * ((s x).1 + (s y).1)
    rw [hs, Matrix.mul_add, hs, hs, ← Matrix.add_mul, ← transpose_add, Subring.coe_add]

omit [DecidableEq κ] in
private theorem trace_transpose_mul_self_eq_sum_sq (A : Matrix κ κ ℝ) : (Aᵀ * A).trace = ∑ b, ∑ a, A a b ^ 2 := by
  simp [trace, Matrix.mul_apply, sq]

omit [DecidableEq κ] in
private theorem trace_gram_mul_le (A B : Matrix κ κ ℝ) :
    ((A * B)ᵀ * (A * B)).trace ≤ (Aᵀ * A).trace * (Bᵀ * B).trace := by
  rw [trace_transpose_mul_self_eq_sum_sq, trace_transpose_mul_self_eq_sum_sq, trace_transpose_mul_self_eq_sum_sq, Finset.sum_comm (f := fun b a =>
    A a b ^ 2), Finset.mul_sum]
  refine Finset.sum_le_sum fun b _ => ?_
  rw [Finset.sum_mul]
  exact Finset.sum_le_sum fun a _ => Finset.sum_mul_sq_le_sq_mul_sq _ _ _

open scoped MatrixOrder in
private theorem IsPrincipalPolarization.exists_injective_positive_trace (h : IsPrincipalPolarization j E) [StarRing (endomorphismRing j)]
    (hs : ∀ x : endomorphismRing j, E * (star x).1 = x.1ᵀ * E) :
    ∃ φ : endomorphismRing j →+* Matrix κ κ ℝ, Function.Injective φ ∧
      ∀ x, (((star x * x).1.trace : ℤ) : ℝ) = ((φ x)ᵀ * φ x).trace := by
  obtain ⟨C, ⟨C, rfl⟩, hC⟩ := CStarAlgebra.isStrictlyPositive_iff_eq_star_mul_self.mp h.positive.isStrictlyPositive
  rw [star_eq_conjTranspose, conjTranspose_eq_transpose_of_trivial] at hC
  let ψ : endomorphismRing j →+* Matrix κ κ ℝ := (Int.castRingHom ℝ).mapMatrix.comp (endomorphismRing j).subtype
  let φ : endomorphismRing j →+* Matrix κ κ ℝ := (MulSemiringAction.toRingHom _ _ (ConjAct.toConjAct C)).comp ψ
  have hφ : ∀ x, φ x = C.1 * x.1.map ((↑) : ℤ → ℝ) * (C⁻¹).1 := fun x => rfl
  have hStepError : ∀ x, (φ x).trace = ((x.1.trace : ℤ) : ℝ) := fun x => by
    rw [hφ, trace_units_conj]
    simp [trace]
  have hStarEq : ∀ x, φ (star x) = (φ x)ᵀ := fun x => by
    have h1 : C.1ᵀ * C.1 * (star x).1.map ((↑) : ℤ → ℝ) = (x.1.map ((↑) : ℤ → ℝ))ᵀ * (C.1ᵀ * C.1) := by
      rw [← hC, h.transpose_mul_eq_neg_mul, Matrix.neg_mul, Matrix.mul_assoc, mem_endomorphisms_iff_mul_eq.1 (star x).2, ← Matrix.mul_assoc,
        cast_adjoint_identity (hs x), Matrix.mul_neg, Matrix.mul_assoc]
    have h2 : (C⁻¹).1ᵀ * C.1ᵀ = 1 := by rw [← transpose_mul, Units.mul_inv, transpose_one]
    rw [hφ, hφ, transpose_mul, transpose_mul, ← Matrix.one_mul (C.1 * _ * _), ← h2]
    calc _ = (C⁻¹).1ᵀ * (C.1ᵀ * C.1 * (star x).1.map ((↑) : ℤ → ℝ)) * (C⁻¹).1 := by simp only [Matrix.mul_assoc]
      _ = _ := by rw [h1]; simp only [Matrix.mul_assoc, Units.mul_inv, Matrix.mul_one]
  refine ⟨φ, fun x y e => ?_, fun x => by rw [← hStarEq, ← map_mul, hStepError]⟩
  rw [hφ, hφ, Units.mul_left_inj, Units.mul_right_inj] at e
  exact Subtype.ext (Matrix.map_injective Int.cast_injective e)

theorem IsPrincipalPolarization.is_positive_submultiplicative_trace (h : IsPrincipalPolarization j E) [StarRing (endomorphismRing j)]
    (hs : ∀ x : endomorphismRing j, E * (star x).1 = x.1ᵀ * E) :
    IsPositiveSubmultiplicativeTrace ((traceAddMonoidHom κ ℤ).comp (endomorphismRing j).subtype.toAddMonoidHom) := by
  obtain ⟨φ, hφ, hτ⟩ := h.exists_injective_positive_trace hs
  refine ⟨fun x y => trace_mul_comm x.1 y.1, fun x hx => ?_, fun x y => ?_⟩
  · have h0 : φ x ≠ 0 := fun e => hx (hφ (e.trans (map_zero φ).symm))
    have h1 : 0 ≤ ((φ x)ᵀ * φ x).trace := by
      rw [trace_transpose_mul_self_eq_sum_sq]
      positivity
    have h2 : ((φ x)ᵀ * φ x).trace ≠ 0 := fun e => h0 (by
      rwa [← conjTranspose_eq_transpose_of_trivial, trace_conjTranspose_mul_self_eq_zero_iff] at e)
    have h3 := h1.lt_of_ne' h2
    rw [← hτ] at h3
    exact_mod_cast h3
  · have h3 := trace_gram_mul_le (φ x) (φ y)
    rw [← map_mul, ← hτ, ← hτ, ← hτ] at h3
    exact_mod_cast h3

end PeriodLatticeRealization
