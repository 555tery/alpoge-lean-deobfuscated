/- Reading edition
Shows elements with bounded rational or implicit expressions lie in or are algebraic over
subfields containing the generators, identifies their partial derivatives, and transports
polynomial evaluations along ring homomorphisms.
-/

import P.Hypersurfaces.E.EffectiveFormBoundsAndCertificates

set_option autoImplicit false
noncomputable section
namespace UniformPoints2.FieldDescent
open MvPolynomial IntermediateField Set
open SmoothHypersurfaces2.Vojta (HasBoundedRationalExpression HasBoundedImplicitDerivative)
variable {k K ι : Type} [Field k] [Field K] [Algebra k K] [Fintype ι] {b : ℕ} {y v : ι → K} {u : K}
theorem mem_of_bounded_rational_expression (h : HasBoundedRationalExpression b y u) (F : IntermediateField k K) (m : ∀ i, y i ∈ F) : u ∈ F := by
  obtain ⟨s, s0, ⟨P, -, p⟩, Q, -, q⟩ := h
  have e : ∀ P : MvPolynomial ι ℤ, aeval y P ∈ F := fun P => eval₂_mem (fun _ _ => intCast_mem F _) m
  rw [← mul_div_cancel_left₀ u s0, ← q, ← p]
  exact div_mem (e Q) (e P)
theorem isAlgebraic_of_implicit_expression (h : HasBoundedImplicitDerivative b y u v) (F : IntermediateField k K) (m : ∀ i, y i ∈ F) : IsAlgebraic F u := by
  classical
  obtain ⟨R, -, z, n, -⟩ := h
  have ex : ∀ R : MvPolynomial (Option ι) ℤ, ∃ p : Polynomial F, Polynomial.aeval u p = aeval (fun o : Option ι => o.elim u y) R ∧
      Polynomial.aeval u p.derivative = aeval (fun o : Option ι => o.elim u y) (pderiv none R) := fun R => by
    induction R using MvPolynomial.induction_on with
    | C c => exact ⟨c, by simp, by simp⟩
    | add p q a b =>
      obtain ⟨p', a, a'⟩ := a
      obtain ⟨q', b, b'⟩ := b
      exact ⟨p' + q', by rw [map_add, map_add, a, b], by rw [map_add, map_add, map_add, map_add, a', b']⟩
    | mul_X p o a =>
      obtain ⟨p', a, a'⟩ := a
      cases o with
      | none => exact ⟨p' * Polynomial.X, by simp [a], by simp [a, a', mul_comm, add_comm]⟩
      | some i => exact ⟨p' * Polynomial.C ⟨y i, m i⟩, by simp [a], by simp [a', mul_comm]⟩
  obtain ⟨p, a, a'⟩ := ex R
  exact ⟨p, fun q => n (by rw [← a', q, map_zero, map_zero]), a.trans z⟩
theorem partial_derivative_eq_of_implicit [DecidableEq ι] (h : HasBoundedImplicitDerivative b y u v) (δ : Derivation k K K) (a : ι) (d : ∀ i, δ (y i) = if a = i then 1 else 0) : v a = δ u := by
  obtain ⟨R, -, z, n, e⟩ := h
  have ch : ∀ R : MvPolynomial (Option ι) ℤ, δ (aeval (fun o : Option ι => o.elim u y) R) =
      aeval (fun o : Option ι => o.elim u y) (pderiv (some a) R) + δ u * aeval (fun o : Option ι => o.elim u y) (pderiv none R) := fun R => by
    induction R using MvPolynomial.induction_on with
    | C c => simp
    | add p q r s => simp only [map_add, r, s]; ring
    | mul_X p o r =>
      cases o with
      | none => simp [r]; ring
      | some i =>
        by_cases t : a = i
        · subst t
          simp [r, d]; ring
        · simp [r, d, t, Ne.symm t]; ring
  have := ch R
  rw [z, map_zero] at this
  exact mul_right_cancel₀ n (add_left_cancel ((e a).trans this))
theorem is_transcendence_basis_of_basis_algebraic {x w : ι → K} (tb : IsTranscendenceBasis k w) (h : ∀ j, IsAlgebraic (adjoin k (range x)) (w j)) : IsTranscendenceBasis k x := by
  have : Algebra.IsAlgebraic (Algebra.adjoin k (range x)) K := isAlgebraic_adjoin_iff_top.1 ⟨fun z => by
    have l : Algebra.adjoin k (range w) ≤ ((algebraicClosure (adjoin k (range x)) K).restrictScalars k).toSubalgebra :=
      Algebra.adjoin_le (range_subset_iff.2 fun j => mem_algebraicClosure_iff.2 (h j))
    have a : IsAlgebraic (algebraicClosure (adjoin k (range x)) K) z := (tb.isAlgebraic.isAlgebraic z).tower_top_of_subalgebra_le l
    exact a.restrictScalars _⟩
  exact Algebra.IsAlgebraic.isTranscendenceBasis_of_le_trdeg_of_finite k x tb.cardinalMk_eq_trdeg.le
omit [Fintype ι] in
theorem eval_map_comp_algebra_map_eq_map_aeval {L : Type} [Field L] (φ : K →+* L) (y : ι → K) (P : MvPolynomial ι k) : eval (φ ∘ y) (map (φ.comp (algebraMap k K)) P) = φ (aeval y P) := by
  rw [aeval_def, eval₂_comp_left, eval_map]
omit [Fintype ι] in
theorem eval_map_eq_map_eval {L : Type} [Field L] (ψ : k →+* L) (y : ι → k) (P : MvPolynomial ι k) : eval (ψ ∘ y) (map ψ P) = ψ (eval y P) := by
  rw [eval_map, eval₂_comp]
end UniformPoints2.FieldDescent
