/- Reading edition
Proves evaluation identities for integer polynomials whose parameter variables are
specialized to field constants, covering substitution, evaluation, renaming, ring
homomorphisms, sum reassociation and lifts into algebraic closures.
-/

import Mathlib
set_option autoImplicit false

namespace SupplementaryConsequences.C.Construction16
open MvPolynomial
variable {σ τ τ' γ Ω : Type} [Field Ω]

theorem map_aeval_int20 {A B F : Type} [CommRing A] [CommRing B] [Algebra ℤ A] [Algebra ℤ B] [FunLike F A B] [RingHomClass F A B] (φ : F)
    (v : σ → A) (R : MvPolynomial σ ℤ) : φ (aeval v R) = aeval (fun i => φ (v i)) R := by
  induction R using MvPolynomial.induction_on with
  | C a => simp only [eq_intCast, map_intCast]
  | add p q a b => simp only [map_add, a, b]
  | mul_X p i a => simp only [map_mul, a, aeval_X]
theorem bind_specialize_aeval (c : γ → Ω) (Q : τ → MvPolynomial (τ' ⊕ γ) ℤ) (R : MvPolynomial (τ ⊕ γ) ℤ) :
    bind₁ (fun t => (aeval (Sum.elim X fun j => C (c j)) (Q t) : MvPolynomial τ' Ω)) (aeval (Sum.elim X fun j => C (c j)) R) =
      aeval (Sum.elim X fun j => C (c j)) (aeval (Sum.elim Q fun j => X (.inr j)) R : MvPolynomial (τ' ⊕ γ) ℤ) := by
  rw [map_aeval_int20, map_aeval_int20]
  refine congrArg (fun v => aeval v R) (funext ?_)
  rintro (t | j)
  · simp only [Sum.elim_inl, bind₁_X_right]
  · simp only [Sum.elim_inr, bind₁_C_right, aeval_X]
theorem eval_specialize4 (c : γ → Ω) (x : τ → Ω) (R : MvPolynomial (τ ⊕ γ) ℤ) :
    eval x (aeval (Sum.elim X fun j => C (c j)) R : MvPolynomial τ Ω) = aeval (Sum.elim x c) R := by
  rw [map_aeval_int20]
  refine congrArg (fun v => aeval v R) (funext ?_)
  rintro (t | j) <;> simp
theorem aeval_sum_eq_zero_iff_coeffs_eq_zero (c : γ → Ω) (R : MvPolynomial (τ ⊕ γ) ℤ) : (aeval (Sum.elim X fun j => C (c j)) R : MvPolynomial τ Ω) = 0 ↔
    ∀ a : (sumAlgEquiv ℤ τ γ R).support, aeval c ((sumAlgEquiv ℤ τ γ R).coeff a) = 0 := by
  have : (aeval (Sum.elim X fun j => C (c j)) R : MvPolynomial τ Ω) =
      map (aeval c : MvPolynomial γ ℤ →ₐ[ℤ] Ω).toRingHom (sumAlgEquiv ℤ τ γ R) := by
    induction R using MvPolynomial.induction_on with
    | C a => simp only [eq_intCast, map_intCast]
    | add p q a b => simp only [map_add, a, b]
    | mul_X p i a => rw [map_mul, map_mul, map_mul, a]; rcases i with i | i <;> simp
  rw [this, MvPolynomial.eq_zero_iff]
  simp only [coeff_map]
  exact ⟨fun h a => h a, fun h a => by
    by_cases m : a ∈ (sumAlgEquiv ℤ τ γ R).support
    exacts [h ⟨a, m⟩, by rw [notMem_support_iff.1 m, map_zero]]⟩
theorem aeval_rename_of_comp {v : τ → Ω} {w : σ → Ω} {f : σ → τ} (h : ∀ i, v (f i) = w i) (R : MvPolynomial σ ℤ) :
    aeval v (rename f R) = aeval w R := by rw [aeval_rename, show v ∘ f = w from funext h]
theorem aeval_rename_eq_zero_of_map {Ω' : Type} [Field Ω'] (φ : Ω →+* Ω') {v : σ → Ω} {R : MvPolynomial σ ℤ} (h : aeval v R = 0) {w : τ → Ω'} {f : σ → τ}
    (e : ∀ i, w (f i) = φ (v i)) : aeval w (rename f R) = 0 := by rw [aeval_rename_of_comp e, ← map_aeval_int20 φ, h, map_zero]
theorem lift {K A : Type} [Field K] [CharZero K] [Field A] [CharZero A] [Algebra.IsAlgebraic ℚ A] (s : K →+* A) :
    ∃ φ : A →+* AlgebraicClosure K, ∀ a, φ (s a) = algebraMap K _ a := by
  let _ := s.toAlgebra
  have : IsScalarTower ℚ K A := .of_algebraMap_eq' (Subsingleton.elim _ _)
  have : Algebra.IsAlgebraic K A := .tower_top (K := ℚ) K
  exact ⟨(IsAlgClosed.lift : A →ₐ[K] AlgebraicClosure K), (IsAlgClosed.lift : A →ₐ[K] AlgebraicClosure K).commutes⟩
theorem aeval_rename_sumAssoc {γ ι ι' κ Ω : Type} [Field Ω] (Y : κ → MvPolynomial ((γ ⊕ ι) ⊕ ι') ℤ) (c : γ → Ω) (z : ι ⊕ ι' → Ω) (i : κ) :
    aeval (Sum.elim c z) (rename (Equiv.sumAssoc γ ι ι') (Y i)) = aeval (Sum.elim (Sum.elim c (z ∘ .inl)) (z ∘ .inr)) (Y i) :=
  aeval_rename_of_comp (by rintro ((a | a) | a) <;> rfl) _
theorem map_presented_submodule {γ γ' ι ι' Ω : Type} [Field Ω] (R : MvPolynomial (γ ⊕ ι) ℤ) (j : γ → γ') (f : ι → ι') (c : γ' → Ω) (z : ι' → Ω) :
    aeval (Sum.elim c z) (rename (Sum.map j f) R) = aeval (Sum.elim (c ∘ j) (z ∘ f)) R :=
  aeval_rename_of_comp (by rintro (a | a) <;> rfl) _
theorem aeval_rename_inl3 {γ ι Ω : Type} [Field Ω] (R : MvPolynomial γ ℤ) (c : γ → Ω) (z : ι → Ω) :
    aeval (Sum.elim c z) (rename Sum.inl R) = aeval c R := aeval_rename_of_comp (fun _ => rfl) _

end SupplementaryConsequences.C.Construction16
