/- Reading edition
Develops the pairing ⟨P, Q⟩ = Σ α! P_α Q_α on multivariate polynomials, proving linearity,
a derivative adjunction, a chain rule, invariance under adjoint linear substitution and
positive definiteness over ℚ.
-/

import P.Varieties.F.FoundationalInputBundle

set_option autoImplicit false
open MvPolynomial

namespace ProjectiveVarieties2.K.ComplexSubstitutionBounds
variable {R σ : Type} [CommRing R]

theorem pair_eq_sum_of_support_subset2 (P Q : MvPolynomial σ R) {s : Finset (σ →₀ ℕ)} (h : P.support ⊆ s) :
    pair2 P Q = ∑ α ∈ s, (α.prod fun _ k => (k.factorial : R)) * P.coeff α * Q.coeff α :=
  Finset.sum_subset h fun α _ n => by rw [notMem_support_iff.1 n, mul_zero, zero_mul]

theorem add (P P' Q : MvPolynomial σ R) : pair2 (P + P') Q = pair2 P Q + pair2 P' Q := by
  classical
  rw [pair_eq_sum_of_support_subset2 _ _ support_add, pair_eq_sum_of_support_subset2 P Q Finset.subset_union_left, pair_eq_sum_of_support_subset2 P' Q Finset.subset_union_right, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun α _ => by simp [mul_add, add_mul]

theorem mono (α : σ →₀ ℕ) (a : R) (Q : MvPolynomial σ R) :
    pair2 (monomial α a) Q = (α.prod fun _ k => (k.factorial : R)) * a * Q.coeff α := by
  classical
  rw [pair_eq_sum_of_support_subset2 _ _ support_monomial_subset, Finset.sum_singleton, coeff_monomial, ite_eq_left rfl]

theorem pair_zero_left (Q : MvPolynomial σ R) : pair2 0 Q = 0 := by simp [pair2]

theorem pair_mul_C_mul_X (P Q : MvPolynomial σ R) (a : R) (i : σ) : pair2 (P * (C a * X i)) Q = a * pair2 P (pderiv i Q) := by
  classical
  induction P using MvPolynomial.induction_on' with
  | add p q hp hq => rw [add_mul, add, add, hp, hq, mul_add]
  | monomial α b =>
    have e : ((α + Finsupp.single i 1).prod fun _ k => (k.factorial : R)) = (α.prod fun _ k => (k.factorial : R)) * (α i + 1) := by
      rw [← Finsupp.mul_prod_erase' _ i _ (by simp), ← Finsupp.mul_prod_erase' α i _ (by simp), Finsupp.erase_add,
        Finsupp.erase_single, add_zero]
      simp [Nat.factorial_succ]
      ring
    rw [C_mul_X_eq_monomial, monomial_mul_monomial, mono, mono, coeff_pderiv, e]
    ring

theorem pair_sum_left {κ : Type} (s : Finset κ) (P : κ → MvPolynomial σ R) (Q : MvPolynomial σ R) :
    pair2 (∑ j ∈ s, P j) Q = ∑ j ∈ s, pair2 (P j) Q :=
  map_sum (AddMonoidHom.mk' (pair2 · Q) fun a b => add a b Q) P s

theorem pair_sum_smul_right {κ : Type} (s : Finset κ) (P : MvPolynomial σ R) (a : κ → R) (Q : κ → MvPolynomial σ R) :
    pair2 P (∑ j ∈ s, C (a j) * Q j) = ∑ j ∈ s, a j * pair2 P (Q j) := by
  simp only [pair2, coeff_sum, coeff_C_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring

theorem pderiv_aeval5 [Fintype σ] (f : σ → MvPolynomial σ R) (i : σ) (Q : MvPolynomial σ R) :
    pderiv i (aeval f Q) = ∑ l, pderiv i (f l) * aeval f (pderiv l Q) := by
  classical
  induction Q using MvPolynomial.induction_on with
  | C a => simp
  | add p q hp hq => simp only [map_add, hp, hq, mul_add, Finset.sum_add_distrib]
  | mul_X p j hp =>
    simp only [map_mul, aeval_X, Derivation.leibniz, smul_eq_mul, hp, map_add, pderiv_X, mul_add, Finset.sum_add_distrib,
      Pi.single_apply, apply_ite (aeval f), map_zero, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq,
      Finset.mem_univ, ite_true, Finset.mul_sum]
    rw [mul_comm]
    exact congrArg _ (Finset.sum_congr rfl fun _ _ => by ring)

end ProjectiveVarieties2.K.ComplexSubstitutionBounds

namespace ProjectiveVarieties2.K
open ComplexSubstitutionBounds

theorem pair_adjoint_and_definite : FischerPairingLaws := by
  refine ⟨fun R σ _ _ M P => ?_, fun σ P h => ne_of_gt (Finset.sum_pos (fun α m => ?_) (support_nonempty.2 h))⟩
  · classical
    induction P using MvPolynomial.induction_on with
    | C a =>
      intro Q
      have : (constantCoeff : MvPolynomial σ R →+* R).comp (aeval fun i => ∑ j, C (M i j) * X j : _ →ₐ[R] _).toRingHom =
        constantCoeff := ringHom_ext (by simp) (by simp)
      rw [aeval_C, algebraMap_eq, C_apply, mono, mono]
      exact congrArg _ (RingHom.congr_fun this Q)
    | add p q hp hq => exact fun Q => by rw [map_add, add, add, hp, hq]
    | mul_X p i hp =>
      intro Q
      have d : ∀ l, pderiv i (∑ j, C (M l j) * X j : MvPolynomial σ R) = C (M l i) := fun l => by
        simp [pderiv_X, Pi.single_apply]
      have := pair_mul_C_mul_X p (aeval (fun i => ∑ j, C (M i j) * X j) Q) 1 i
      rw [C_1, one_mul, one_mul] at this
      simp only [this, pderiv_aeval5, d, pair_sum_smul_right, hp, map_mul, aeval_X, Finset.mul_sum, pair_sum_left, pair_mul_C_mul_X]
  · rw [mul_assoc]
    exact mul_pos (Finset.prod_pos fun _ _ => Nat.cast_pos.2 (Nat.factorial_pos _)) (mul_self_pos.2 (mem_support_iff.1 m))

end ProjectiveVarieties2.K
