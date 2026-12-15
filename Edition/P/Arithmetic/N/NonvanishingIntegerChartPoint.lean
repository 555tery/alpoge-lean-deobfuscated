/- Reading edition
Proves a nonzero homogeneous ternary form in characteristic zero has a point (u,1,v) with
small natural coordinates where it does not vanish, via degree bounds after substitution.
-/

import P.Arithmetic.P.PlaneCurveShearChart

noncomputable section
namespace ArithmeticCore.ControlledApproximation.heights
open D Polynomial

variable {F : Type} [Field F]

private lemma eval_smul_of_is_homogeneous8 {N : ℕ} {G : MvPolynomial (Fin 3) F} (hH : G.IsHomogeneous N)
    (c : F) (s : Fin 3 → F) : MvPolynomial.eval (fun i => c * s i) G = c ^ N * MvPolynomial.eval s G := by
  rw [MvPolynomial.eval_eq, MvPolynomial.eval_eq, Finset.mul_sum]
  refine Finset.sum_congr rfl fun d hd => ?_
  rw [hH.degree_eq_sum_deg_support hd]
  simp only [mul_pow, Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum]
  ring

private lemma degree_of_bind_le_of_degree_of_le_one {N : ℕ} {G : MvPolynomial (Fin 3) F} (hH : G.IsHomogeneous N)
    (h : Fin 3 → MvPolynomial (Fin 2) F) (k : Fin 2) (hk : ∀ j, (h j).degreeOf k ≤ 1) :
    (MvPolynomial.bind₁ h G).degreeOf k ≤ N := by
  conv_lhs => rw [G.as_sum]
  rw [map_sum]
  refine (MvPolynomial.degreeOf_sum_le _ _ _).trans (Finset.sup_le fun d hd => ?_)
  rw [MvPolynomial.bind₁_monomial]
  refine (MvPolynomial.degreeOf_C_mul_le _ _ _).trans ((MvPolynomial.degreeOf_prod_le _ _ _).trans ?_)
  rw [hH.degree_eq_sum_deg_support hd]
  exact Finset.sum_le_sum fun j _ => (MvPolynomial.degreeOf_pow_le _ _ _).trans
    ((Nat.mul_le_mul_left _ (hk j)).trans (Nat.mul_one _).le)

theorem exists_bounded_nat_pair_eval_ne_zero [CharZero F] {N : ℕ} {G : MvPolynomial (Fin 3) F} (hH : G.IsHomogeneous N) (h0 : G ≠ 0) :
    ∃ u v : ℕ, u ≤ N ∧ v ≤ N ∧ MvPolynomial.eval ![(u : F), 1, (v : F)] G ≠ 0 := by
  classical
  by_contra hNonzero
  push Not at hNonzero
  apply h0
  obtain ⟨Q, hQ⟩ : ∃ Q : MvPolynomial (Fin 2) F,
      Q = MvPolynomial.bind₁ ![MvPolynomial.X 0, 1, MvPolynomial.X 1] G := ⟨_, rfl⟩
  have hQe : ∀ x : Fin 2 → F, MvPolynomial.eval x Q = MvPolynomial.eval ![x 0, 1, x 1] G := by
    intro x
    rw [hQ]
    change MvPolynomial.eval₂Hom (RingHom.id F) x (MvPolynomial.bind₁ _ G) = _
    rw [MvPolynomial.eval₂Hom_bind₁]
    change MvPolynomial.eval _ G = _
    refine congrArg (fun y => MvPolynomial.eval y G) ?_
    funext i
    fin_cases i <;> simp
  have hQZero : Q = 0 := by
    apply MvPolynomial.eq_zero_of_eval_zero_at_prod_finset Q
      (fun _ => (Finset.range (N + 1)).image (Nat.cast : ℕ → F))
    · intro k
      rw [Finset.card_image_of_injective _ Nat.cast_injective, Finset.card_range, hQ]
      refine Nat.lt_succ_of_le (degree_of_bind_le_of_degree_of_le_one hH _ k fun j => ?_)
      refine (MvPolynomial.degreeOf_le_totalDegree _ _).trans ?_
      fin_cases j <;> simp [MvPolynomial.totalDegree_X]
    · intro x hx
      obtain ⟨u, hu, hxu⟩ := Finset.mem_image.mp (hx 0)
      obtain ⟨v, hWitness, hxv⟩ := Finset.mem_image.mp (hx 1)
      rw [hQe, ← hxu, ← hxv]
      exact hNonzero u v (Nat.lt_succ_iff.mp (Finset.mem_range.mp hu)) (Nat.lt_succ_iff.mp (Finset.mem_range.mp hWitness))
  have hG : ∀ r : Fin 3 → F, r 1 ≠ 0 → MvPolynomial.eval r G = 0 := by
    intro r hr
    have hr' : r = fun i => r 1 * (![r 0 / r 1, 1, r 2 / r 1] : Fin 3 → F) i := by
      funext i
      fin_cases i <;> simp <;> field_simp
    have hWitness := hQe ![r 0 / r 1, r 2 / r 1]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one] at hWitness
    rw [hr', eval_smul_of_is_homogeneous8 hH, ← hWitness, hQZero, map_zero, mul_zero]
  have : Infinite F := Infinite.of_injective (Nat.cast : ℕ → F) Nat.cast_injective
  have hXMulGZero : MvPolynomial.X 1 * G = 0 := by
    apply MvPolynomial.funext
    intro r
    by_cases hr : r 1 = 0
    · simp [hr]
    · simp [hG r hr]
  exact (mul_eq_zero.mp hXMulGZero).resolve_left (MvPolynomial.X_ne_zero 1)

end ArithmeticCore.ControlledApproximation.heights
