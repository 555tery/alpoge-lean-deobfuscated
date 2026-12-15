/- Reading edition
Applies the polynomial chain rule and the adjugate matrix identity to prove δ(u) • d(f) =
δ(f) • d(u) for a dualising derivation δ.
-/

import P.Curves.W.WeightedCopyIngredientChain

noncomputable section

namespace ArithmeticCore.SmoothCurveData.WeightedCopyFamily




namespace dualising_derivation_cross_mul

open MvPolynomial

theorem derivation_aeval_chain_rule2 {A B M ι : Type} [CommRing A] [CommRing B] [Algebra A B] [AddCommGroup M]
    [Module A M] [Module B M] [IsScalarTower A B M] [Fintype ι] [DecidableEq ι]
    (d : Derivation A B M) (x : ι → B) (p : MvPolynomial ι A) :
    d (aeval x p) = ∑ j, aeval x (pderiv j p) • d (x j) := by
  induction p using MvPolynomial.induction_on with
  | C a => simp
  | add p q hp hq => simp [hp, hq, add_smul, Finset.sum_add_distrib]
  | mul_X p i hp =>
    simp only [map_mul, aeval_X, Derivation.leibniz, hp, pderiv_X, smul_eq_mul, map_add,
      add_smul, mul_smul, Finset.sum_add_distrib, Finset.smul_sum]
    simp [Pi.single_apply]

variable {A B : Type} [CommRing A] [CommRing B] [Algebra A B] {n : ℕ}
  (P : Algebra.Presentation A B (Fin (n + 1)) (Fin n))

def augmentedJacobian3 (q : MvPolynomial (Fin (n + 1)) A) : Matrix (Fin (n + 1)) (Fin (n + 1)) B :=
  (Matrix.of fun i j => pderiv j (Fin.cons (α := fun _ => _) q P.relation i)).map (aeval P.val)

theorem aeval_jacobianDet_eq_constraint_det (q : MvPolynomial (Fin (n + 1)) A) :
    aeval P.val (jacobianDet2 P.relation q) = (augmentedJacobian3 P q).det := by
  rw [jacobianDet2]
  exact RingHom.map_det (aeval (R := A) P.val).toRingHom _

theorem update_first_row_independent (p q : MvPolynomial (Fin (n + 1)) A) (v : Fin (n + 1) → B) :
    (augmentedJacobian3 P p).updateRow 0 v = (augmentedJacobian3 P q).updateRow 0 v := by
  ext i j
  refine Fin.cases ?_ (fun k => ?_) i <;> simp [Matrix.updateRow_apply, augmentedJacobian3]

theorem adjugate_first_column_independent (p q : MvPolynomial (Fin (n + 1)) A) (k : Fin (n + 1)) :
    (augmentedJacobian3 P p).adjugate k 0 = (augmentedJacobian3 P q).adjugate k 0 := by
  rw [Matrix.adjugate_apply, Matrix.adjugate_apply, update_first_row_independent]

variable {M : Type} [AddCommGroup M] [Module A M] [Module B M] [IsScalarTower A B M]

theorem row (d : Derivation A B M) (p : MvPolynomial (Fin (n + 1)) A) (i : Fin (n + 1)) :
    ∑ k, augmentedJacobian3 P p i k • d (P.val k) = if i = 0 then d (aeval P.val p) else 0 := by
  refine Fin.cases ?_ (fun i => ?_) i
  · simp only [augmentedJacobian3, Matrix.map_apply, Matrix.of_apply, Fin.cons_zero, ite_true]
    rw [derivation_aeval_chain_rule2]
  · simp only [augmentedJacobian3, Matrix.map_apply, Matrix.of_apply, Fin.cons_succ, Fin.succ_ne_zero,
      ite_false]
    rw [← derivation_aeval_chain_rule2, P.aeval_val_relation, map_zero]

theorem det_smul_derivation_eq_adjugate_smul (d : Derivation A B M) (p : MvPolynomial (Fin (n + 1)) A) (j : Fin (n + 1)) :
    (augmentedJacobian3 P p).det • d (P.val j) = (augmentedJacobian3 P p).adjugate j 0 • d (aeval P.val p) := by
  have h : ∀ k, ((augmentedJacobian3 P p).adjugate * augmentedJacobian3 P p) j k = ((augmentedJacobian3 P p).det • (1 : Matrix _ _ B)) j k := by
    intro k
    rw [Matrix.adjugate_mul]
  calc (augmentedJacobian3 P p).det • d (P.val j)
      = ∑ k, ((augmentedJacobian3 P p).det • (1 : Matrix _ _ B)) j k • d (P.val k) := by
        simp [Matrix.one_apply]
    _ = ∑ k, ∑ i, ((augmentedJacobian3 P p).adjugate j i * augmentedJacobian3 P p i k) • d (P.val k) := by
        simp only [← h, Matrix.mul_apply, Finset.sum_smul]
    _ = ∑ i, (augmentedJacobian3 P p).adjugate j i • ∑ k, augmentedJacobian3 P p i k • d (P.val k) := by
        rw [Finset.sum_comm]
        simp [Finset.smul_sum, mul_smul]
    _ = _ := by simp [row]

end dualising_derivation_cross_mul

theorem dualising_derivation_identity : DualisingDerivationIdentityOfGeometry := by
  intro _ A B _ _ _ δ ⟨n, P, hP⟩ M _ _ _ _ d u f
  classical
  obtain ⟨p, rfl⟩ := P.aeval_val_surjective u
  obtain ⟨q, rfl⟩ := P.aeval_val_surjective f
  rw [hP, hP, dualising_derivation_cross_mul.aeval_jacobianDet_eq_constraint_det, dualising_derivation_cross_mul.aeval_jacobianDet_eq_constraint_det, dualising_derivation_cross_mul.derivation_aeval_chain_rule2 d P.val q, Finset.smul_sum,
    Matrix.det_eq_sum_mul_adjugate_row (dualising_derivation_cross_mul.augmentedJacobian3 P q) 0, Finset.sum_smul]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [smul_comm, dualising_derivation_cross_mul.det_smul_derivation_eq_adjugate_smul, dualising_derivation_cross_mul.adjugate_first_column_independent P q p, ← mul_smul]
  simp [dualising_derivation_cross_mul.augmentedJacobian3]

end ArithmeticCore.SmoothCurveData.WeightedCopyFamily
