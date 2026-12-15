/- Reading edition
Uses a polynomial Bézout identity and degree bounds to place the renamed resultant of two
positive equal-degree homogeneous forms in their generated ideal.
-/

module
public import P.Arithmetic.H.HomogeneousIdealEliminationStatements

@[expose] public section

noncomputable section

namespace ArithmeticCore.WeightedCopyFamily.HasJacobianPowerIdentity

open MvPolynomial

namespace ResultantIdealMembership

theorem fin_succ_equiv_rename_succ8 {K : Type} [Field K] {q : ℕ} (r : MvPolynomial (Fin q) K) :
    finSuccEquiv K q (rename Fin.succ r) = Polynomial.C r := by
  induction r using MvPolynomial.induction_on with
  | C a =>
    rw [rename_C, ← algebraMap_eq, AlgEquiv.commutes]
    rfl
  | add p r hp hr => simp [hp, hr]
  | mul_X p i hp => simp [hp, finSuccEquiv_X_succ]

theorem nat_degree_fin_succ_equiv_le2 {K : Type} [Field K] {q m : ℕ} {f : MvPolynomial (Fin (q + 1)) K}
    (hf : f.IsHomogeneous m) : (finSuccEquiv K q f).natDegree ≤ m := by
  rw [natDegree_finSuccEquiv]
  exact (degreeOf_le_totalDegree f 0).trans hf.totalDegree_le

end ResultantIdealMembership

open ResultantIdealMembership in
theorem renamed_resultant_mem_span : ResultantIdealMembership := by
  intro K _ q m f g hm hf hg
  obtain ⟨a, b, -, -, hab⟩ := Polynomial.exists_mul_add_mul_eq_C_resultant (finSuccEquiv K q f)
    (finSuccEquiv K q g) (nat_degree_fin_succ_equiv_le2 hf) (nat_degree_fin_succ_equiv_le2 hg) (Or.inl hm.ne')
  have key : f * (finSuccEquiv K q).symm a + g * (finSuccEquiv K q).symm b = rename Fin.succ (firstVariableResultant m f g) := by
    apply (finSuccEquiv K q).injective
    rw [fin_succ_equiv_rename_succ8, map_add, map_mul, map_mul, AlgEquiv.apply_symm_apply,
      AlgEquiv.apply_symm_apply, hab]
    rfl
  rw [← key]
  exact Ideal.add_mem _ (Ideal.mul_mem_right _ _ (Ideal.subset_span (by simp)))
    (Ideal.mul_mem_right _ _ (Ideal.subset_span (by simp)))

end ArithmeticCore.WeightedCopyFamily.HasJacobianPowerIdentity
