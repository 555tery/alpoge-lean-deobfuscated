/- Reading edition
Shows that a zero of the resultant lifts over an algebraically closed extension to a
common zero when the first form is monic.
-/

module
public import P.Arithmetic.H.HomogeneousIdealEliminationStatements

@[expose] public section

noncomputable section

namespace ArithmeticCore.WeightedCopyFamily.HasJacobianPowerIdentity

open MvPolynomial

namespace ResultantCommonRootLifting

theorem eval_map_fin_succ_equiv {K L : Type} [Field K] [Field L] [Algebra K L] {q : ℕ}
    (f : MvPolynomial (Fin (q + 1)) K) (t : Fin q → L) (T : L) :
    ((finSuccEquiv K q f).map (aeval t).toRingHom).eval T = aeval (Fin.cons T t) f := by
  induction f using MvPolynomial.induction_on with
  | C a =>
    simp [finSuccEquiv_apply]
  | add p r hp hr => simp only [map_add, Polynomial.map_add, Polynomial.eval_add, hp, hr]
  | mul_X p i hp =>
    refine Fin.cases ?_ (fun j => ?_) i
    · simp only [map_mul, Polynomial.map_mul, Polynomial.eval_mul, hp, finSuccEquiv_X_zero, Polynomial.map_X,
        Polynomial.eval_X, aeval_X, Fin.cons_zero]
    · simp only [map_mul, Polynomial.map_mul, Polynomial.eval_mul, hp, finSuccEquiv_X_succ, Polynomial.map_C,
        Polynomial.eval_C, aeval_X, Fin.cons_succ]
      exact congrArg _ (aeval_X t j)

theorem nat_degree_fin_succ_equiv_le {K : Type} [Field K] {q m : ℕ} {f : MvPolynomial (Fin (q + 1)) K}
    (hf : f.IsHomogeneous m) : (finSuccEquiv K q f).natDegree ≤ m := by
  by_cases h0 : f = 0
  · simp [h0]
  rw [Polynomial.natDegree_le_iff_degree_le, degree_finSuccEquiv h0, ← hf.totalDegree h0]
  exact_mod_cast degreeOf_le_totalDegree f 0

theorem fin_succ_equiv_coeff_top_eq_one {K : Type} [Field K] {q m : ℕ} {f : MvPolynomial (Fin (q + 1)) K}
    (hf : f.IsHomogeneous m) (h1 : f.coeff (Finsupp.single 0 m) = 1) : (finSuccEquiv K q f).coeff m = 1 := by
  ext s
  rw [finSuccEquiv_coeff_coeff, coeff_one]
  by_cases hs : s = 0
  · subst hs
    simp [Finsupp.cons_zero_eq_single_zero, h1]
  · rw [ite_eq_right_iff.2 (fun h => absurd h.symm hs)]
    by_contra hNonzero
    have hw := hf hNonzero
    rw [show (Finsupp.weight (1 : Fin (q + 1) → ℕ)) = Finsupp.degree from Finsupp.degree_eq_weight_one.symm,
      Finsupp.degree_eq_sum, Fin.sum_univ_succ] at hw
    simp only [Finsupp.cons_zero, Finsupp.cons_succ] at hw
    have hpos : 0 < ∑ i, s i := by
      obtain ⟨i, hi⟩ : ∃ i, s i ≠ 0 := by
        by_contra imported_bound_spec
        exact hs (Finsupp.ext fun i => not_not.1 fun h => imported_bound_spec ⟨i, h⟩)
      exact lt_of_lt_of_le (Nat.pos_of_ne_zero hi) (Finset.single_le_sum (by simp) (Finset.mem_univ i))
    omega

end ResultantCommonRootLifting

open ResultantCommonRootLifting in
theorem exists_common_root_of_resultant_zero2 : ResultantCommonRootLifting := by
  intro K L _ _ _ _ q m f g hm hf hf1 hg t ht
  set φ : MvPolynomial (Fin q) K →+* L := (aeval t).toRingHom with hφ
  have hFAux2 : (finSuccEquiv K q f).Monic := by
    have hc := fin_succ_equiv_coeff_top_eq_one hf hf1
    have hd : (finSuccEquiv K q f).natDegree = m :=
      le_antisymm (nat_degree_fin_succ_equiv_le hf)
        (Polynomial.le_natDegree_of_ne_zero (by rw [hc]; exact one_ne_zero))
    rw [Polynomial.Monic, Polynomial.leadingCoeff, hd, hc]
  have hDiff : ((finSuccEquiv K q f).map φ).natDegree = m := by
    rw [hFAux2.natDegree_map]
    exact le_antisymm (nat_degree_fin_succ_equiv_le hf)
      (Polynomial.le_natDegree_of_ne_zero (by rw [fin_succ_equiv_coeff_top_eq_one hf hf1]; exact one_ne_zero))
  have hMapF : ((finSuccEquiv K q f).map φ).Monic := hFAux2.map φ
  have hG2 : ((finSuccEquiv K q g).map φ).natDegree ≤ m :=
    (Polynomial.natDegree_map_le).trans (nat_degree_fin_succ_equiv_le hg)
  have hres : ((finSuccEquiv K q f).map φ).resultant ((finSuccEquiv K q g).map φ)
      ((finSuccEquiv K q f).map φ).natDegree m = 0 := by
    rw [hDiff, Polynomial.resultant_map_map]
    exact ht
  rw [Polynomial.resultant_eq_prod_eval _ _ _ hG2 (IsAlgClosed.splits _), hMapF.leadingCoeff, one_pow,
    one_mul, Multiset.prod_eq_zero_iff, Multiset.mem_map] at hres
  obtain ⟨T, hT, hDegreeEstimate⟩ := hres
  refine ⟨T, ?_, ?_⟩
  · rw [← eval_map_fin_succ_equiv]
    exact ((Polynomial.mem_roots hMapF.ne_zero).1 hT)
  · rw [← eval_map_fin_succ_equiv]
    exact hDegreeEstimate

end ArithmeticCore.WeightedCopyFamily.HasJacobianPowerIdentity
