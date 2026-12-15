/- Reading edition
Proves composition, identity, homogeneity and evaluation formulas for matrix substitutions
and recovers pure-power coefficients by evaluating homogeneous forms at coordinate
vectors.
-/

module
public import P.Arithmetic.H.HomogeneousIdealEliminationStatements

@[expose] public section

noncomputable section

namespace ArithmeticCore.WeightedCopyFamily.HasJacobianPowerIdentity

open MvPolynomial

namespace LinearSubstitutionProperties

variable {K : Type} [Field K] {n : ℕ}

theorem linear_subst_row_form (A B : Matrix (Fin n) (Fin n) K) (i : Fin n) :
    linearSubstitution3 B (∑ j, C (A i j) * X j) = ∑ k, C ((A * B) i k) * X k := by
  simp only [linearSubstitution3, map_sum, map_mul, aeval_C, aeval_X, algebraMap_eq, Matrix.mul_apply, Finset.mul_sum,
    Finset.sum_mul, map_sum, mul_assoc]
  exact Finset.sum_comm

theorem linear_subst_comp2 (A B : Matrix (Fin n) (Fin n) K) (f : MvPolynomial (Fin n) K) :
    linearSubstitution3 B (linearSubstitution3 A f) = linearSubstitution3 (A * B) f := by
  change (linearSubstitution3 B).comp (aeval fun i => ∑ j, C (A i j) * X j) f = _
  rw [comp_aeval]
  simp only [linear_subst_row_form]
  rfl

theorem linear_subst_one (f : MvPolynomial (Fin n) K) : linearSubstitution3 1 f = f := by
  have h : (fun i : Fin n => ∑ j, C ((1 : Matrix (Fin n) (Fin n) K) i j) * X j) = X := by
    funext i
    simp [Matrix.one_apply, apply_ite C, ite_mul]
  change aeval _ f = f
  rw [h, aeval_X_left_apply]

theorem linear_subst_is_homogeneous (A : Matrix (Fin n) (Fin n) K) {f : MvPolynomial (Fin n) K} {m : ℕ}
    (hf : f.IsHomogeneous m) : (linearSubstitution3 A f).IsHomogeneous m := by
  have h := hf.aeval (fun i => ∑ j, C (A i j) * X j)
    (fun i => IsHomogeneous.sum _ _ _ fun j _ => isHomogeneous_C_mul_X _ _)
  rwa [one_mul] at h

theorem aeval_linear_subst (A : Matrix (Fin n) (Fin n) K) (f : MvPolynomial (Fin n) K) (L : Type) [Field L]
    [Algebra K L] (t : Fin n → L) :
    aeval t (linearSubstitution3 A f) = aeval (fun i => ∑ j, algebraMap K L (A i j) * t j) f := by
  rw [linearSubstitution3, comp_aeval_apply]
  simp [map_sum, aeval_X]

theorem eval_single_eq_pure_power_coeff {h : MvPolynomial (Fin n) K} {m : ℕ} (hh : h.IsHomogeneous m) (i : Fin n) :
    eval (Pi.single i 1) h = h.coeff (Finsupp.single i m) := by
  rw [eval_eq']
  have hProdBound : ∀ d : Fin n →₀ ℕ, ∏ j, (Pi.single i (1 : K) : Fin n → K) j ^ d j =
      if ∀ j, j ≠ i → d j = 0 then 1 else 0 := by
    intro d
    split_ifs with hd
    · refine Finset.prod_eq_one fun j _ => ?_
      by_cases hj : j = i
      · subst hj; simp
      · simp [hd j hj]
    · obtain ⟨j, hj⟩ := not_forall.mp hd
      obtain ⟨hj, hdj⟩ := Classical.not_imp.mp hj
      exact Finset.prod_eq_zero (Finset.mem_univ j) (by simp [hj, hdj])
  simp only [hProdBound, mul_ite, mul_one, mul_zero]
  rw [Finset.sum_eq_single (Finsupp.single i m)]
  · refine ite_eq_left_iff.mpr fun hn => absurd ?_ hn
    intro j hj
    simp [Ne.symm hj]
  · intro d hd hNonzero
    refine ite_eq_right_iff.mpr fun imported_bound_spec => (hNonzero ?_).elim
    have hdi : d = Finsupp.single i (d i) := by
      ext j
      by_cases hj : j = i
      · subst hj; simp
      · simp [Ne.symm hj, imported_bound_spec j hj]
    have hdeg := hh (mem_support_iff.mp hd)
    rw [hdi, Finsupp.weight_single] at hdeg
    simp only [smul_eq_mul, Pi.one_apply, mul_one] at hdeg
    rw [hdi, hdeg]
  · intro hm
    rw [notMem_support_iff.mp hm, ite_self]

end LinearSubstitutionProperties

open LinearSubstitutionProperties in
theorem linear_substitution_properties : LinearSubstitutionProperties := by
  intro K _ n A B f
  refine ⟨linear_subst_comp2 A B f, linear_subst_one f, fun m hf => linear_subst_is_homogeneous A hf,
    fun L _ _ t => aeval_linear_subst A f L t, fun m h hf => ?_⟩
  have he := aeval_linear_subst A f K (Pi.single ⟨0, h⟩ 1)
  rw [← eval_single_eq_pure_power_coeff (linear_subst_is_homogeneous A hf), ← coe_aeval_eq_eval, ← coe_aeval_eq_eval]
  simpa [Pi.single_apply] using he

end ArithmeticCore.WeightedCopyFamily.HasJacobianPowerIdentity
