/- Reading edition
Constructs a finite array of Taylor coefficients whose vanishing forces divisibility by a
prescribed power of a translated variable for polynomials of bounded total degree.
-/

import P.Hyperbolicity.P.ProjectiveHyperbolicityAndValuativeForms

open MvPolynomial Polynomial

namespace ArithmeticCore.Hyperbolic2.TraceSectionBounds

variable {k : Type} [Field k] {m : ℕ}

theorem fin_succ_equiv_X_zero_sub_C (a : k) :
    MvPolynomial.finSuccEquiv k m (MvPolynomial.X 0 - MvPolynomial.C a) =
      Polynomial.X - Polynomial.C (MvPolynomial.C a) := by
  simp [MvPolynomial.finSuccEquiv_apply]

theorem prime_X_zero_sub_C (a : k) :
    Prime (MvPolynomial.X 0 - MvPolynomial.C a : MvPolynomial (Fin (m + 1)) k) := by
  rw [← MulEquiv.prime_iff (MvPolynomial.finSuccEquiv k m), fin_succ_equiv_X_zero_sub_C]
  exact Polynomial.prime_X_sub_C _

theorem total_degree_X_zero_sub_C (a : k) :
    (MvPolynomial.X 0 - MvPolynomial.C a : MvPolynomial (Fin (m + 1)) k).totalDegree = 1 := by
  apply le_antisymm
  · calc _ ≤ (MvPolynomial.X 0 : MvPolynomial (Fin (m + 1)) k).totalDegree :=
          MvPolynomial.totalDegree_sub_C_le _ _
      _ = 1 := MvPolynomial.totalDegree_X _
  · have hmem : Finsupp.single (0 : Fin (m + 1)) 1 ∈
        (MvPolynomial.X 0 - MvPolynomial.C a : MvPolynomial (Fin (m + 1)) k).support := by
      rw [MvPolynomial.mem_support_iff, MvPolynomial.coeff_sub, MvPolynomial.coeff_X,
        MvPolynomial.coeff_C]
      have h0 : (0 : Fin (m + 1) →₀ ℕ) ≠ Finsupp.single 0 1 :=
        (Finsupp.single_ne_zero.mpr one_ne_zero).symm
      simp [h0]
    simpa using MvPolynomial.le_totalDegree hmem

theorem exists_X_zero_sub_C_not_dvd [Infinite k] {q : MvPolynomial (Fin (m + 1)) k} (hq : q ≠ 0) :
    ∃ a : k, ¬ (MvPolynomial.X 0 - MvPolynomial.C a) ∣ q := by
  classical
  have hP0 : MvPolynomial.finSuccEquiv k m q ≠ 0 := by simpa using hq
  obtain ⟨a, ha⟩ := Infinite.exists_notMem_finset
    ((MvPolynomial.finSuccEquiv k m q).roots.toFinset.preimage MvPolynomial.C
      (MvPolynomial.C_injective _ _).injOn)
  refine ⟨a, fun hdvd => ha ?_⟩
  have h1 := map_dvd (MvPolynomial.finSuccEquiv k m) hdvd
  rw [fin_succ_equiv_X_zero_sub_C, Polynomial.dvd_iff_isRoot] at h1
  rw [Finset.mem_preimage, Multiset.mem_toFinset, Polynomial.mem_roots hP0]
  exact h1

noncomputable def truncatedTaylorCoeffMap (a : k) (i D : ℕ) :
    MvPolynomial (Fin (m + 1)) k →ₗ[k] (Fin i × (Fin m → Fin (D + 1)) → k) :=
  LinearMap.pi fun e =>
    (MvPolynomial.lcoeff k (Finsupp.equivFunOnFinite.symm fun t => (e.2 t : ℕ))) ∘ₗ
      ((Polynomial.lcoeff (MvPolynomial (Fin m) k) e.1).restrictScalars k) ∘ₗ
        ((Polynomial.taylor (MvPolynomial.C a)).restrictScalars k) ∘ₗ
          (MvPolynomial.finSuccEquiv k m).toLinearMap

theorem taylor_coeff_total_degree_le (a : k) (p : MvPolynomial (Fin (m + 1)) k) (d : ℕ) :
    ((Polynomial.taylor (MvPolynomial.C a) (MvPolynomial.finSuccEquiv k m p)).coeff d).totalDegree ≤
      p.totalDegree := by
  rw [Polynomial.taylor_coeff, Polynomial.eval_eq_sum_range]
  refine (MvPolynomial.totalDegree_finsetSum _ _).trans (Finset.sup_le fun n _ => ?_)
  rw [Polynomial.hasseDeriv_coeff, ← map_pow,
    ← map_natCast (MvPolynomial.C : k →+* MvPolynomial (Fin m) k)]
  refine (MvPolynomial.totalDegree_mul _ _).trans ?_
  rw [MvPolynomial.totalDegree_C, add_zero]
  refine (MvPolynomial.totalDegree_mul _ _).trans ?_
  rw [MvPolynomial.totalDegree_C, zero_add]
  by_cases h : (MvPolynomial.finSuccEquiv k m p).coeff (n + d) = 0
  · rw [h, MvPolynomial.totalDegree_zero]
    exact Nat.zero_le _
  · have := MvPolynomial.totalDegree_coeff_finSuccEquiv_add_le p (n + d) h
    omega

theorem pow_dvd_of_bounded_coeff_array_zero {a : k} {i D : ℕ} {p : MvPolynomial (Fin (m + 1)) k}
    (hp : p.totalDegree ≤ D) (h : truncatedTaylorCoeffMap a i D p = 0) :
    (MvPolynomial.X 0 - MvPolynomial.C a) ^ i ∣ p := by
  classical
  have hX : (Polynomial.X : Polynomial (MvPolynomial (Fin m) k)) ^ i ∣
      Polynomial.taylor (MvPolynomial.C a) (MvPolynomial.finSuccEquiv k m p) := by
    rw [Polynomial.X_pow_dvd_iff]
    intro d hd
    rw [MvPolynomial.eq_zero_iff]
    intro s
    by_cases hs : ∀ t, s t ≤ D
    · have := congr_fun h (⟨d, hd⟩, fun t => ⟨s t, Nat.lt_succ_of_le (hs t)⟩)
      simpa [truncatedTaylorCoeffMap] using this
    · push Not at hs
      obtain ⟨t, ht⟩ := hs
      apply MvPolynomial.coeff_eq_zero_of_totalDegree_lt
      have hTMemSupport : t ∈ s.support := by
        rw [Finsupp.mem_support_iff]
        omega
      calc _ ≤ p.totalDegree := taylor_coeff_total_degree_le a p d
        _ ≤ D := hp
        _ < s t := ht
        _ ≤ ∑ j ∈ s.support, s j :=
          Finset.single_le_sum (f := fun j => s j) (fun _ _ => Nat.zero_le _) hTMemSupport
  obtain ⟨R, hR⟩ := hX
  have hP : MvPolynomial.finSuccEquiv k m p = Polynomial.taylor (-MvPolynomial.C a)
      (Polynomial.taylor (MvPolynomial.C a) (MvPolynomial.finSuccEquiv k m p)) := by
    rw [Polynomial.taylor_taylor, neg_add_cancel, Polynomial.taylor_zero]
  have h2 : (Polynomial.X - Polynomial.C (MvPolynomial.C a)) ^ i ∣
      MvPolynomial.finSuccEquiv k m p := by
    rw [hP, hR, Polynomial.taylor_mul, Polynomial.taylor_pow, Polynomial.taylor_X,
      Polynomial.C_neg, ← sub_eq_add_neg]
    exact dvd_mul_right _ _
  have h3 := map_dvd (MvPolynomial.finSuccEquiv k m).symm h2
  rw [AlgEquiv.symm_apply_apply, map_pow, ← fin_succ_equiv_X_zero_sub_C,
    AlgEquiv.symm_apply_apply] at h3
  exact h3

end ArithmeticCore.Hyperbolic2.TraceSectionBounds
