/- Reading edition
Uses Newton identities to construct integer polynomials representing power sums of root
derivative products and bounds their total degrees and absolute coefficient sums.
-/

import P.ExplicitBounds.O.OrderedProjectiveEstimateStages

section

noncomputable section
namespace ArithBounds.ProjectiveEstimates.OrderedLevels
open Polynomial

section norm
variable {σ : Type}

private def coeffNorm4 (P : MvPolynomial σ ℤ) : ℕ := ∑ a ∈ P.support, (P.coeff a).natAbs

private theorem coeffAbsSum_add_le2 (P Q : MvPolynomial σ ℤ) :
    coeffNorm4 (P + Q) ≤ coeffNorm4 P + coeffNorm4 Q := by
  classical
  have hP : coeffNorm4 P = ∑ a ∈ P.support ∪ Q.support, (P.coeff a).natAbs :=
    Finset.sum_subset Finset.subset_union_left fun a _ ha => by
      simp [MvPolynomial.notMem_support_iff.mp ha]
  have hQ : coeffNorm4 Q = ∑ a ∈ P.support ∪ Q.support, (Q.coeff a).natAbs :=
    Finset.sum_subset Finset.subset_union_right fun a _ ha => by
      simp [MvPolynomial.notMem_support_iff.mp ha]
  calc coeffNorm4 (P + Q) = ∑ a ∈ P.support ∪ Q.support, ((P + Q).coeff a).natAbs :=
        Finset.sum_subset MvPolynomial.support_add fun a _ ha => by
          rw [MvPolynomial.notMem_support_iff.mp ha, Int.natAbs_zero]
    _ ≤ ∑ a ∈ P.support ∪ Q.support, ((P.coeff a).natAbs + (Q.coeff a).natAbs) :=
        Finset.sum_le_sum fun a _ => by simpa using Int.natAbs_add_le (P.coeff a) (Q.coeff a)
    _ = coeffNorm4 P + coeffNorm4 Q := by rw [Finset.sum_add_distrib, hP, hQ]

private theorem coeff_norm_sum_le4 {ι : Type} (s : Finset ι) (f : ι → MvPolynomial σ ℤ) :
    coeffNorm4 (∑ i ∈ s, f i) ≤ ∑ i ∈ s, coeffNorm4 (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [coeffNorm4]
  | insert i s hi ih =>
    rw [Finset.sum_insert hi, Finset.sum_insert hi]
    exact (coeffAbsSum_add_le2 _ _).trans (Nat.add_le_add_left ih _)

private theorem coeff_norm_monomial3 (d : σ →₀ ℕ) (r : ℤ) :
    coeffNorm4 (MvPolynomial.monomial d r) = r.natAbs := by
  classical
  by_cases h : r = 0 <;> simp [coeffNorm4, MvPolynomial.support_monomial, h]

private theorem coeffAbsSum_C (r : ℤ) :
    coeffNorm4 (MvPolynomial.C r : MvPolynomial σ ℤ) = r.natAbs := by
  rw [MvPolynomial.C_apply, coeff_norm_monomial3]

private theorem coeff_norm_one : coeffNorm4 (1 : MvPolynomial σ ℤ) = 1 := by
  rw [← MvPolynomial.C_1, coeffAbsSum_C]
  rfl

private theorem coeffAbsSum_natCast (n : ℕ) : coeffNorm4 (n : MvPolynomial σ ℤ) = n := by
  rw [← map_natCast (MvPolynomial.C : ℤ →+* MvPolynomial σ ℤ), coeffAbsSum_C, Int.natAbs_natCast]

private theorem coeff_norm_neg2 (P : MvPolynomial σ ℤ) : coeffNorm4 (-P) = coeffNorm4 P := by
  simp [coeffNorm4, MvPolynomial.support_neg]

private theorem coeffAbsSum_mul_le2 (P Q : MvPolynomial σ ℤ) :
    coeffNorm4 (P * Q) ≤ coeffNorm4 P * coeffNorm4 Q := by
  have h : P * Q = ∑ a ∈ P.support, ∑ b ∈ Q.support,
      MvPolynomial.monomial (a + b) (P.coeff a * Q.coeff b) := by
    conv_lhs => rw [P.as_sum, Q.as_sum]
    rw [Finset.sum_mul_sum]
    simp_rw [MvPolynomial.monomial_mul_monomial]
  rw [h]
  refine (coeff_norm_sum_le4 _ _).trans ?_
  refine (Finset.sum_le_sum fun a _ => coeff_norm_sum_le4 _ _).trans_eq ?_
  simp only [coeff_norm_monomial3, Int.natAbs_mul]
  rw [coeffNorm4, coeffNorm4, Finset.sum_mul_sum]

private theorem coeff_norm_prod_le {ι : Type} (s : Finset ι) (f : ι → MvPolynomial σ ℤ) :
    coeffNorm4 (∏ i ∈ s, f i) ≤ ∏ i ∈ s, coeffNorm4 (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => rw [Finset.prod_empty, Finset.prod_empty, coeff_norm_one]
  | insert i s hi ih =>
    rw [Finset.prod_insert hi, Finset.prod_insert hi]
    exact (coeffAbsSum_mul_le2 _ _).trans (Nat.mul_le_mul_left _ ih)

end norm

section GridParams
variable (N : ℕ)

private def universalMonicCoeff (j : ℕ) : MvPolynomial (Fin N) ℤ :=
  if h : j < N then MvPolynomial.X ⟨j, h⟩ else if j = N then 1 else 0

private def reversedMonicCoeff (j : ℕ) : MvPolynomial (Fin N) ℤ := if j ≤ N then universalMonicCoeff N (N - j) else 0

private def newtonPowerSum : ℕ → MvPolynomial (Fin N) ℤ
  | 0 => N
  | m + 1 => -((m + 1 : ℕ) : MvPolynomial (Fin N) ℤ) * reversedMonicCoeff N (m + 1) -
      ∑ i ∈ Finset.range m, reversedMonicCoeff N (i + 1) * newtonPowerSum (m - i)

private def rootDerivativePowerSumPoly (E : ℕ) : MvPolynomial (Fin N) ℤ :=
  ∑ f : Fin E → Fin (N + 1),
    (∏ t, (((f t : ℕ) + 1 : ℕ) : MvPolynomial (Fin N) ℤ) * universalMonicCoeff N (f t + 1)) *
      newtonPowerSum N (∑ t, ((f t : ℕ) + 1))

end GridParams

section evaluation
variable {S : Type} [CommRing S] {N : ℕ} (ε : Fin N → S)

private theorem coeff_prod_X_sub_C_eq_esymm {k : ℕ} (hk : k ≤ N) :
    (∏ i, (X - C (ε i))).coeff k =
      (-1) ^ (N - k) * (Finset.univ.val.map ε).esymm (N - k) := by
  have h : ∏ i, (X - C (ε i)) = ((Finset.univ.val.map ε).map fun t => X - C t).prod := by
    rw [Multiset.map_map]
    rfl
  rw [h, Multiset.prod_X_sub_C_coeff _ (by simpa using hk)]
  simp

private theorem natDegree_prod_X_sub_C_le : (∏ i, (X - C (ε i))).natDegree ≤ N :=
  (natDegree_prod_le _ _).trans <|
    (Finset.sum_le_sum fun i _ => natDegree_X_sub_C_le (ε i)).trans (by simp)

private theorem aeval_universal_monic_coeff (j : ℕ) :
    MvPolynomial.aeval (fun l : Fin N => (∏ i, (X - C (ε i))).coeff l) (universalMonicCoeff N j) =
      (∏ i, (X - C (ε i))).coeff j := by
  unfold universalMonicCoeff
  split_ifs with h h'
  · simp
  · subst h'
    rw [coeff_prod_X_sub_C_eq_esymm ε le_rfl]
    simp
  · rw [map_zero, coeff_eq_zero_of_natDegree_lt
      ((natDegree_prod_X_sub_C_le ε).trans_lt (by omega))]

private theorem esymm_eq_zero_of_card_lt {j : ℕ} (hj : N < j) : (Finset.univ.val.map ε).esymm j = 0 := by
  rw [Multiset.esymm, Multiset.powersetCard_eq_empty _ (by simpa using hj)]
  simp

private theorem aeval_reversed_monic_coeff (j : ℕ) :
    MvPolynomial.aeval (fun l : Fin N => (∏ i, (X - C (ε i))).coeff l) (reversedMonicCoeff N j) =
      (-1) ^ j * (Finset.univ.val.map ε).esymm j := by
  unfold reversedMonicCoeff
  split_ifs with h
  · rw [aeval_universal_monic_coeff, coeff_prod_X_sub_C_eq_esymm ε (Nat.sub_le N j), Nat.sub_sub_self h]
  · rw [map_zero, esymm_eq_zero_of_card_lt ε (by omega), mul_zero]

private theorem sum_interior_antidiagonal_eq_range {M : Type} [AddCommMonoid M] (m : ℕ) (F : ℕ × ℕ → M) :
    ∑ a ∈ Finset.HasAntidiagonal.antidiagonal (m + 1) with a.1 ∈ Set.Ioo 0 (m + 1), F a =
      ∑ i ∈ Finset.range m, F (i + 1, m - i) := by
  rw [Finset.sum_filter, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk, Finset.sum_range_succ,
    Finset.sum_range_succ']
  simp only [Set.mem_Ioo, lt_self_iff_false, false_and, and_false, ite_false, add_zero]
  refine Finset.sum_congr rfl fun i hi => ?_
  simp [Finset.mem_range.mp hi]

private theorem newton_power_sum_recurrence (m : ℕ) :
    ∑ i, ε i ^ (m + 1) =
      -((m + 1 : ℕ) : S) * ((-1) ^ (m + 1) * (Finset.univ.val.map ε).esymm (m + 1)) -
        ∑ i ∈ Finset.range m,
          (-1) ^ (i + 1) * (Finset.univ.val.map ε).esymm (i + 1) * ∑ l, ε l ^ (m - i) := by
  have h := congrArg (MvPolynomial.aeval ε)
    (MvPolynomial.psum_eq_mul_esymm_sub_sum (Fin N) ℤ (m + 1) m.succ_pos)
  rw [sum_interior_antidiagonal_eq_range] at h
  simp only [MvPolynomial.psum, map_sub, map_mul, map_sum, map_pow, map_neg, map_one, map_natCast,
    MvPolynomial.aeval_X, MvPolynomial.aeval_esymm_eq_multiset_esymm] at h
  rw [h]
  ring

private theorem aeval_newton_power_sum (k : ℕ) :
    MvPolynomial.aeval (fun l : Fin N => (∏ i, (X - C (ε i))).coeff l) (newtonPowerSum N k) =
      ∑ i, ε i ^ k := by
  induction k using Nat.strong_induction_on with
  | _ k ih =>
    cases k with
    | zero => simp [newtonPowerSum]
    | succ m =>
      rw [newtonPowerSum, newton_power_sum_recurrence ε m]
      simp only [map_sub, map_mul, map_neg, map_natCast, map_sum, aeval_reversed_monic_coeff]
      congr 1
      refine Finset.sum_congr rfl fun i hi => ?_
      rw [ih (m - i) (by omega)]

private theorem root_mul_derivative_eq_sum_coeff (j : Fin N) :
    WittChartReduction.rootDerivativeProduct ε j = ∑ n : Fin (N + 1), (((n : ℕ) + 1 : ℕ) : S) *
      (∏ i, (X - C (ε i))).coeff ((n : ℕ) + 1) * ε j ^ ((n : ℕ) + 1) := by
  have hd : (derivative (∏ i, (X - C (ε i)))).natDegree < N + 1 :=
    (natDegree_derivative_le _).trans_lt (by have := natDegree_prod_X_sub_C_le ε; omega)
  rw [WittChartReduction.rootDerivativeProduct, eval_eq_sum_range' hd, Finset.sum_mul, ← Fin.sum_univ_eq_sum_range]
  refine Finset.sum_congr rfl fun n _ => ?_
  rw [coeff_derivative]
  push_cast
  ring

private theorem represents_root_derivative_power_sum (E : ℕ) : WittChartReduction.RepresentsRootDerivativePowerSum E
    (rootDerivativePowerSumPoly N
    E) := by
  intro S _ ε
  simp only [rootDerivativePowerSumPoly, map_sum, map_mul, map_prod, map_natCast, aeval_universal_monic_coeff,
    aeval_newton_power_sum, root_mul_derivative_eq_sum_coeff, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [← Fin.prod_const E, Fintype.prod_sum]
  refine Finset.sum_congr rfl fun f _ => ?_
  simp only [Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum]

end evaluation

section bounds2
variable (N : ℕ)

private theorem totalDegree_natCast (n : ℕ) : (n : MvPolynomial (Fin N) ℤ).totalDegree = 0 := by
  rw [← map_natCast (MvPolynomial.C : ℤ →+* MvPolynomial (Fin N) ℤ), MvPolynomial.totalDegree_C]

private theorem totalDegree_universal_monic_coeff_le (j : ℕ) : (universalMonicCoeff N j).totalDegree ≤ 1 := by
  unfold universalMonicCoeff
  split_ifs
  · exact (MvPolynomial.totalDegree_X _).le
  · simp
  · simp

private theorem coeffAbsSum_universal_monic_coeff_le (j : ℕ) : coeffNorm4 (universalMonicCoeff N j) ≤ 1 := by
  unfold universalMonicCoeff
  split_ifs
  · rw [MvPolynomial.X, coeff_norm_monomial3]
    rfl
  · rw [coeff_norm_one]
  · simp [coeffNorm4]

private theorem totalDegree_reversed_monic_coeff_le (j : ℕ) : (reversedMonicCoeff N j).totalDegree ≤ 1 := by
  unfold reversedMonicCoeff
  split_ifs
  · exact totalDegree_universal_monic_coeff_le N _
  · simp

private theorem coeffAbsSum_reversed_monic_coeff_le (j : ℕ) : coeffNorm4 (reversedMonicCoeff N j) ≤ 1 := by
  unfold reversedMonicCoeff
  split_ifs
  · exact coeffAbsSum_universal_monic_coeff_le N _
  · simp [coeffNorm4]

private theorem totalDegree_newton_power_sum_le (k : ℕ) : (newtonPowerSum N k).totalDegree ≤ k := by
  induction k using Nat.strong_induction_on with
  | _ k ih =>
    cases k with
    | zero => simp [newtonPowerSum, totalDegree_natCast]
    | succ m =>
      rw [newtonPowerSum]
      refine (MvPolynomial.totalDegree_sub _ _).trans (max_le ?_ ?_)
      · refine (MvPolynomial.totalDegree_mul _ _).trans ?_
        rw [MvPolynomial.totalDegree_neg, totalDegree_natCast]
        have := totalDegree_reversed_monic_coeff_le N (m + 1)
        omega
      · refine (MvPolynomial.totalDegree_finsetSum _ _).trans (Finset.sup_le fun i hi => ?_)
        refine (MvPolynomial.totalDegree_mul _ _).trans ?_
        have h1 := totalDegree_reversed_monic_coeff_le N (i + 1)
        have h2 := ih (m - i) (by omega)
        omega

private theorem coeffAbsSum_newton_power_sum_le (k : ℕ) :
    coeffNorm4 (newtonPowerSum N k) ≤ (N + 1) * (k + 1).factorial := by
  induction k using Nat.strong_induction_on with
  | _ k ih =>
    cases k with
    | zero => simp [newtonPowerSum, coeffAbsSum_natCast]
    | succ m =>
      have hsum : coeffNorm4 (∑ i ∈ Finset.range m, reversedMonicCoeff N (i + 1) * newtonPowerSum N (m - i)) ≤
          m * ((N + 1) * (m + 1).factorial) := by
        refine (coeff_norm_sum_le4 _ _).trans ((Finset.sum_le_card_nsmul _ _
          ((N + 1) * (m + 1).factorial) fun i hi => ?_).trans (by simp))
        refine (coeffAbsSum_mul_le2 _ _).trans ?_
        calc coeffNorm4 (reversedMonicCoeff N (i + 1)) * coeffNorm4 (newtonPowerSum N (m - i))
            ≤ 1 * ((N + 1) * (m - i + 1).factorial) :=
              Nat.mul_le_mul (coeffAbsSum_reversed_monic_coeff_le N _) (ih _ (by omega))
          _ ≤ (N + 1) * (m + 1).factorial := by
              rw [one_mul]
              exact Nat.mul_le_mul_left _ (Nat.factorial_le (by omega))
      have hNegMulBound :
          coeffNorm4 (-((m + 1 : ℕ) : MvPolynomial (Fin N) ℤ) * reversedMonicCoeff N (m + 1)) ≤ m + 1 := by
        refine (coeffAbsSum_mul_le2 _ _).trans ?_
        rw [coeff_norm_neg2, coeffAbsSum_natCast]
        simpa using Nat.mul_le_mul_left (m + 1) (coeffAbsSum_reversed_monic_coeff_le N (m + 1))
      rw [newtonPowerSum, sub_eq_add_neg]
      refine (coeffAbsSum_add_le2 _ _).trans ?_
      rw [coeff_norm_neg2, Nat.factorial_succ (m + 1)]
      have hf := Nat.self_le_factorial (m + 1)
      generalize (m + 1).factorial = F at hf hsum ⊢
      nlinarith

private theorem derivative_product_term_bounds {E : ℕ} (f : Fin E → Fin (N + 1)) :
    (∏ t, (((f t : ℕ) + 1 : ℕ) : MvPolynomial (Fin N) ℤ) * universalMonicCoeff N (f t + 1)).totalDegree ≤ E ∧
      coeffNorm4 (∏ t, (((f t : ℕ) + 1 : ℕ) : MvPolynomial (Fin N) ℤ) * universalMonicCoeff N (f t + 1)) ≤
        (N + 1) ^ E ∧ ∑ t, ((f t : ℕ) + 1) ≤ E * (N + 1) := by
  refine ⟨(MvPolynomial.totalDegree_finsetProd _ _).trans ?_,
    (coeff_norm_prod_le _ _).trans ?_, (Finset.sum_le_card_nsmul _ _ (N + 1) fun t _ => ?_).trans ?_⟩
  · refine (Finset.sum_le_card_nsmul _ _ 1 fun t _ => ?_).trans (by simp)
    refine (MvPolynomial.totalDegree_mul _ _).trans ?_
    rw [totalDegree_natCast, zero_add]
    exact totalDegree_universal_monic_coeff_le N _
  · refine (Finset.prod_le_pow_card _ _ (N + 1) fun t _ => ?_).trans (by simp)
    refine (coeffAbsSum_mul_le2 _ _).trans ?_
    rw [coeffAbsSum_natCast]
    have := (f t).isLt
    have := coeffAbsSum_universal_monic_coeff_le N ((f t : ℕ) + 1)
    nlinarith
  · exact Nat.succ_le_of_lt (f t).isLt
  · simp

private theorem totalDegree_derivative_power_sum_le (E : ℕ) :
    (rootDerivativePowerSumPoly N E).totalDegree ≤ E + E * (N + 1) := by
  refine (MvPolynomial.totalDegree_finsetSum _ _).trans (Finset.sup_le fun f _ => ?_)
  obtain ⟨h1, -, h3⟩ := derivative_product_term_bounds N f
  refine (MvPolynomial.totalDegree_mul _ _).trans ?_
  have := totalDegree_newton_power_sum_le N (∑ t, ((f t : ℕ) + 1))
  omega

private theorem coeffAbsSum_derivative_power_sum_le (E : ℕ) :
    coeffNorm4 (rootDerivativePowerSumPoly N E) ≤
      (N + 1) ^ E * ((N + 1) ^ E * ((N + 1) * (E * (N + 1) + 1).factorial)) := by
  refine (coeff_norm_sum_le4 _ _).trans ((Finset.sum_le_card_nsmul _ _
    ((N + 1) ^ E * ((N + 1) * (E * (N + 1) + 1).factorial)) fun f _ => ?_).trans (by simp))
  obtain ⟨-, h2, h3⟩ := derivative_product_term_bounds N f
  refine (coeffAbsSum_mul_le2 _ _).trans (Nat.mul_le_mul h2 ?_)
  exact (coeffAbsSum_newton_power_sum_le N _).trans
    (Nat.mul_le_mul_left _ (Nat.factorial_le (Nat.succ_le_succ h3)))

private theorem derivative_power_sum_bounds_le_quintic (N E : ℕ) :
    E + E * (N + 1) ≤ (N + E + 2) ^ 5 ∧
      (N + 1) ^ E * ((N + 1) ^ E * ((N + 1) * (E * (N + 1) + 1).factorial)) ≤
        2 ^ (N + E + 2) ^ 5 := by
  have hN : N + 1 ≤ N + E + 2 := by omega
  have hE : E + 1 ≤ N + E + 2 := by omega
  have hA : (N + 1) * E ≤ (N + E + 2) * (N + E + 2) := Nat.mul_le_mul hN (by omega)
  have hK : E * (N + 1) + 1 ≤ (N + E + 2) * (N + E + 2) := by nlinarith
  have hSquareLeFourth : (E * (N + 1) + 1) * (E * (N + 1) + 1) ≤
      (N + E + 2) * (N + E + 2) * ((N + E + 2) * (N + E + 2)) := Nat.mul_le_mul hK hK
  generalize hc : N + E + 2 = c at hN hE hA hK hSquareLeFourth ⊢
  have hTwoLeC : 2 ≤ c := by omega
  have hFourLeCSq : 2 * 2 ≤ c * c := Nat.mul_le_mul hTwoLeC hTwoLeC
  have hcc : 2 * c ≤ c * c := Nat.mul_le_mul_right c hTwoLeC
  have hFourCSqLeFourth : 4 * (c * c) ≤ c * c * (c * c) := Nat.mul_le_mul_right (c * c) hFourLeCSq
  have h4 : 2 * (c * c) + c ≤ c * c * (c * c) := by linarith
  have h5 : c * c * (c * c) * 2 ≤ c ^ 5 := by
    have : c ^ 5 = c * c * (c * c) * c := by ring
    rw [this]
    exact Nat.mul_le_mul_left _ hTwoLeC
  refine ⟨by nlinarith, ?_⟩
  have h2 : ∀ n : ℕ, n ≤ 2 ^ n := fun n => Nat.lt_two_pow_self.le
  calc _ ≤ (2 ^ (N + 1)) ^ E * ((2 ^ (N + 1)) ^ E *
        (2 ^ (N + 1) * (2 ^ (E * (N + 1) + 1)) ^ (E * (N + 1) + 1))) := by
        gcongr
        · exact h2 _
        · exact h2 _
        · exact h2 _
        · exact (Nat.factorial_le_pow _).trans (Nat.pow_le_pow_left (h2 _) _)
    _ = 2 ^ ((N + 1) * E + ((N + 1) * E +
        ((N + 1) + (E * (N + 1) + 1) * (E * (N + 1) + 1)))) := by
        rw [← pow_mul, ← pow_mul, ← pow_add, ← pow_add, ← pow_add]
    _ ≤ 2 ^ c ^ 5 := Nat.pow_le_pow_right (by norm_num) (by nlinarith)

private theorem fifth_power_le_base_growth (a b : ℕ) : (b + 2) ^ 5 ≤ baseGrowth a b := by
  unfold baseGrowth
  calc (b + 2) ^ 5 ≤ (a + b + 2) ^ 5 := Nat.pow_le_pow_left (by omega) _
    _ ≤ (a + b + 2) ^ (a + 10) ^ 2 := Nat.pow_le_pow_right (by omega)
      ((by norm_num : 5 ≤ 10 ^ 2).trans (Nat.pow_le_pow_left (by omega) 2))

private theorem growth_le_forward {a : ℕ} {G G' : ℕ → ℕ} (h : ForwardStep a G G') (b : ℕ) : G b ≤ G' b := by
  obtain ⟨⟨hmono, hGrowth3⟩, hGAux⟩ := h
  have hle : ∀ x, x ≤ G x := fun x => by
    refine le_trans ?_ (hGrowth3 x)
    unfold baseGrowth
    exact (by omega : x ≤ a + x + 2).trans (Nat.le_self_pow (by positivity) _)
  have hIterateMono := hmono.monotone_iterate_of_le_map (hle b)
  calc G b = G^[1] b := rfl
    _ ≤ G^[9] b := hIterateMono (by norm_num : 1 ≤ 9)
    _ ≤ G' b := hGAux b

end bounds2

theorem ForwardStepInputs.power_sum_polynomial_exists : holdsAfterForwardStep EffectiveChain.powerSumPolynomialExists := by
  intro a G G' hS N E
  have hG : (N + E + 2) ^ 5 ≤ G' (N + E) :=
    (fifth_power_le_base_growth a (N + E)).trans ((hS.1.2 (N + E)).trans (growth_le_forward hS (N + E)))
  obtain ⟨hDegreeAux, hnorm⟩ := derivative_power_sum_bounds_le_quintic N E
  refine ⟨rootDerivativePowerSumPoly N E, ⟨?_, ?_⟩, represents_root_derivative_power_sum E⟩
  · exact (totalDegree_derivative_power_sum_le N E).trans (hDegreeAux.trans hG)
  · exact (coeffAbsSum_derivative_power_sum_le N E).trans
      (hnorm.trans (Nat.pow_le_pow_right (by norm_num) hG))

end ArithBounds.ProjectiveEstimates.OrderedLevels
