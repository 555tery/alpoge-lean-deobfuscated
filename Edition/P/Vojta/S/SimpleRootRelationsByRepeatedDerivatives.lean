/- Reading edition
Uses repeated differentiation after univariate specialization to obtain a bounded
polynomial relation whose derivative in the distinguished variable does not vanish at the
root.
-/

module
public import P.Vojta.A.AlgebraicSizeEstimateAssembly

@[expose] public section

noncomputable section
namespace ArithmeticCore.V.Vojta.Size2
open MvPolynomial

section Norm

variable {σ : Type}

private def coeffL1Norm5 (P : MvPolynomial σ ℤ) : ℕ := ∑ a ∈ P.support, (P.coeff a).natAbs

private theorem coeff_l1_norm_eq_sum_of_support_subset8 {P : MvPolynomial σ ℤ} {S : Finset (σ →₀ ℕ)}
    (h : P.support ⊆ S) : coeffL1Norm5 P = ∑ m ∈ S, (P.coeff m).natAbs := by
  refine Finset.sum_subset h fun m _ hm => ?_
  rw [mem_support_iff, not_not] at hm
  rw [hm, Int.natAbs_zero]

private theorem coeff_l1_norm_add_le10 (P Q : MvPolynomial σ ℤ) :
    coeffL1Norm5 (P + Q) ≤ coeffL1Norm5 P + coeffL1Norm5 Q := by
  classical
  rw [coeff_l1_norm_eq_sum_of_support_subset8 (support_add (p := P) (q := Q)),
    coeff_l1_norm_eq_sum_of_support_subset8 (Finset.subset_union_left (s₂ := Q.support)),
    coeff_l1_norm_eq_sum_of_support_subset8 (Finset.subset_union_right (s₁ := P.support)),
    ← Finset.sum_add_distrib]
  exact Finset.sum_le_sum fun m _ => by simpa using Int.natAbs_add_le (P.coeff m) (Q.coeff m)

private theorem coeff_l1_norm_sum_le12 {ι : Type} (s : Finset ι) (f : ι → MvPolynomial σ ℤ) :
    coeffL1Norm5 (∑ j ∈ s, f j) ≤ ∑ j ∈ s, coeffL1Norm5 (f j) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [coeffL1Norm5]
  | insert j s hj ih =>
    rw [Finset.sum_insert hj, Finset.sum_insert hj]
    exact (coeff_l1_norm_add_le10 _ _).trans (Nat.add_le_add_left ih _)

private theorem coeff_l1_norm_monomial4 (m : σ →₀ ℕ) (c : ℤ) : coeffL1Norm5 (monomial m c) = c.natAbs := by
  classical
  rw [coeff_l1_norm_eq_sum_of_support_subset8 support_monomial_subset, Finset.sum_singleton]
  simp

private theorem exponent_le_sum_exponents5 (m : σ →₀ ℕ) (i : σ) : m i ≤ m.sum fun _ e => e := by
  classical
  rw [Finsupp.sum]
  by_cases hi : i ∈ m.support
  · exact Finset.single_le_sum (fun _ _ => Nat.zero_le _) hi
  · rw [Finsupp.notMem_support_iff.mp hi]
    exact Nat.zero_le _

private theorem sum_exponents_sub_single_one_add_one {m : σ →₀ ℕ} {i : σ} (hi : m i ≠ 0) :
    ((m - Finsupp.single i 1).sum fun _ e => e) + 1 = m.sum fun _ e => e := by
  have h : m - Finsupp.single i 1 + Finsupp.single i 1 = m :=
    tsub_add_cancel_of_le (Finsupp.single_le_iff.mpr (Nat.one_le_iff_ne_zero.mpr hi))
  conv_rhs => rw [← h]
  rw [Finsupp.sum_add_index' (fun _ => rfl) (fun _ _ _ => rfl), Finsupp.sum_single_index rfl]

private theorem pderiv_degree_and_coeff_norm_le2 (i : σ) (P : MvPolynomial σ ℤ) :
    (pderiv i P).totalDegree ≤ P.totalDegree - 1 ∧
      coeffL1Norm5 (pderiv i P) ≤ coeffL1Norm5 P * P.totalDegree := by
  classical
  have hsum : pderiv i P =
      ∑ m ∈ P.support, monomial (m - Finsupp.single i 1) (P.coeff m * (m i : ℤ)) := by
    conv_lhs => rw [P.as_sum]
    rw [map_sum]
    exact Finset.sum_congr rfl fun m _ => pderiv_monomial
  rw [hsum]
  constructor
  · refine (totalDegree_finsetSum _ _).trans (Finset.sup_le fun m hm => ?_)
    by_cases hi : m i = 0
    · simp [hi]
    · have h1 := sum_exponents_sub_single_one_add_one hi
      have h2 := le_totalDegree hm
      by_cases hc : P.coeff m * (m i : ℤ) = 0
      · simp [hc]
      · rw [totalDegree_monomial _ hc]
        omega
  · refine (coeff_l1_norm_sum_le12 _ _).trans ?_
    calc ∑ m ∈ P.support, coeffL1Norm5 (monomial (m - Finsupp.single i 1) (P.coeff m * (m i : ℤ)))
        ≤ ∑ m ∈ P.support, (P.coeff m).natAbs * P.totalDegree := by
          refine Finset.sum_le_sum fun m hm => ?_
          rw [coeff_l1_norm_monomial4, Int.natAbs_mul, Int.natAbs_natCast]
          exact Nat.mul_le_mul_left _ ((exponent_le_sum_exponents5 m i).trans (le_totalDegree hm))
      _ = coeffL1Norm5 P * P.totalDegree := by rw [coeffL1Norm5, Finset.sum_mul]

private theorem iterate_pderiv_degree_and_coeff_norm_le (i : σ) (P : MvPolynomial σ ℤ) (j : ℕ) :
    ((pderiv i)^[j] P).totalDegree ≤ P.totalDegree - j ∧
      coeffL1Norm5 ((pderiv i)^[j] P) ≤ coeffL1Norm5 P * P.totalDegree ^ j := by
  induction j with
  | zero => simp
  | succ j ih =>
    rw [Function.iterate_succ_apply']
    obtain ⟨h1, h2⟩ := pderiv_degree_and_coeff_norm_le2 i ((pderiv i)^[j] P)
    refine ⟨by omega, h2.trans ?_⟩
    rw [pow_succ, ← mul_assoc]
    exact Nat.mul_le_mul ih.2 (ih.1.trans (Nat.sub_le _ _))

end Norm

section Root

variable {τ K : Type} [Field K]

private def specializeToUnivariate5 (y : τ → K) : MvPolynomial (Option τ) ℤ →ₐ[ℤ] Polynomial K :=
  aeval fun o : Option τ => o.elim Polynomial.X fun i => Polynomial.C (y i)

private theorem derivative_specialize_to_univariate (y : τ → K) (P : MvPolynomial (Option τ) ℤ) :
    Polynomial.derivative (specializeToUnivariate5 y P) = specializeToUnivariate5 y (pderiv none P) := by
  induction P using MvPolynomial.induction_on with
  | C a => simp [specializeToUnivariate5]
  | add p q hp hq => simp only [map_add, hp, hq]
  | mul_X p o hp =>
    cases o <;> simp [specializeToUnivariate5, Derivation.leibniz, hp] at * <;> ring

private theorem eval_specialize_eq_aeval (y : τ → K) (x : K) (P : MvPolynomial (Option τ) ℤ) :
    (specializeToUnivariate5 y P).eval x = aeval (fun o : Option τ => o.elim x y) P := by
  induction P using MvPolynomial.induction_on with
  | C a => simp [specializeToUnivariate5]
  | add p q hp hq => simp only [map_add, Polynomial.eval_add, hp, hq]
  | mul_X p o hp => cases o <;> simp [specializeToUnivariate5, hp] at *

private theorem specialize_to_univariate_injective [CharZero K] {y : τ → K} (hy : AlgebraicIndependent ℚ y) :
    Function.Injective (specializeToUnivariate5 y) := by
  have h : specializeToUnivariate5 y = (Polynomial.mapAlgHom (aeval y)).comp (optionEquivLeft ℤ τ).toAlgHom := by
    refine MvPolynomial.algHom_ext fun o => ?_
    cases o <;> simp [specializeToUnivariate5, optionEquivLeft_X_none, optionEquivLeft_X_some]
  rw [h, AlgHom.coe_comp, Polynomial.coe_mapAlgHom]
  refine (Polynomial.map_injective _ fun p q hpq => ?_).comp (optionEquivLeft ℤ τ).injective
  refine map_injective _ (algebraMap ℤ ℚ).injective_int (hy ?_)
  rw [aeval_map_algebraMap, aeval_map_algebraMap]
  exact hpq

private theorem iterate_derivative_specialize_to_univariate (y : τ → K) (P : MvPolynomial (Option τ) ℤ)
    (j : ℕ) : Polynomial.derivative^[j] (specializeToUnivariate5 y P) = specializeToUnivariate5 y ((pderiv none)^[j] P) := by
  induction j with
  | zero => rfl
  | succ j ih => rw [Function.iterate_succ_apply', Function.iterate_succ_apply', ih,
      derivative_specialize_to_univariate]

end Root

private theorem self_add_square_le_lift {G G' : ℕ → ℕ} (hL : Lift G G') (g : ℕ) : g + g * g ≤ G' g := by
  obtain ⟨⟨-, hG⟩, CanMatch⟩ := hL
  have hStep17 : ∀ b, b ≤ G b := fun b =>
    (Nat.le_add_right b 2).trans ((Nat.le_self_pow (by omega) (b + 2)).trans (hG b))
  have hLeIterate : ∀ n b, b ≤ G^[n] b := by
    intro n
    induction n with
    | zero => exact fun b => le_rfl
    | succ n ih => exact fun b => (ih b).trans (by rw [Function.iterate_succ_apply']; exact hStep17 _)
  have h1 : G g ≤ G' g := by
    refine le_trans ?_ (CanMatch g)
    rw [Function.iterate_succ_apply]
    exact hLeIterate 98 (G g)
  have h2 : (g + 2) ^ 2 ≤ (g + 2) ^ (g + 2) := Nat.pow_le_pow_right (by omega) (by omega)
  nlinarith [hG g]

theorem finite_degree_steps_holds : SimpleRelationOfLift := by
  intro G G' hL E g x ⟨H, hHNonneg, hErrorBound, hHx⟩
  set q := specializeToUnivariate5 E.y H
  have hq : q ≠ 0 := fun h => hHNonneg (specialize_to_univariate_injective E.indep (h.trans (map_zero _).symm))
  have hIterate : ∀ j, (Polynomial.derivative^[j] q).eval x =
      aeval (fun o : Option E.τ => o.elim x E.y) ((pderiv none)^[j] H) := fun j => by
    rw [iterate_derivative_specialize_to_univariate, eval_specialize_eq_aeval]
  set m := q.rootMultiplicity x
  have hm : 0 < m := (Polynomial.rootMultiplicity_pos hq).mpr (by
    rw [Polynomial.IsRoot, eval_specialize_eq_aeval]; exact hHx)
  have hSimple : aeval (fun o : Option E.τ => o.elim x E.y) ((pderiv none)^[m] H) ≠ 0 := by
    rw [← hIterate, Polynomial.eval_iterate_derivative_rootMultiplicity]
    exact smul_ne_zero (Nat.factorial_ne_zero _)
      (Polynomial.eval_divByMonic_pow_rootMultiplicity_ne_zero x hq)
  have hsucc : (pderiv none)^[m] H = pderiv none ((pderiv none)^[m - 1] H) := by
    conv_lhs => rw [← Nat.sub_add_cancel hm]
    rw [Function.iterate_succ_apply']
  obtain ⟨hdeg, hnorm⟩ := iterate_pderiv_degree_and_coeff_norm_le none H (m - 1)
  have hProductBound3 : m ≤ g := by
    by_contra hlt
    have h0 : ((pderiv none)^[m - 1] H).totalDegree = 0 := by have := hErrorBound.1; omega
    rw [totalDegree_eq_zero_iff_eq_C] at h0
    rw [hsucc, h0, pderiv_C, map_zero] at hSimple
    exact hSimple rfl
  have hsize := self_add_square_le_lift hL g
  refine ⟨(pderiv none)^[m - 1] H, ⟨by have := hErrorBound.1; omega, ?_⟩, ?_, by rwa [← hsucc]⟩
  · change coeffL1Norm5 _ ≤ _
    calc coeffL1Norm5 ((pderiv none)^[m - 1] H) ≤ 2 ^ g * g ^ g := by
          refine hnorm.trans (Nat.mul_le_mul hErrorBound.2 ?_)
          exact (Nat.pow_le_pow_left hErrorBound.1 _).trans (Nat.pow_le_pow_right (by omega) (by omega))
      _ ≤ 2 ^ g * (2 ^ g) ^ g :=
          Nat.mul_le_mul_left _ (Nat.pow_le_pow_left Nat.lt_two_pow_self.le _)
      _ = 2 ^ (g + g * g) := by rw [← pow_mul, ← pow_add]
      _ ≤ 2 ^ G' g := Nat.pow_le_pow_right (by omega) hsize
  · rw [← hIterate]
    exact Polynomial.isRoot_iterate_derivative_of_lt_rootMultiplicity (by omega)

end ArithmeticCore.V.Vojta.Size2
