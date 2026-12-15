/- Reading edition
Iterates the weight drop of the twisted derivative to show the twisted Wronskian
determinant is weighted homogeneous with weight bounded by the sum of the coefficient
weights E − p(a+b)j.
-/

module
public import P.Roth.B.BoundedAnnihilatorProofSpecifications

@[expose] public section

noncomputable section
namespace ArithmeticCore.Roth2.MonicPolynomialData

theorem iterate_twisted_derivative_weight (hReduction29 : TwistedDerivativeLaws) {p : ℕ} [Fact p.Prime] {a b E : ℕ} {Q : AuxiliaryPolynomial2 p}
    (hQ : IsWeightedHomogeneousInAuxiliary p a b E Q) (k : ℕ) : IsWeightedHomogeneousInAuxiliary p a b (E - k * a) ((twistedDerivative p b)^[k] Q) := by
  induction k with
  | zero => simpa using hQ
  | succ k ih =>
    rw [Function.iterate_succ_apply', Nat.succ_mul, ← Nat.sub_sub]
    exact (hReduction29 p a b (E - k * a) _ 0).1 ih

theorem twisted_wronskian_weight_bound (hReduction29 : TwistedDerivativeLaws) : TwistedDeterminantWeightBound := by
  intro p _ a b E T Q hQ
  classical
  obtain ⟨w, hw⟩ : ∃ w : ℕ,
      w = (∑ k : Fin (T + 1), (E - (k : ℕ) * a)) - ∑ i : Fin (T + 1), p * (a + b) * (i : ℕ) := ⟨_, rfl⟩
  refine ⟨w, ?_, ?_⟩
  · rw [Matrix.det_apply']
    refine MvPolynomial.IsWeightedHomogeneous.sum _ _ _ fun σ _ => ?_
    by_cases hP : ∏ i, twistedDerivativeCoeffMatrix p b T Q (σ i) i = 0
    · rw [hP, mul_zero]
      exact MvPolynomial.isWeightedHomogeneous_zero _ _ _
    have hFactorNe : ∀ i, twistedDerivativeCoeffMatrix p b T Q (σ i) i ≠ 0 := fun i => Finset.prod_ne_zero_iff.1 hP i (Finset.mem_univ i)
    have hle : ∀ i : Fin (T + 1), p * (a + b) * (i : ℕ) ≤ E - (σ i : ℕ) * a := fun i =>
      not_lt.1 fun hlt => hFactorNe i ((iterate_twisted_derivative_weight hReduction29 hQ (σ i) i).2 hlt)
    have hHomog := MvPolynomial.IsWeightedHomogeneous.prod Finset.univ (fun i => twistedDerivativeCoeffMatrix p b T Q (σ i) i)
      (fun i => (E - (σ i : ℕ) * a) - p * (a + b) * (i : ℕ)) fun i _ => (iterate_twisted_derivative_weight hReduction29 hQ (σ i) i).1
    have hsum : (∑ i, ((E - (σ i : ℕ) * a) - p * (a + b) * (i : ℕ))) = w := by
      rw [Finset.sum_tsub_distrib _ (fun i _ => hle i),
        Equiv.sum_comp σ (fun k : Fin (T + 1) => E - (k : ℕ) * a), hw]
    rw [hsum] at hHomog
    have hC := (MvPolynomial.isWeightedHomogeneous_C (ArithmeticCore.Roth2.wt a b)
      (((Equiv.Perm.sign σ : ℤ) : ResidueFieldClosure p))).mul hHomog
    rw [zero_add, map_intCast] at hC
    exact hC
  · rw [hw, ← Fin.sum_univ_eq_sum_range (fun j => E - p * (a + b) * j)]
    calc _ ≤ (∑ _k : Fin (T + 1), E) - ∑ i : Fin (T + 1), p * (a + b) * (i : ℕ) :=
          Nat.sub_le_sub_right (Finset.sum_le_sum fun k _ => Nat.sub_le _ _) _
      _ ≤ ∑ j : Fin (T + 1), (E - p * (a + b) * (j : ℕ)) := by
        rw [tsub_le_iff_right, ← Finset.sum_add_distrib]
        exact Finset.sum_le_sum fun j _ => le_tsub_add

end ArithmeticCore.Roth2.MonicPolynomialData
