/- Reading edition
Combines coefficient sum estimates for constants, sums, powers and products to bound
polynomial substitution by the original coefficient sum times a degree-dependent factor.
-/

module
public import P.Arithmetic.P.PolynomialSizeEstimateStatements

@[expose] public section

noncomputable section

namespace ArithmeticCore.Heights6.ExplicitInequalities2.Sized2

open MvPolynomial

namespace SubstitutionBoundFromSumProduct

theorem coeffAbsSum_zero {σ : Type} : coeffAbsSum (0 : MvPolynomial σ ℤ) = 0 := by
  simp [coeffAbsSum]

theorem coeffAbsSum_C {σ : Type} (c : ℤ) : coeffAbsSum (C c : MvPolynomial σ ℤ) = c.natAbs := by
  by_cases hc : c = 0
  · subst hc
    simp [coeffAbsSum]
  · unfold coeffAbsSum
    classical
    rw [support_C, ite_eq_right hc, Finset.sum_singleton, coeff_C, ite_eq_left rfl]

theorem coeffAbsSum_sum_le (hA : CoeffAbsSumSubadditive) {ι σ : Type} (s : Finset ι)
    (f : ι → MvPolynomial σ ℤ) : coeffAbsSum (∑ i ∈ s, f i) ≤ ∑ i ∈ s, coeffAbsSum (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [coeffAbsSum_zero]
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha]
    exact (hA _ _).trans (Nat.add_le_add_left ih _)

theorem coeffAbsSum_pow_le (hM : CoeffAbsSumSubmultiplicative) {σ : Type} (P : MvPolynomial σ ℤ) (n : ℕ) :
    coeffAbsSum (P ^ n) ≤ coeffAbsSum P ^ n := by
  induction n with
  | zero => simpa using (coeffAbsSum_C (σ := σ) 1).le
  | succ n ih =>
    rw [pow_succ, pow_succ]
    exact (hM _ _).trans (Nat.mul_le_mul_right _ ih)

theorem coeffAbsSum_prod_le (hM : CoeffAbsSumSubmultiplicative) {ι σ : Type} (s : Finset ι)
    (f : ι → MvPolynomial σ ℤ) : coeffAbsSum (∏ i ∈ s, f i) ≤ ∏ i ∈ s, coeffAbsSum (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using (coeffAbsSum_C (σ := σ) 1).le
  | insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.prod_insert ha]
    exact (hM _ _).trans (Nat.mul_le_mul_left _ ih)

theorem coeffAbsSum_bind_monomial_le (hM : CoeffAbsSumSubmultiplicative) {σ τ : Type}
    (f : σ → MvPolynomial τ ℤ) (L : ℕ) (hL : 1 ≤ L) (hf : ∀ v, coeffAbsSum (f v) ≤ L)
    (m : σ →₀ ℕ) (c : ℤ) (D : ℕ) (hD : (∑ v ∈ m.support, m v) ≤ D) :
    coeffAbsSum (bind₁ f (monomial m c)) ≤ c.natAbs * L ^ D := by
  rw [bind₁_monomial]
  refine (hM _ _).trans ?_
  rw [coeffAbsSum_C]
  refine Nat.mul_le_mul_left _ ?_
  refine (coeffAbsSum_prod_le hM _ _).trans ?_
  calc ∏ v ∈ m.support, coeffAbsSum (f v ^ m v)
      ≤ ∏ v ∈ m.support, L ^ m v :=
        Finset.prod_le_prod fun v _ => (coeffAbsSum_pow_le hM _ _).trans (Nat.pow_le_pow_left (hf v) _)
    _ = L ^ (∑ v ∈ m.support, m v) := Finset.prod_pow_eq_pow_sum _ _ _
    _ ≤ L ^ D := Nat.pow_le_pow_right hL hD

end SubstitutionBoundFromSumProduct

open SubstitutionBoundFromSumProduct in
theorem substitution_bound_of_sum_mul_bounds : CoeffAbsSumSubadditive → CoeffAbsSumSubmultiplicative → CoeffAbsSumSubstitutionBound := by
  intro hA hM σ τ G f L hL hf
  conv_lhs => rw [G.as_sum, map_sum]
  refine (coeffAbsSum_sum_le hA _ _).trans ?_
  unfold coeffAbsSum
  rw [Finset.sum_mul]
  exact Finset.sum_le_sum fun m hm =>
    coeffAbsSum_bind_monomial_le hM f L hL hf m _ _ (le_totalDegree hm)

end ArithmeticCore.Heights6.ExplicitInequalities2.Sized2
