/- Reading edition
Bounds a polynomial’s degree in one coordinate when its evaluation divided by a coordinate
power belongs to the algebra generated after inverting that coordinate.
-/

module
public import Mathlib.RingTheory.AlgebraicIndependent.Basic
public import Mathlib.Algebra.MvPolynomial.Degrees

@[expose] public section
namespace ArithmeticCore.Complete2.TraceIsBoundedPolynomial

open MvPolynomial

private lemma aeval_update_monomial_of_eq_zero {k K σ : Type*} [CommSemiring k] [CommSemiring K]
    [Algebra k K] [DecidableEq σ] (τ : σ → K) (i : σ) (x : K) {n : σ →₀ ℕ} (hn : n i = 0) (c : k) :
    aeval (Function.update τ i x) (monomial n c) = aeval τ (monomial n c) := by
  simp only [aeval_monomial]
  congr 1
  refine Finsupp.prod_congr fun j hj => ?_
  rw [Function.update_of_ne]
  rintro rfl
  exact Finsupp.mem_support_iff.mp hj hn

theorem degreeOf_le_of_mem_adjoin_update_inv {k K σ : Type*} [Field k] [Field K] [Algebra k K] [DecidableEq σ] {τ : σ → K}
    (hτ : AlgebraicIndependent k τ) (i : σ) (e : ℕ) (P : MvPolynomial σ k)
    (h : MvPolynomial.aeval τ P * (τ i)⁻¹ ^ e ∈ Algebra.adjoin k (Set.range (Function.update τ i (τ i)⁻¹))) :
    P.degreeOf i ≤ e := by
  by_cases hP : P = 0
  · simp [hP]
  have hτi : τ i ≠ 0 := hτ.ne_zero i
  rw [Algebra.adjoin_range_eq_range_aeval] at h
  obtain ⟨Φ, hPhiAux⟩ := h
  have hΦ : aeval (Function.update τ i (τ i)⁻¹) Φ = aeval τ P * (τ i)⁻¹ ^ e := hPhiAux
  set M := Φ.degreeOf i
  set Ψ : MvPolynomial σ k :=
    ∑ m ∈ Φ.support, monomial (m.erase i) (Φ.coeff m) * X i ^ (M - m i) with hΨ
  have hPsiDegree2 : Ψ.degreeOf i ≤ M := by
    refine (degreeOf_sum_le _ _ _).trans (Finset.sup_le fun m hm => ?_)
    refine (degreeOf_mul_le _ _ _).trans ?_
    rw [degreeOf_monomial_eq _ _ (mem_support_iff.mp hm), degreeOf_X_self_pow, Finsupp.erase_same,
      zero_add]
    exact Nat.sub_le _ _
  have hAevalEq5 : aeval τ Ψ = τ i ^ M * aeval (Function.update τ i (τ i)⁻¹) Φ := by
    conv_rhs => rw [Φ.as_sum]
    rw [hΨ, map_sum, map_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun m hm => ?_
    have hmM : m i ≤ M := monomial_le_degreeOf i hm
    have hsplit : monomial m (Φ.coeff m) = monomial (m.erase i) (Φ.coeff m) * X i ^ (m i) := by
      rw [X_pow_eq_monomial, monomial_mul_monomial, mul_one, Finsupp.erase_add_single]
    rw [hsplit, map_mul, map_mul, map_pow, map_pow, aeval_X, aeval_X,
      aeval_update_monomial_of_eq_zero _ _ _ (Finsupp.erase_same) _, Function.update_self,
      inv_pow, pow_sub₀ _ hτi hmM]
    ring
  have key : X i ^ e * Ψ = X i ^ M * P := by
    refine hτ ?_
    simp only [map_mul, map_pow, aeval_X, hAevalEq5, hΦ, inv_pow]
    rw [mul_left_comm, mul_left_comm (τ i ^ e), mul_inv_cancel₀ (pow_ne_zero e hτi), mul_one]
  have hdeg := congrArg (degreeOf i) key
  rw [mul_comm (X i ^ M), degreeOf_mul_X_self_pow_eq_add_of_ne_zero _ _ hP] at hdeg
  have h2 := degreeOf_mul_le i (X i ^ e) Ψ
  rw [hdeg, degreeOf_X_self_pow] at h2
  omega

end ArithmeticCore.Complete2.TraceIsBoundedPolynomial
