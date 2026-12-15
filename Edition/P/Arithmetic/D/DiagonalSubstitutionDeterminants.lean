/- Reading edition
Computes diagonal substitution on the monomial basis and uses symmetry of exponent sums to
establish the determinant power formula for homogeneous polynomials.
-/

module

public import P.Arithmetic.H.HomogeneousInterpolationAndDeterminantLaws

@[expose] public section

noncomputable section

namespace ArithmeticCore.AmpleCotangent2.TangentHeightLowerBound

open MvPolynomial Finset

abbrev degreeExponents2 (n N : ℕ) : Finset (Fin n →₀ ℕ) := finsuppAntidiag univ N

lemma coe_degreeExponents (n N : ℕ) :
    (degreeExponents2 n N : Set (Fin n →₀ ℕ)) = {μ | μ.degree = N} := by
  ext μ
  simp [Finsupp.degree_eq_sum]

def homogeneousMonomialBasis (K : Type) [Field K] (n N : ℕ) :
    Module.Basis (degreeExponents2 n N : Set (Fin n →₀ ℕ)) K (homogeneousSubmodule (Fin n) K N) :=
  Finsupp.basisSingleOne.map
    ((AddMonoidAlgebra.supportedEquivFinsupp (R := K) (S := K) _).symm ≪≫ₗ
      LinearEquiv.ofEq _ _ (by rw [homogeneousSubmodule_eq_finsupp_supported, coe_degreeExponents]))

lemma monomialBasis_apply (K : Type) [Field K] (n N : ℕ) (μ : (degreeExponents2 n N : Set (Fin n →₀ ℕ))) :
    (homogeneousMonomialBasis K n N μ : MvPolynomial (Fin n) K) = monomial (μ : Fin n →₀ ℕ) 1 := by
  ext m
  simp only [homogeneousMonomialBasis, coeff_monomial, AddMonoidAlgebra.supportedEquivFinsupp]
  simp
  rw [Finsupp.supportedEquivFinsupp_symm_single, Finsupp.single_apply]

lemma subst_diagonal_monomial {K : Type} [Field K] {n : ℕ} (d : Fin n → K) (μ : Fin n →₀ ℕ) :
    subst (Matrix.diagonal d) (monomial μ (1 : K)) = C (∏ i, d i ^ μ i) * monomial μ 1 := by
  have h : (fun i => ∑ j, C (Matrix.diagonal d i j) * X j) = fun i => C (d i) * (X i : MvPolynomial (Fin n) K) := by
    funext i
    simp [Matrix.diagonal_apply, apply_ite C, ite_mul]
  simp [subst, h, monomial_eq, Finsupp.prod_fintype, mul_pow, Finset.prod_mul_distrib]

lemma subst_diagonal_basis {K : Type} [Field K] {n : ℕ} (d : Fin n → K) (N : ℕ)
    (μ : (degreeExponents2 n N : Set (Fin n →₀ ℕ))) :
    homogeneousSubstitution5 (Matrix.diagonal d) N (homogeneousMonomialBasis K n N μ) =
      (∏ i, d i ^ (μ : Fin n →₀ ℕ) i) • homogeneousMonomialBasis K n N μ := by
  apply Subtype.ext
  change subst (Matrix.diagonal d) (homogeneousMonomialBasis K n N μ : MvPolynomial (Fin n) K) = _
  rw [Submodule.coe_smul, monomialBasis_apply, subst_diagonal_monomial, smul_eq_C_mul]

lemma det_subst_diagonal {K : Type} [Field K] {n : ℕ} (d : Fin n → K) (N : ℕ) :
    LinearMap.det (homogeneousSubstitution5 (Matrix.diagonal d) N) = ∏ i, d i ^ ∑ μ ∈ degreeExponents2 n N, μ i := by
  classical
  have hM : LinearMap.toMatrix (homogeneousMonomialBasis K n N) (homogeneousMonomialBasis K n N) (homogeneousSubstitution5 (Matrix.diagonal d) N) =
      Matrix.diagonal fun μ : (degreeExponents2 n N : Set (Fin n →₀ ℕ)) => ∏ i, d i ^ (μ : Fin n →₀ ℕ) i := by
    ext μ ν
    rw [LinearMap.toMatrix_apply, subst_diagonal_basis, map_smul, Module.Basis.repr_self,
      Matrix.diagonal_apply, Finsupp.smul_apply, Finsupp.single_apply]
    by_cases h : μ = ν
    · subst h; simp
    · simp [h, Ne.symm h]
  rw [← LinearMap.det_toMatrix (homogeneousMonomialBasis K n N), hM, Matrix.det_diagonal, Finset.prod_comm]
  refine Finset.prod_congr rfl fun i _ => ?_
  rw [Finset.prod_pow_eq_pow_sum]
  congr 1
  exact Finset.sum_coe_sort (degreeExponents2 n N) fun μ => μ i

lemma sum_exponents_eq2 (n N : ℕ) (i j : Fin n) :
    ∑ μ ∈ degreeExponents2 n N, μ i = ∑ μ ∈ degreeExponents2 n N, μ j := by
  have hmem : ∀ μ ∈ degreeExponents2 n N, Finsupp.equivMapDomain (Equiv.swap i j) μ ∈ degreeExponents2 n N := by
    intro μ hμ
    simp only [mem_finsuppAntidiag, subset_univ, and_true] at hμ ⊢
    rw [← hμ]
    exact Equiv.sum_comp (Equiv.swap i j).symm μ
  refine Finset.sum_nbij' (fun μ => Finsupp.equivMapDomain (Equiv.swap i j) μ)
    (fun μ => Finsupp.equivMapDomain (Equiv.swap i j) μ) hmem hmem ?_ ?_ ?_
  · intro μ _
    ext k
    simp [Finsupp.equivMapDomain_apply]
  · intro μ _
    ext k
    simp [Finsupp.equivMapDomain_apply]
  · intro μ _
    simp [Finsupp.equivMapDomain_apply]

lemma mul_sum_exponents_eq_degree_mul_card (n N : ℕ) (i : Fin n) :
    n * ∑ μ ∈ degreeExponents2 n N, μ i = N * #(degreeExponents2 n N) := by
  calc n * ∑ μ ∈ degreeExponents2 n N, μ i = ∑ j, ∑ μ ∈ degreeExponents2 n N, μ j := by
        simp [sum_exponents_eq2 n N _ i]
    _ = ∑ μ ∈ degreeExponents2 n N, ∑ j, μ j := Finset.sum_comm
    _ = ∑ μ ∈ degreeExponents2 n N, N :=
        Finset.sum_congr rfl fun μ hμ => (mem_finsuppAntidiag.1 hμ).1
    _ = N * #(degreeExponents2 n N) := by simp [mul_comm]

theorem det_subst_diagonal_pow : DiagonalSubstitutionDeterminant := by
  intro K _ n N d
  have hD : Module.finrank K (homogeneousSubmodule (Fin n) K N) = #(degreeExponents2 n N) := by
    rw [Module.finrank_eq_card_basis (homogeneousMonomialBasis K n N)]
    simp
  rw [det_subst_diagonal, hD, ← Finset.prod_pow, ← Finset.prod_pow]
  refine Finset.prod_congr rfl fun i _ => ?_
  rw [← pow_mul, mul_comm, mul_sum_exponents_eq_degree_mul_card]

end ArithmeticCore.AmpleCotangent2.TangentHeightLowerBound
