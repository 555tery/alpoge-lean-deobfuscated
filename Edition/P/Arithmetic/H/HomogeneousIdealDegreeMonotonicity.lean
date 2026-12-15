/- Reading edition
Shows that an ideal containing every homogeneous polynomial of one degree contains all
higher homogeneous degrees by factoring variables from monomials.
-/

module
public import P.Arithmetic.H.HomogeneousIdealEliminationStatements

@[expose] public section

noncomputable section

namespace ArithmeticCore.WeightedCopyFamily.HasJacobianPowerIdentity

open MvPolynomial

namespace HomogeneousIdealDegreeMonotonicity

theorem eq_single_add_sub_single_of_ne_zero {σ : Type} (μ : σ →₀ ℕ) (i : σ) (h : μ i ≠ 0) :
    μ = Finsupp.single i 1 + (μ - Finsupp.single i 1) := by
  ext j
  by_cases hj : i = j
  · subst hj
    simp
    omega
  · simp [hj]

theorem homogeneous_succ_mem_of_homogeneous_mem {K : Type} [Field K] {q n : ℕ} (J : Ideal (MvPolynomial (Fin q) K))
    (hIndexJ : ∀ g : MvPolynomial (Fin q) K, g.IsHomogeneous n → g ∈ J) (g : MvPolynomial (Fin q) K)
    (hg : g.IsHomogeneous (n + 1)) : g ∈ J := by
  rw [g.as_sum]
  refine J.sum_mem fun μ hμ => ?_
  have hdeg : μ.degree = n + 1 := by
    have := hg (mem_support_iff.mp hμ)
    rw [Finsupp.degree_eq_weight_one]
    exact this
  have hμ0 : μ ≠ 0 := by
    rintro rfl
    simp at hdeg
  obtain ⟨i, hi⟩ : ∃ i, μ i ≠ 0 := by simpa using Finsupp.ne_iff.mp hμ0
  have hsplit := eq_single_add_sub_single_of_ne_zero μ i hi
  have hRest : (μ - Finsupp.single i 1).degree = n := by
    have := congrArg Finsupp.degree hsplit
    rw [map_add, Finsupp.degree_single] at this
    omega
  have hmono : monomial μ (g.coeff μ) = X i * monomial (μ - Finsupp.single i 1) (g.coeff μ) := by
    rw [X, monomial_mul_monomial, one_mul, ← hsplit]
  rw [hmono]
  exact J.mul_mem_left _ (hIndexJ _ (isHomogeneous_monomial _ hRest))

end HomogeneousIdealDegreeMonotonicity

theorem homogeneous_ideal_degree_mono : HomogeneousIdealDegreeMonotonicity := by
  intro K _ q N N' J hNN' hIndexJ
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hNN'
  clear hNN'
  induction k with
  | zero => simpa using hIndexJ
  | succ k ih => exact HomogeneousIdealDegreeMonotonicity.homogeneous_succ_mem_of_homogeneous_mem J ih

end ArithmeticCore.WeightedCopyFamily.HasJacobianPowerIdentity
