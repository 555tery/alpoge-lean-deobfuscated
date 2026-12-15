/- Reading edition
Shows that polynomials with no common nonzero zero over the algebraic closure generate an
ideal containing all homogeneous polynomials of some large degree, via radical membership
of each variable.
-/

module

public import P.Arithmetic.T.TangentFormMinorSupportingStatements
import P.Arithmetic.H.HomogeneousIdealFromVariablePowers

@[expose] public section

noncomputable section

namespace ArithmeticCore.WeightedCopyFamily.tangentFormMinorLowerBound

open MvPolynomial

namespace HomogeneousNullstellensatzPower

theorem x_mem_radical_of_no_common_zero {K : Type} [Field K] {q : ℕ} {α : Type} (ω : α → MvPolynomial (Fin q) K)
    (h : ∀ t : Fin q → AlgebraicClosure K, (∀ a, aeval t (ω a) = 0) → t = 0) (j : Fin q) :
    X j ∈ (Ideal.span (Set.range ω)).radical := by
  rw [← vanishingIdeal_zeroLocus_eq_radical (K := AlgebraicClosure K)]
  intro t ht
  have hPos12 : t = 0 := h t fun a => ht _ (Ideal.subset_span ⟨a, rfl⟩)
  simp [hPos12]

theorem exists_uniform_pow_mem_of_mem_radical {K : Type} [Field K] {q : ℕ} (J : Ideal (MvPolynomial (Fin q) K))
    (h : ∀ j, X j ∈ J.radical) : ∃ k : ℕ, ∀ j, X j ^ k ∈ J := by
  choose k hk using h
  exact ⟨Finset.univ.sup k, fun j => J.pow_mem_of_pow_mem (hk j) (Finset.le_sup (Finset.mem_univ j))⟩

theorem homogeneous_deg_one_fin_zero_eq_zero {K : Type} [Field K] (g : MvPolynomial (Fin 0) K) (hg : g.IsHomogeneous 1) :
    g = 0 := by
  ext μ
  refine (hg.coeff_eq_zero ?_).trans (by simp)
  rw [Subsingleton.elim μ 0]
  simp

end HomogeneousNullstellensatzPower

theorem homogeneous_span_of_no_common_zero2 : HomogeneousNullstellensatzPower := by
  intro K _ q m α _ ω _ h
  obtain ⟨k, hk⟩ := HomogeneousNullstellensatzPower.exists_uniform_pow_mem_of_mem_radical _ (HomogeneousNullstellensatzPower.x_mem_radical_of_no_common_zero ω h)
  rcases Nat.eq_zero_or_pos q with rfl | hq
  · exact ⟨1, fun g hg => by rw [HomogeneousNullstellensatzPower.homogeneous_deg_one_fin_zero_eq_zero g hg]; exact zero_mem _⟩
  · exact ⟨q * k, AmpleCotangent2.TangentHeightLowerBound.homogeneous_mem_of_variable_powers K q k _ hq hk⟩

end ArithmeticCore.WeightedCopyFamily.tangentFormMinorLowerBound
