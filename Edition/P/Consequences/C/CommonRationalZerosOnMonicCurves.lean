/- Reading edition
Bounds the number of common rational zeros of a monic irreducible polynomial and a nonzero
auxiliary polynomial of smaller outer degree by 16n³ under the stated degree bounds.
-/

module
public import P.Consequences.P.PositiveGenusPointCountingFramework
public import P.Consequences.R.RationalProjectionForCommonZeros

@[expose] public section

noncomputable section
namespace ArithmeticResults.IntegralPointCounting.QuotientClosure
open Polynomial ArithmeticResults.IntegralPointCounting.CommonZeroBound

theorem common_zero_bound : CommonZeroBound := by
  intro k _ _ n P H _ hP hPrimePowLe hH hProductAux5 hH2
  classical
  obtain ⟨i, hi⟩ : ∃ i, H.coeff i ≠ 0 := by
    by_contra h
    push Not at h
    exact hH (Polynomial.ext fun i => by simp [h i])
  obtain ⟨j, hj⟩ : ∃ j, (H.coeff i).coeff j ≠ 0 := by
    by_contra h
    push Not at h
    exact hi (Polynomial.ext fun j => by simp [h j])
  obtain ⟨φ, hφ⟩ : ∃ φ : k →ₗ[ℚ] ℚ, φ ((H.coeff i).coeff j) ≠ 0 := by
    by_contra h
    push Not at h
    exact hj ((Module.forall_dual_apply_eq_zero_iff ℚ _).1 h)
  set G := projectBivariate φ H with hGEq2
  have hGNonneg : G ≠ 0 := fun h => hφ (by rw [← coeff_coeff_projectBivariate, ← hGEq2, h]; simp)
  have hDegreeEq : G.natDegree ≤ H.natDegree := natDegree_projectBivariate_le φ H
  have hGAux : ∀ i, (G.coeff i).natDegree ≤ n := fun i => (natDegree_projectBivariate_coeff_le φ H i).trans (hH2 i)
  have hdvd : ¬ P ∣ G := fun h => by
    have := natDegree_le_of_dvd h hGNonneg
    omega
  have key := ArithmeticCore.IntegralPointCounting2.SaturatedFiltration.common_zero_bound_holds (2 *
      n) P G hP hdvd (total_degree_le_twice_bidegree hPrimePowLe.1 hPrimePowLe.2)
    (total_degree_le_twice_bidegree (by have := hPrimePowLe.1; omega) hGAux)
  refine (Set.encard_le_encard ?_).trans (key.trans ?_)
  · rintro z ⟨hLt, hz2⟩
    refine ⟨hLt, ?_⟩
    simp only [hGEq2, evalEval_projectBivariate φ H hH2, hz2, map_zero]
  · norm_num
    ring_nf
    rfl

end ArithmeticResults.IntegralPointCounting.QuotientClosure
