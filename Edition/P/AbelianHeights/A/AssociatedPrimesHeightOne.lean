/- Reading edition
Shows that associated primes of a nonzero principal ideal in a Noetherian normal domain
have height one. The proof localizes at the prime and applies the principal maximal ideal
criterion.
-/

module

public import P.AbelianHeights.A.AssociatedPrimesRegularPairs

@[expose] public section

namespace ArithmeticCore.AbelianHeights2.Growth4

open IsLocalRing Module.associatedPrimes

variable {A : Type} [CommRing A] (P : Ideal A) [P.IsPrime]

private theorem localized_span_singleton_eq (a : A) :
    (Ideal.span {a}).localized' (Localization.AtPrime P) P.primeCompl
      (Algebra.linearMap A (Localization.AtPrime P)) =
      Ideal.span {algebraMap A (Localization.AtPrime P) a} := by
  rw [Ideal.span, Submodule.localized'_span, Set.image_singleton]
  rfl

private theorem maximal_ideal_associated_localization (a : A)
    (hP : P ∈ associatedPrimes A (A ⧸ Ideal.span {a})) :
    maximalIdeal (Localization.AtPrime P) ∈ associatedPrimes (Localization.AtPrime P)
      (Localization.AtPrime P ⧸ Ideal.span {algebraMap A (Localization.AtPrime P) a}) := by
  rw [← localized_span_singleton_eq]
  exact mem_associatedPrimes_of_comap_mem_associatedPrimes_of_isLocalizedModule
    P.primeCompl ((Ideal.span {a}).toLocalizedQuotient' (Localization.AtPrime P) P.primeCompl
      (Algebra.linearMap A (Localization.AtPrime P))) _
    (by simpa [Localization.AtPrime.under_maximalIdeal] using hP)

theorem height_one_of_principal_maximal : AssociatedHeightOneOfPrincipal := by
  intro hloc A _ _ _ _ a P ha hP
  have := hP.isPrime
  have : IsIntegrallyClosed (Localization.AtPrime P) :=
    isIntegrallyClosed_of_isLocalization _ P.primeCompl P.primeCompl_le_nonZeroDivisors
  have ha' : algebraMap A (Localization.AtPrime P) a ≠ 0 :=
    (IsLocalization.injective _ P.primeCompl_le_nonZeroDivisors).ne_iff' (map_zero _) |>.mpr ha
  have hLoc := hloc _ _ ha' (maximal_ideal_associated_localization P a hP)
  have haMemP : a ∈ P := by
    have := hP.annihilator_le
    rw [Submodule.annihilator_top, Ideal.annihilator_quotient] at this
    exact this (Ideal.subset_span rfl)
  refine le_antisymm ?_ ?_
  · have hle : (maximalIdeal (Localization.AtPrime P)).height ≤ 1 := by
      rw [← (maximalIdeal _).span_singleton_generator]
      refine Ideal.height_span_singleton_le_one fun hu ↦ ?_
      exact (mem_maximalIdeal _).mp (Submodule.IsPrincipal.generator_mem _) hu
    rwa [← IsLocalization.height_under P.primeCompl,
      Localization.AtPrime.under_maximalIdeal] at hle
  · calc 1 ≤ (Ideal.span {a}).height :=
          Ideal.one_le_height_span_singleton_of_mem_nonZeroDivisors
            (mem_nonZeroDivisors_of_ne_zero ha)
      _ ≤ P.height := Ideal.height_mono (Ideal.span_le.mpr (Set.singleton_subset_iff.mpr haMemP))

end ArithmeticCore.AbelianHeights2.Growth4
