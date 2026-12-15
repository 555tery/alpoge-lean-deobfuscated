/- Reading edition
Shows that for a minimal prime of an ideal in a Noetherian ring some element outside it
makes every member's multiple have a power in the ideal.
-/

module

public import P.AbelianHeights.P.PrimitiveElementChartCertificates

@[expose] public section

namespace ArithmeticCore.AbelianHeights2

private theorem exists_mem_not_mem_of_minimal_primes_ne {R : Type} [CommRing R] {I P Q : Ideal R}
    (hP : P ∈ I.minimalPrimes) (hQ : Q ∈ I.minimalPrimes) (hNonzero : Q ≠ P) :
    ∃ s ∈ Q, s ∉ P := by
  have hP' : Minimal (fun q : Ideal R ↦ q.IsPrime ∧ I ≤ q) P := hP
  have hQ' : Minimal (fun q : Ideal R ↦ q.IsPrime ∧ I ≤ q) Q := hQ
  exact SetLike.not_le_iff_exists.1 fun h ↦ hNonzero (le_antisymm h (hP'.2 hQ'.1 h))

theorem minimal_prime_localization_power : MinimalPrimePowerMultiplier := by
  intro R _ _ I P hP
  classical
  have hfin := Ideal.finite_minimalPrimes_of_isNoetherianRing R I
  have hsep : ∀ Q ∈ hfin.toFinset.erase P, ∃ s ∈ Q, s ∉ P := fun Q hQ ↦ by
    rw [Finset.mem_erase, Set.Finite.mem_toFinset] at hQ
    exact exists_mem_not_mem_of_minimal_primes_ne hP hQ.2 hQ.1
  choose! s hsAux4 hsP using hsep
  have : P.IsPrime := hP.1.1
  refine ⟨∏ Q ∈ hfin.toFinset.erase P, s Q, fun hmem ↦ ?_, fun f hf ↦ ?_⟩
  · obtain ⟨Q, hQ, h⟩ := Ideal.IsPrime.prod_mem_iff.1 hmem
    exact hsP Q hQ h
  · have hMemRadical : (∏ Q ∈ hfin.toFinset.erase P, s Q) * f ∈ I.radical := by
      rw [← Ideal.sInf_minimalPrimes]
      refine Submodule.mem_sInf.2 fun Q hQ ↦ ?_
      by_cases hQP : Q = P
      · subst hQP
        exact Ideal.mul_mem_left _ _ hf
      · have hmem : Q ∈ hfin.toFinset.erase P := by
          rw [Finset.mem_erase, Set.Finite.mem_toFinset]
          exact ⟨hQP, hQ⟩
        obtain ⟨c, hc⟩ := Finset.dvd_prod_of_mem s hmem
        rw [hc, mul_assoc]
        exact Ideal.mul_mem_right _ Q (hsAux4 Q hmem)
    exact Ideal.mem_radical_iff.1 hMemRadical

end ArithmeticCore.AbelianHeights2
