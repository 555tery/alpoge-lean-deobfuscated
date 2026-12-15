/- Reading edition
Proves that an ideal of integer multivariate polynomials containing no nonzero constants
has a minimal prime that also contains no nonzero integer constants, via localization at
nonzero integers.
-/

module
public import P.AbelianHeights.P.PrimitiveElementChartCertificates

@[expose] public section

namespace ArithmeticCore.AbelianHeights2

open MvPolynomial

theorem exists_minimal_prime_avoiding_integers : CharZeroMinimalPrimeExistence := by
  intro n I hI
  let M : Submonoid (MvPolynomial (Fin n) ℤ) :=
    (nonZeroDivisors ℤ).map (C : ℤ →+* MvPolynomial (Fin n) ℤ)
  have hdisj : Disjoint (I : Set (MvPolynomial (Fin n) ℤ)) M := by
    rw [Set.disjoint_left]
    intro x hx hxM
    obtain ⟨c, hc, rfl⟩ := Submonoid.mem_map.mp hxM
    exact nonZeroDivisors.ne_zero hc (hI c hx)
  obtain ⟨Q, hQ, hIQ, hImage⟩ := Ideal.exists_le_prime_disjoint I M hdisj
  obtain ⟨P, hP, hPQ⟩ := Ideal.exists_minimalPrimes_le (J := Q) hIQ
  refine ⟨P, hP, fun c hc => ?_⟩
  by_contra h
  exact Set.disjoint_left.mp hImage (hPQ hc)
    (Submonoid.mem_map.mpr ⟨c, mem_nonZeroDivisors_of_ne_zero h, rfl⟩)

end ArithmeticCore.AbelianHeights2
