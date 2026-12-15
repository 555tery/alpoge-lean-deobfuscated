import RationalAbc.Elimination.BoundedDerivativeOperators
import RationalAbc.Elimination.SingleCoordinateWitt

/-!
# Prime powers of Witt-coordinate derivatives

Project 11, P.M62172. Original mathematics: Alpöge–Anonymous–Claude.
Combine the bounded operator polynomial and the single-coordinate
Frobenius comparison. The full adjacent-level identity is stated for
every derivative order s, not only the first derivative.
-/

open MvPolynomial Finsupp
open RationalAbcReading.WeightedCount RationalAbcReading.WeightedCount.Support
open RationalAbcReading.Auxiliary

noncomputable section
namespace RationalAbcReading.Elimination

variable {p : ℕ} [Fact p.Prime] {ι : Type} [Fintype ι] [DecidableEq ι]
  {dep : ι → ℕ}

-- Project 11 · P.M62172 · w190906.v692861
theorem multiplicative_witt_prime_shift {A : Type} [CommRing A]
    {T : WittCoordinatePolynomial A dep} (hp : (p : A) = 0)
    (h : MultiplicativeWittPolynomial p T) (l : ι) (i s : ℕ)
    (hi : i + 1 < dep l) :
    T.coeff (single (⟨(l, i), Nat.lt_of_succ_lt hi⟩ : WittCoordIdx dep) s) ^ p =
      T.coeff (single (⟨(l, i + 1), hi⟩ : WittCoordIdx dep) s) := by
  nontriviality A
  letI : CharP A p := (CharP.charP_iff_prime_eq_zero Fact.out).mpr hp
  have h1 := coeff_prime_shift h.zero (h.add (Polynomial A))
    (⟨(l, i), Nat.lt_of_succ_lt hi⟩ : WittCoordIdx dep) s
  have h2 := congrArg (Polynomial.coeff · (s * p))
    (eval_singleCoordinate_expand (p := p) (⟨(l, i + 1), hi⟩ : WittCoordIdx dep) p T)
  simp only [Polynomial.coeff_expand_mul (Fact.out : p.Prime).pos] at h2
  exact h1.symm.trans (h2.trans (coeff_restrictToCoordinate _ T s))

-- Project 11 · P.M62172 · w482457 · adapted
-- Restrict the test polynomial to a finite weight space, then forget the restriction.
theorem witt_derivative_prime_shift {K : Type} [Field K] [CharP K p]
    (l : ι) (i s : ℕ) (hi : i + 1 < dep l) :
    wittDerivative p K (single (⟨(l, i), Nat.lt_of_succ_lt hi⟩ : WittCoordIdx dep) s) ^ p =
      wittDerivative p K (single (⟨(l, i + 1), hi⟩ : WittCoordIdx dep) s) := by
  refine LinearMap.ext fun Q => ?_
  obtain ⟨N, hN⟩ := exists_bounded_weight (p := p) Q
  obtain ⟨A, _, _, f, T, _, hT, hcoeff⟩ :=
    bounded_multiplicative_witt_polynomial (p := p) (K := K) (dep := dep) N
  have hp : (p : A) = 0 := by
    rw [← map_natCast (algebraMap K A), CharP.cast_eq_zero, map_zero]
  have hshift := congrArg f (multiplicative_witt_prime_shift hp hT l i s hi)
  rw [map_pow, hcoeff, hcoeff] at hshift
  exact (boundedDerivative_pow_apply _ p ⟨Q, hN⟩).symm.trans
    (by rw [hshift, boundedDerivative_apply])

end RationalAbcReading.Elimination
