import RationalAbc.Elimination.WittRepresentationPrimeShift
import RationalAbc.Elimination.FirstDerivativeOriginal
import RationalAbc.Elimination.FrobeniusObstruction

/-!
# Iterated prime shifts and a nonzero level-zero derivative

Project 11, P.M82888:74–78 and P.M55106:22–36.
Original mathematics: Alpöge–Anonymous–Claude.

Use the source's induction on the Witt level and its contradiction
from vanishing partial derivatives and the Frobenius root. The
adjacent prime shift is supplied by the preceding original module.
-/

open MvPolynomial Finsupp
open RationalAbcReading.WeightedCount RationalAbcReading.WeightedCount.Support
open RationalAbcReading.Auxiliary RationalAbcReading.Certificates

noncomputable section
namespace RationalAbcReading.Elimination

-- Project 11 · P.M82888 · w197727
theorem witt_derivative_iterated_prime_shift
    {p : ℕ} [Fact p.Prime] {ι : Type} [Fintype ι] [DecidableEq ι]
    {dep : ι → ℕ} {K : Type} [Field K] [CharP K p] [Infinite K]
    (l : ι) (h0 : 0 < dep l) (i : ℕ) (hi : i < dep l) :
    wittDerivative p K (Finsupp.single (⟨(l, 0), h0⟩ : WittCoordIdx dep) 1) ^ p ^ i =
      wittDerivative p K (Finsupp.single (⟨(l, i), hi⟩ : WittCoordIdx dep) 1) := by
  induction i with
  | zero => rw [pow_zero, pow_one]
  | succ i ih =>
    rw [pow_succ, pow_mul, ih (by omega), witt_derivative_prime_shift l i 1 hi]

-- Project 11 · P.M55106 · w336557 (the predicate w263877 unfolded)
theorem irreducible_has_nonzero_levelZero_derivative
    (p : ℕ) [Fact p.Prime] (K : Type) [Field K] [IsAlgClosed K] [CharP K p]
    (r n : ℕ) (F : WittCoordinatePolynomial K (constantDepth r n))
    (hF : Irreducible F) :
    ∃ v : WittCoordIdx (constantDepth r n), v.1.2 = 0 ∧
      wittDerivative p K (Finsupp.single v 1) F ≠ 0 := by
  by_contra h
  push Not at h
  have hD : ∀ v : WittCoordIdx (constantDepth r n),
      wittDerivative p K (Finsupp.single v 1) F = 0 := by
    rintro ⟨⟨l, j⟩, hj⟩
    have h0 : 0 < constantDepth r n l := by dsimp only at hj; omega
    obtain ⟨k, hk⟩ := Nat.exists_eq_succ_of_ne_zero
      (pow_ne_zero j (Fact.out : p.Prime).ne_zero)
    have hz : wittDerivative p K
        (Finsupp.single (⟨(l, 0), h0⟩ : WittCoordIdx (constantDepth r n)) 1) F = 0 :=
      h _ rfl
    rw [← witt_derivative_iterated_prime_shift l h0 j hj, hk, pow_succ, Module.End.mul_apply]
    erw [hz, map_zero]
  have hdvd : ∀ a ∈ F.support, ∀ v, p ∣ a v := fun a ha v =>
    dvd_exponent_of_pderiv_zero
      (partial_zero_of_first_derivatives_zero (p := p) (fun u _ => hD u) v rfl) ha
  obtain ⟨G, rfl⟩ := exists_frobenius_root_of_dvd_exponents F hdvd
  exact not_irreducible_pow (Fact.out : p.Prime).one_lt.ne' hF

end RationalAbcReading.Elimination
