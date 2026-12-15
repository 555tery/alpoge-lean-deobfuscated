import RationalAbc.Elimination.SingleCoordinateWitt

/-!
# Frobenius shifts for multiplicative Witt polynomials

Project 11, P.M62172:16–18,39–53.
Original mathematics: Alpöge–Anonymous–Claude.

A polynomial whose evaluation respects Witt addition has coefficients
whose p-th powers shift by one Witt level, and whose last-level
coefficients of positive degree have zero p-th power.
These are the commutative-coefficient lemmas preceding the passage to
the finite-dimensional algebra of derivative operators. The latter
passage is not asserted here.
-/

open MvPolynomial Finsupp
open RationalAbcReading.WeightedCount RationalAbcReading.WeightedCount.Support
open RationalAbcReading.Auxiliary
noncomputable section
namespace RationalAbcReading.Elimination

variable {p : ℕ} [Fact p.Prime] {ι : Type} [Fintype ι] [DecidableEq ι] {dep : ι → ℕ}

-- Project 11 · P.M62172 · lines 16–18
variable (p) in
structure WittMultiplicativePolynomial {A : Type} [CommRing A]
    (T : WittCoordinatePolynomial A dep) : Prop where
  zero : constantCoeff T = 1
  add : ∀ (S : Type) [CommRing S] [Algebra A S] (x y : WittFamily p ι S),
    evalWitt A dep (x + y) T = evalWitt A dep x T * evalWitt A dep y T

variable {A : Type} [CommRing A] {T : WittCoordinatePolynomial A dep}

-- Project 11 · P.M62172 · lines 39–46
theorem WittMultiplicativePolynomial.coeff_frobenius_shift
    (hp : (p : A) = 0) (h : WittMultiplicativePolynomial p T)
    (l : ι) (i s : ℕ) (hi : i + 1 < dep l) :
    T.coeff (Finsupp.single ⟨(l, i), by dsimp only; omega⟩ s) ^ p =
      T.coeff (Finsupp.single ⟨(l, i + 1), hi⟩ s) := by
  nontriviality A
  have : CharP A p := (CharP.charP_iff_prime_eq_zero Fact.out).mpr hp
  have h1 := coeff_prime_shift h.zero (h.add _) ⟨(l, i), Nat.lt_of_succ_lt hi⟩ s
  have h2 := congrArg (Polynomial.coeff · (s * p))
    (eval_singleCoordinate_expand (p := p) ⟨(l, i + 1), hi⟩ p T)
  simp only [Polynomial.coeff_expand_mul (Fact.out : p.Prime).pos] at h2
  exact h1.symm.trans (h2.trans (coeff_restrictToCoordinate ⟨(l, i + 1), hi⟩ T s))

-- Project 11 · P.M62172 · lines 48–53
theorem WittMultiplicativePolynomial.coeff_top_frobenius_zero
    (hp : (p : A) = 0) (h : WittMultiplicativePolynomial p T)
    (v : WittCoordIdx dep) (hv : v.1.2 + 1 = dep v.1.1) {s : ℕ}
    (hs : s ≠ 0) : T.coeff (Finsupp.single v s) ^ p = 0 := by
  nontriviality A
  have : CharP A p := (CharP.charP_iff_prime_eq_zero Fact.out).mpr hp
  rw [← coeff_prime_shift h.zero (h.add _), hv, eval_above_depth,
    Polynomial.algebraMap_apply, Polynomial.coeff_C_of_ne_zero
      (mul_ne_zero hs (Fact.out : p.Prime).ne_zero)]

end RationalAbcReading.Elimination
