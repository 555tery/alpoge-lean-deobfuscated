import Mathlib.Algebra.MvPolynomial.PDeriv
import Mathlib.FieldTheory.Perfect
import Mathlib.Algebra.CharP.Lemmas
import Mathlib.Algebra.CharP.Algebra
import Mathlib.Algebra.Group.Irreducible.Lemmas

/-!
# Frobenius obstruction to irreducibility

Project 11, P.M55106 and P.M82888.
Original mathematics: Alpöge–Anonymous–Claude.

These are the commutative-polynomial ingredients of the level-zero
derivative argument. Over a perfect field of prime characteristic, a
polynomial whose partial derivatives all vanish is a p-th power.
The Witt-derivative power identity and the passage to ordinary partial
derivatives are separate obligations, not asserted in this module.
-/

open MvPolynomial Finsupp
noncomputable section
namespace RationalAbcReading.Elimination

-- Project 11 · P.M82888 · lines 39–46 · adapted
theorem dvd_exponent_of_pderiv_zero {p : ℕ} {σ K : Type} [Field K] [CharP K p]
    {y : σ} {Q : MvPolynomial σ K} (h : pderiv y Q = 0)
    {a : σ →₀ ℕ} (ha : a ∈ Q.support) : p ∣ a y := by
  rcases Nat.eq_zero_or_pos (a y) with h0 | h0
  · rw [h0]; exact dvd_zero p
  have hle : Finsupp.single y 1 ≤ a := Finsupp.single_le_iff.2 h0
  have hc := coeff_pderiv (i := y) Q (a - Finsupp.single y 1)
  rw [h, tsub_add_cancel_of_le hle, Finsupp.tsub_apply, Finsupp.single_eq_same, ← Nat.cast_succ,
    Nat.succ_eq_add_one, Nat.sub_add_cancel h0] at hc
  exact (CharP.cast_eq_zero_iff K p _).1 ((mul_eq_zero.1 hc.symm).resolve_left (MvPolynomial.mem_support_iff.1 ha))

-- Project 11 · P.M55106 · lines 9–20 · adapted
theorem exists_frobenius_root_of_dvd_exponents {p : ℕ} [Fact p.Prime] {σ K : Type}
    [Field K] [CharP K p] [PerfectRing K p]
    (F : MvPolynomial σ K) (h : ∀ a ∈ F.support, ∀ v, p ∣ a v) :
    ∃ G : MvPolynomial σ K, G ^ p = F := by
  classical
  refine ⟨∑ a ∈ F.support, monomial (a.mapRange (· / p) (Nat.zero_div p)) ((frobeniusEquiv K p).symm (F.coeff a)), ?_⟩
  letI : CharP (MvPolynomial σ K) p := charP_of_injective_ringHom (f := C) C_injective p
  rw [sum_pow_char]
  conv_rhs => rw [F.as_sum]
  refine Finset.sum_congr rfl fun a ha => ?_
  have ha' : p • a.mapRange (· / p) (Nat.zero_div p) = a := by
    ext v
    simp [Nat.mul_div_cancel' (h a ha v)]
  rw [monomial_pow, ha', ← frobenius_def, frobenius_apply_frobeniusEquiv_symm]

-- Project 11 · P.M55106 · lines 33–36 · adapted
theorem irreducible_has_nonzero_partial {p : ℕ} [Fact p.Prime] {σ K : Type}
    [Field K] [CharP K p] [PerfectRing K p]
    (F : MvPolynomial σ K) (hF : Irreducible F) :
    ∃ v : σ, pderiv v F ≠ 0 := by
  by_contra h
  push Not at h
  have hdvd : ∀ a ∈ F.support, ∀ v, p ∣ a v :=
    fun a ha v => dvd_exponent_of_pderiv_zero (h v) ha
  obtain ⟨G, rfl⟩ := exists_frobenius_root_of_dvd_exponents F hdvd
  exact not_irreducible_pow (Fact.out : p.Prime).one_lt.ne' hF

end RationalAbcReading.Elimination
