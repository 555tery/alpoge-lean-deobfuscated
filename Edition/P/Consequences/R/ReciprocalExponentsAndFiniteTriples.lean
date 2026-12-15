/- Reading edition
Specializes a finiteness hypothesis to unit coefficients and shows that three exponents at
least three have reciprocal sum below one unless all equal three.
-/

module
public import P.Consequences.A.AbcCorollaryBoundsAndImplications
import Mathlib.NumberTheory.FLT.Three

public section

namespace ArithmeticResults

private lemma reciprocal_sum_lt_one_of_not_all_three {p q r : ℕ} (hp : 3 ≤ p) (hq : 3 ≤ q) (hr : 3 ≤ r)
    (h : ¬(p = 3 ∧ q = 3 ∧ r = 3)) : (1 : ℚ) / p + 1 / q + 1 / r < 1 := by
  have bound {n : ℕ} (hn : 3 ≤ n) : (1 : ℚ) / n ≤ 1 / 3 := by
    gcongr
    exact_mod_cast hn
  have bound' {n : ℕ} (hn : 4 ≤ n) : (1 : ℚ) / n ≤ 1 / 4 := by
    gcongr
    exact_mod_cast hn
  rcases (by omega : 4 ≤ p ∨ 4 ≤ q ∨ 4 ≤ r) with h4 | h4 | h4
  · linarith [bound' h4, bound hq, bound hr]
  · linarith [bound hp, bound' h4, bound hr]
  · linarith [bound hp, bound hq, bound' h4]

theorem finite_triples_of_unit_coefficients : HighPowerSumFiniteOfFermatCatalan := by
  intro hFAuxiliary
  refine ((hFAuxiliary 1 1 1 one_ne_zero one_ne_zero one_ne_zero).preimage
    (f := fun t : ℕ × ℕ × ℕ => ((t.1 : ℤ), (t.2.1 : ℤ), (t.2.2 : ℤ))) ?_).subset ?_
  · intro a _ b _ h
    simp_all [Prod.ext_iff]
  rintro _ ⟨x, y, z, p, q, r, hx, hy, hz, hp, hq, hr, hg, he, rfl⟩
  refine ⟨x, y, z, p, q, r, by omega, by omega, by omega, ?_, by simp [hx.ne', hy.ne', hz.ne'],
    by simpa [Int.gcd_natCast_natCast] using hg, by simp only [one_mul]; exact_mod_cast he,
    by simp⟩
  by_cases h3 : p = 3 ∧ q = 3 ∧ r = 3
  · obtain ⟨rfl, rfl, rfl⟩ := h3
    exact absurd he (fermatLastTheoremThree x y z hx.ne' hy.ne' hz.ne')
  · exact reciprocal_sum_lt_one_of_not_all_three hp hq hr h3

end ArithmeticResults
