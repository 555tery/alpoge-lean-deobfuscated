/- Reading edition
Proves that a nonpositive lower bound on coefficient vanishing orders weighted by degree
differences gives the same lower bound for every root of a monic polynomial.
-/

module
public import P.Consequences.T.TruncatedPrimeSumsAndJHeightStatements

@[expose] public section

namespace ArithmeticResults

open StatementData IsDedekindDomain NumberField Real Module UpperHalfPlane Matrix
open scoped MatrixGroups

private lemma order_zero5 {L : Type} [Field L] [NumberField L] (w : HeightOneSpectrum (𝓞 L)) :
    projectiveVanishingOrder w (0 : L) = 0 := by
  simp [projectiveVanishingOrder]

private lemma order_mul10 {L : Type} [Field L] [NumberField L] (w : HeightOneSpectrum (𝓞 L))
    {a b : L} (ha : a ≠ 0) (hb : b ≠ 0) : projectiveVanishingOrder w (a * b) = projectiveVanishingOrder w a +
        projectiveVanishingOrder w b := by
  have ha' : w.valuation L a ≠ 0 := (Valuation.ne_zero_iff _).2 ha
  have hb' : w.valuation L b ≠ 0 := (Valuation.ne_zero_iff _).2 hb
  simp only [projectiveVanishingOrder, map_mul, WithZero.log_mul ha' hb']
  ring

private lemma order_pow4 {L : Type} [Field L] [NumberField L] (w : HeightOneSpectrum (𝓞 L))
    (a : L) (k : ℕ) : projectiveVanishingOrder w (a ^ k) = k * projectiveVanishingOrder w a := by
  simp only [projectiveVanishingOrder, map_pow, WithZero.log_pow, nsmul_eq_mul]
  ring

private lemma valuation_lt_of_vanishing_order_gt {L : Type} [Field L] [NumberField L]
    (w : HeightOneSpectrum (𝓞 L)) {a b : L} (ha : a ≠ 0) (hb : b ≠ 0)
    (h : projectiveVanishingOrder w b < projectiveVanishingOrder w a) : w.valuation L a < w.valuation L b := by
  have ha' : w.valuation L a ≠ 0 := (Valuation.ne_zero_iff _).2 ha
  have hb' : w.valuation L b ≠ 0 := (Valuation.ne_zero_iff _).2 hb
  rw [← WithZero.log_lt_log ha' hb']
  simp only [projectiveVanishingOrder] at h
  omega

theorem monic_root_vanishing_order_ge {L : Type} [Field L] [NumberField L] (w : HeightOneSpectrum (𝓞 L))
    (P : Polynomial L) (hP : P.Monic) (B : ℝ) (hB : B ≤ 0)
    (hc : ∀ k < P.natDegree, ((P.natDegree - k : ℕ) : ℝ) * B ≤ projectiveVanishingOrder w (P.coeff k))
    (x : L) (hx : P.eval x = 0) : B ≤ projectiveVanishingOrder w x := by
  by_contra hlt
  push Not at hlt
  have hx0 : x ≠ 0 := by
    rintro rfl
    rw [order_zero5] at hlt
    push_cast at hlt
    linarith
  have hxNonzeroAux : x ^ P.natDegree ≠ 0 := pow_ne_zero _ hx0
  have hNz2 : w.valuation L (x ^ P.natDegree) ≠ 0 := (Valuation.ne_zero_iff _).2 hxNonzeroAux
  have hsum : P.eval x = ∑ i ∈ Finset.range P.natDegree, P.coeff i * x ^ i + x ^ P.natDegree := by
    rw [Polynomial.eval_eq_sum_range, Finset.sum_range_succ, hP.coeff_natDegree, one_mul]
  have hxd : x ^ P.natDegree = -∑ i ∈ Finset.range P.natDegree, P.coeff i * x ^ i := by
    rw [hsum] at hx
    linear_combination hx
  have key : w.valuation L (∑ i ∈ Finset.range P.natDegree, P.coeff i * x ^ i) <
      w.valuation L (x ^ P.natDegree) := by
    apply Valuation.map_sum_lt _ hNz2
    intro i hi
    rw [Finset.mem_range] at hi
    by_cases h0 : P.coeff i = 0
    · rw [h0, zero_mul, map_zero]
      exact zero_lt_iff.2 hNz2
    · apply valuation_lt_of_vanishing_order_gt w (mul_ne_zero h0 (pow_ne_zero _ hx0)) hxNonzeroAux
      rw [order_mul10 w h0 (pow_ne_zero _ hx0), order_pow4, order_pow4]
      have h1 := hc i hi
      rw [Nat.cast_sub hi.le] at h1
      have hi' : (i : ℝ) < P.natDegree := by exact_mod_cast hi
      have hpos : (0 : ℝ) < P.natDegree - i := by linarith
      have h2 : ((P.natDegree : ℝ) - i) * (projectiveVanishingOrder w x : ℝ) < (P.natDegree - i) * B :=
        mul_lt_mul_of_pos_left hlt hpos
      have h3 : (P.natDegree : ℝ) * (projectiveVanishingOrder w x : ℝ) <
          (projectiveVanishingOrder w (P.coeff i) : ℝ) + i * (projectiveVanishingOrder w x : ℝ) := by
        nlinarith
      exact_mod_cast h3
  rw [hxd, Valuation.map_neg] at key
  exact lt_irrefl _ key

end ArithmeticResults
