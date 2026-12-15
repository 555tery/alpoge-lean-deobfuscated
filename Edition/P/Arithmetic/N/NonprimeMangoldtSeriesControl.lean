/- Reading edition
Bounds the von Mangoldt Dirichlet series restricted to nonprime indices uniformly for real
exponents above one by comparison with its convergent series at one.
-/

module
public import P.Arithmetic.S.SquarefreePrimeSieveHypotheses

@[expose] public section

noncomputable section
namespace ArithmeticCore.PolynomialValues2

namespace NonprimeMangoldtSeriesBound

def nonprimeMangoldt (n : ℕ) : ℝ := if n.Prime then 0 else ArithmeticFunction.vonMangoldt n

theorem nonprime_mangoldt_nonneg (n : ℕ) : 0 ≤ nonprimeMangoldt n := by
  unfold nonprimeMangoldt
  split_ifs
  · exact le_rfl
  · exact ArithmeticFunction.vonMangoldt_nonneg

theorem summable_nonprime_mangoldt_div : Summable fun n : ℕ => nonprimeMangoldt n / (n : ℝ) := by
  have h := ArithmeticFunction.vonMangoldt.summable_residueClass_non_primes_div (q := 1) (0 : ZMod 1)
  convert h using 2 with n
  unfold nonprimeMangoldt
  congr 1
  split_ifs
  · rfl
  · simp [ArithmeticFunction.vonMangoldt.residueClass, Subsingleton.elim (n : ZMod 1) 0]

theorem nonprimeMangoldt_div_rpow_nonneg (x : ℝ) (n : ℕ) : 0 ≤ nonprimeMangoldt n / (n : ℝ) ^ x :=
  div_nonneg (nonprime_mangoldt_nonneg n) (Real.rpow_nonneg (Nat.cast_nonneg n) x)

theorem nonprimeMangoldt_div_rpow_le_div (x : ℝ) (hx : 1 ≤ x) (n : ℕ) :
    nonprimeMangoldt n / (n : ℝ) ^ x ≤ nonprimeMangoldt n / (n : ℝ) := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp [nonprimeMangoldt]
  · have h1 : (1 : ℝ) ≤ n := by exact_mod_cast hn
    have hpos : (0 : ℝ) < n := by exact_mod_cast hn
    apply div_le_div_of_nonneg_left (nonprime_mangoldt_nonneg n) hpos
    calc (n : ℝ) = (n : ℝ) ^ (1 : ℝ) := (Real.rpow_one _).symm
      _ ≤ (n : ℝ) ^ x := Real.rpow_le_rpow_of_exponent_le h1 hx

end NonprimeMangoldtSeriesBound

open NonprimeMangoldtSeriesBound in
theorem nonprime_mangoldt_series_bound : NonprimeMangoldtSeriesBound := by
  refine ⟨∑' n : ℕ, nonprimeMangoldt n / (n : ℝ), fun x hx => ?_⟩
  have hs : Summable fun n : ℕ => nonprimeMangoldt n / (n : ℝ) ^ x :=
    Summable.of_nonneg_of_le (nonprimeMangoldt_div_rpow_nonneg x) (nonprimeMangoldt_div_rpow_le_div x hx.le)
        summable_nonprime_mangoldt_div
  exact ⟨hs, hs.tsum_le_tsum (nonprimeMangoldt_div_rpow_le_div x hx.le) summable_nonprime_mangoldt_div⟩

end ArithmeticCore.PolynomialValues2
