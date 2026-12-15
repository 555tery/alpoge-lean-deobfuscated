/- Reading edition
Constructs a ring homomorphism into formal power series using iterated derivations divided
by factorials and verifies multiplicativity by the iterated Leibniz rule.
-/

module
public import P.Arithmetic.R.RationalPolynomialBijectionReductions

@[expose] public section

namespace ArithmeticCore.Deduction2.RationalValues2

namespace DerivationTaylorHomExists

open Finset

variable {K : Type} [Field K] [CharZero K] (D : Derivation ℚ K K)

theorem iterate_mul_leibniz2 (a b : K) (n : ℕ) :
    D^[n] (a * b) = ∑ ij ∈ antidiagonal n, (n.choose ij.1 : K) * (D^[ij.1] a * D^[ij.2] b) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Function.iterate_succ_apply', ih, Finset.sum_antidiagonal_choose_succ_mul
      (fun i j => D^[i] a * D^[j] b), map_sum, ← sum_add_distrib]
    refine sum_congr rfl fun ij hij => ?_
    rw [Finset.HasAntidiagonal.mem_antidiagonal] at hij
    have hc : (n.choose ij.2 : K) = n.choose ij.1 := by
      rw [← hij, Nat.choose_symm_add]
    rw [hc, Derivation.leibniz, Derivation.leibniz, Derivation.map_natCast]
    simp only [smul_eq_mul, Function.iterate_succ_apply']
    ring

theorem iterate_derivation_succ_one2 (n : ℕ) : D^[n + 1] 1 = 0 := by
  rw [Function.iterate_succ_apply, Derivation.map_one_eq_zero]
  exact Function.iterate_fixed (map_zero D) n

noncomputable def taylorHom2 : K →+* PowerSeries K where
  toFun z := PowerSeries.mk fun n => D^[n] z / n.factorial
  map_one' := by
    ext n
    rw [PowerSeries.coeff_mk, PowerSeries.coeff_one]
    rcases n with _ | n
    · simp
    · simp [iterate_derivation_succ_one2]
  map_mul' a b := by
    ext n
    rw [PowerSeries.coeff_mk, PowerSeries.coeff_mul, iterate_mul_leibniz2, sum_div]
    refine sum_congr rfl fun ij hij => ?_
    rw [Finset.HasAntidiagonal.mem_antidiagonal] at hij
    simp only [PowerSeries.coeff_mk]
    have h := Nat.add_choose_mul_factorial_mul_factorial ij.1 ij.2
    rw [← Nat.choose_symm_add, hij] at h
    have hc : (n.choose ij.1 : K) ≠ 0 := by exact_mod_cast (Nat.choose_pos (by omega)).ne'
    have h' : (n.factorial : K) = n.choose ij.1 * ij.1.factorial * ij.2.factorial := by
      exact_mod_cast h.symm
    rw [h']
    field_simp
  map_zero' := by
    ext n
    simp [Function.iterate_fixed (map_zero D)]
  map_add' a b := by
    ext n
    simp [add_div]

end DerivationTaylorHomExists

theorem derivation_taylor_hom_exists : DerivationTaylorHomExists := fun _ _ _ D =>
  ⟨DerivationTaylorHomExists.taylorHom2 D, fun _ _ => by simp [DerivationTaylorHomExists.taylorHom2]⟩

end ArithmeticCore.Deduction2.RationalValues2
