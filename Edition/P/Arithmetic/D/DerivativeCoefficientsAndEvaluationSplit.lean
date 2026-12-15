/- Reading edition
Expresses iterated partial derivative coefficients through shifted exponents and separates
polynomial evaluation into a distinguished monomial and two sums grouped by first
exponent.
-/

module
public import P.Arithmetic.P.PolynomialValueSetsOnIntegerLattice

@[expose] public section

noncomputable section
namespace ArithmeticCore.Deduction2.BinaryValues2

namespace BoxSeparation

open MvPolynomial

theorem exists_coeff_iterate_pderiv_zero_eq_mul (n : ℕ) (F : MvPolynomial (Fin 2) ℝ) (m : Fin 2 →₀ ℕ) :
    ∃ r : ℝ, r ≠ 0 ∧ ((pderiv 0)^[n] F).coeff m = F.coeff (m + Finsupp.single 0 n) * r := by
  induction n generalizing F with
  | zero => exact ⟨1, one_ne_zero, by simp⟩
  | succ n ih =>
    obtain ⟨r, hr, hcoeff⟩ := ih (pderiv 0 F)
    refine ⟨((((m + Finsupp.single 0 n : Fin 2 →₀ ℕ) 0 : ℕ) : ℝ) + 1) * r,
      mul_ne_zero (by positivity) hr, ?_⟩
    rw [Function.iterate_succ_apply, hcoeff, coeff_pderiv, add_assoc, ← Finsupp.single_add]
    ring

theorem eval_eq_sum_support_coeff_mul_pow (h : MvPolynomial (Fin 2) ℝ) (s t : ℝ) :
    eval ![s, t] h = ∑ m ∈ h.support, h.coeff m * s ^ m 0 * t ^ m 1 := by
  rw [eval_eq']
  refine Finset.sum_congr rfl fun m _ => ?_
  simp only [Fin.prod_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one]
  ring

theorem eval_split_term_and_first_exponent (h : MvPolynomial (Fin 2) ℝ) {m₀ : Fin 2 →₀ ℕ} (hm₀ : m₀ ∈ h.support) (s t : ℝ) :
    eval ![s, t] h = h.coeff m₀ * s ^ m₀ 0 * t ^ m₀ 1 +
      ∑ m ∈ (h.support.erase m₀).filter (fun m => m 0 = 0), h.coeff m * t ^ m 1 +
      ∑ m ∈ (h.support.erase m₀).filter (fun m => ¬ m 0 = 0), h.coeff m * s ^ m 0 * t ^ m 1 := by
  have hFilterEq : ∑ m ∈ (h.support.erase m₀).filter (fun m => m 0 = 0),
      h.coeff m * s ^ m 0 * t ^ m 1 =
      ∑ m ∈ (h.support.erase m₀).filter (fun m => m 0 = 0), h.coeff m * t ^ m 1 :=
    Finset.sum_congr rfl fun m hm => by rw [(Finset.mem_filter.1 hm).2, pow_zero, mul_one]
  rw [eval_eq_sum_support_coeff_mul_pow, ← Finset.add_sum_erase _ _ hm₀,
    ← Finset.sum_filter_add_sum_filter_not _ (fun m => m 0 = 0), hFilterEq, add_assoc]

end BoxSeparation

end ArithmeticCore.Deduction2.BinaryValues2
