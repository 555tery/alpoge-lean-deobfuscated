/- Reading edition
Proves that any element satisfying a monic equation with i-th coefficient in Jⁿ⁻ⁱ lies in
the radical of J. The proof expands the polynomial evaluation and isolates the leading
power.
-/

module

public import P.AbelianHeights.I.IntegralOverIdealLocalizationStatements

@[expose] public section

namespace ArithmeticCore.AbelianHeights2.Growth4

theorem mem_radical_of_integral_over_ideal : integralOverIdealRadicalStatement := by
  rintro A _ J x ⟨p, hm, hc, he⟩
  refine ⟨p.natDegree, ?_⟩
  rw [Polynomial.eval_eq_sum_range, Finset.sum_range_succ, hm.coeff_natDegree, one_mul] at he
  rw [eq_neg_of_add_eq_zero_right he]
  refine J.neg_mem (J.sum_mem fun i hi => J.mul_mem_right _ ?_)
  exact Ideal.pow_le_self (by simp at hi; omega) (hc i)

end ArithmeticCore.AbelianHeights2.Growth4
