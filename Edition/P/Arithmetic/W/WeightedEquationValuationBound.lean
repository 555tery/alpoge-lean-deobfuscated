/- Reading edition
Shows that any element satisfying an equation predicate of a weighted equation system over
a valuation subring containing the base field has valuation at most one.
-/

import P.Arithmetic.H.HeightBoundReductionChain

namespace ArithmeticCore.ImportedLogarithmicSpecialAck.LocalJacobianIntegrality

open ArithmeticCore.V.SchemeSetting2

theorem valuation_le_one_of_is_equation {k K : Type} [Field k] [Field K] [Algebra k K] {Y : ImportedModel k K}
    (Δ : WeightedEquationSystem Y) (O : ValuationSubring K) (hk : ∀ a : k, algebraMap k K a ∈ O) {j : Fin Δ.count} {z : K}
    (hz : Δ.IsLocalEquationValue O j z) : O.valuation z ≤ 1 := by
  obtain ⟨b, l, hO, hzEq, -⟩ := hz
  rw [hzEq, ValuationSubring.valuation_le_one_iff, MvPolynomial.aeval_def, MvPolynomial.eval₂_eq',
    Finset.sum_div]
  refine sum_mem fun m hm => ?_
  have hSumEqDeg : ∑ i, m i = Δ.deg j := by
    have h := Δ.homogeneous j l (MvPolynomial.mem_support_iff.mp hm)
    simpa [Finsupp.weight_apply, Finsupp.sum_fintype] using h
  rw [← hSumEqDeg, ← Finset.prod_pow_eq_pow_sum, mul_div_assoc, ← Finset.prod_div_distrib]
  simp_rw [← div_pow]
  exact mul_mem (hk _) (prod_mem fun i _ => pow_mem (hO i) _)

end ArithmeticCore.ImportedLogarithmicSpecialAck.LocalJacobianIntegrality
