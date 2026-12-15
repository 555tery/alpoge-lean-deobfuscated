/- Reading edition
Argues by contradiction, using fibre interpolation of integer points, to assemble a step
whose precise hypotheses are given by predicates defined elsewhere in the library.
-/

import P.Hyperbolicity.P.PeriodBoundsAndValuationContradiction
import P.Hyperbolicity.R.ReducedTensorProductsInCharacteristicZero

open ArithmeticCore.Hyperbolic2.PeriodValuationObstruction

namespace ArithmeticCore.Hyperbolic2

theorem interpolation_contradiction_step : PenultimateConsequenceStep := by
  intro hD k K κ ι _ _ _ _ _ _ _ n ξ t Δ Z c F G B hBInput hc hB a1 O hO
  classical
  by_contra hNonzero
  push Not at hNonzero
  obtain ⟨a0, -, ha0⟩ := Finset.exists_max_image Finset.univ (fun a => O.valuation (evalPolynomialAtParams ξ t (F a)))
    ⟨a1, Finset.mem_univ _⟩
  obtain ⟨someIndex⟩ := ‹Nonempty κ›
  have hlt : ∀ j, O.valuation (evalPolynomialAtParams ξ t (G j)) < O.valuation (evalPolynomialAtParams ξ t (F a0)) :=
    fun j => (hNonzero j).trans_le (ha0 a1 (Finset.mem_univ _))
  have hValFracNe : O.valuation (evalPolynomialAtParams ξ t (F a0)) ≠ 0 := ne_bot_of_gt (hlt someIndex)
  have hFracNe : evalPolynomialAtParams ξ t (F a0) ≠ 0 := fun h0 => hValFracNe (by rw [h0, map_zero])
  refine false_of_period_bound_and_valuations hD (fun B _ _ _ _ => isReduced_complex_tensor_finiteType k B) hBInput hc hB O hO a0 hFracNe
    (fun a => ?_) (fun j => ?_)
  · rw [← O.valuation_le_one_iff, map_div₀]
    exact div_le_one_of_le₀ (ha0 a (Finset.mem_univ _)) zero_le
  · rw [map_div₀]
    exact (div_lt_one₀ (pos_iff_ne_zero.2 hValFracNe)).2 (hlt j)

end ArithmeticCore.Hyperbolic2
