/- Reading edition
Combines tangent comparison, relation kernels, torsion value heights, evaluation density
and equation hypotheses with a computable level function to derive the integral and Thue
corollaries.
-/

import P.Periods.T.ThetaNullHeightStatements
import P.AdditionalResults.C.ComputableFunctionClosureRules

namespace PeriodLatticeRealization

theorem mainTheorem_of_components {k : ℕ → ℕ → ℕ} (hk : Computable₂ k) (bound : ComputableTangentComparison) (kernel : RelationGradientKernel)
    (hLattice10 : TorsionValueHeightBound) (dense : TorsionEvaluationDensity) (equations : ProjectiveChartBounds k) (computable_height_bound_exists : ComputableHeightBound) : IntegralAndThueCorollaries := by
  intro e C hC2
  obtain ⟨N, c, hN, hc, h⟩ := bound
  obtain ⟨m, r, hm, hd⟩ := computable_height_bound_exists e k
  have main : UniformThetaHeightBound (fun g => N g * (m g (N g) + 1)) fun g d =>
      r g (N g) * (c g (N g * (m g (N g) + 1)) + 1) * d + ((List.range (r g (N g))).map fun n => C n d).sum := fun g =>
    have ⟨a, b, i, t⟩ := h g
    have z := mul_ne_zero a (m g (N g)).succ_ne_zero
    ⟨z, b.mul_right _, hd C hC2 kernel hLattice10 dense equations g _ _ a
      (even_iff_two_dvd.2 ((by norm_num : 2 ∣ 8).trans b)) i (t _ z (dvd_mul_right _ _))⟩
  refine ⟨⟨_, _, main, fun hC g => ?_⟩, fun he hC => ?_⟩
  · exact Computable2.tailComplementSum.add (by fun_prop) (Computable2.tailComplementSum.list_nat_sum (Computable2.tailComplementSum.map (by fun_prop) (hC.comp .snd .fst)))
  · obtain ⟨cm, cr⟩ := hm he hk
    have hCompProd : Computable fun g => N g * (m g (N g) + 1) := Computable2.tailComplementSum.mul hN (Computable2.tailComplementSum.add (cm.comp .id hN) (.const 1))
    have hCompR : Computable fun x : ℕ × ℕ => r x.1 (N x.1) := (cr.comp .id hN).comp .fst
    refine ⟨_, _, hCompProd, ?_, main⟩
    exact Computable2.tailComplementSum.add (Computable2.tailComplementSum.mul (Computable2.tailComplementSum.mul hCompR (Computable2.tailComplementSum.add ((hc.comp .id hCompProd).comp .fst) (.const 1))) .snd)
      (Computable2.tailComplementSum.list_nat_sum (Computable2.tailComplementSum.map (Computable2.tailComplementSum.computable_list_range4 hCompR) (h := fun x n => C n x.2) (hC.comp .snd (Computable.snd.comp .fst))))

end PeriodLatticeRealization
