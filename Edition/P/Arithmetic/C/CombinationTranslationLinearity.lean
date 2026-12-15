/- Reading edition
Proves that the weighted combination of vectors each shifted by a fixed multiple of a
lifted level vector equals the combination of the vectors shifted by k times that
multiple.
-/

import P.Arithmetic.P.PreliminaryComparisonPrinciples

open scoped NNReal BigOperators
noncomputable section
namespace ArithmeticCore.E.PreliminaryApproximation
open AuxiliaryTheory AuxiliaryTheory.PrimeCoordinates AuxiliaryTheory.PrimeCoordinates.EquivariantPartitions MetricCone

theorem extract_constant_term : InterpolationConstantSplit := by
  intro p _ _ W _ n j k l η Δ D L c E Z y h hj hc hE hi hy α s
  have hc' : Function.Injective fun i => ((c i : ℤ) : AlgebraicClosure (ZMod p)) := fun i i' e =>
    hc ((algebraMap (ZMod p) (AlgebraicClosure (ZMod p))).injective (by simpa using e))
  have hNondegComp : Uniform2 (reduce2 p j ∘ E) := hE.comp (balanced_reduce hj)
  have hi' : Indep (reduce2 p j ∘ E) Z := hi.mono (fun _ _ e => congrArg (reduce2 p j) e) fun _ _ e => e
  obtain ⟨B, hB, hZ'⟩ := hNondegComp.exists_representative_of_blocks hi'
  have hG := L.good j
  have symmetric2 : EquivariantPolarFamily (complementDigitSum D η l j) := weighted_digit_sum_symmetric fun _ =>
      (isAdmissibleWeight.const 1).sub2 (window_indicator_admissible (p := p) η l).1
  obtain ⟨node, outputNode, on, -⟩ := composeLeft ⟨hG.symmetric2.outputNode _ hNondegComp,
      (hG.symmetric2.eqv.perm_apply_eq_of_fixes_torsion hNondegComp).on hB.ge⟩
    ⟨symmetric2.outputNode _ hNondegComp, (symmetric2.eqv.perm_apply_eq_of_fixes_torsion hNondegComp).on hB.ge⟩
        ((hG.box_complement_and_gram_zero h hNondegComp).1.trans hB.top.symm)
  have keep := eval_int_add_common_opposite p hc' node (fun v => (cancellation_and_gram_of_adapted node
      ⟨hG.symmetric2.outputNode _ hNondegComp, (hG.symmetric2.eqv.perm_apply_eq_of_fixes_torsion hNondegComp).on hB.ge⟩
    ⟨outputNode, on⟩ ((hy v).agreeOff hZ')).1) α s
  simp only [LevelFunction.up, box_comm (α • _), box_comm (((k : ℝ≥0) * α) • _)]
  exact keep

end ArithmeticCore.E.PreliminaryApproximation
