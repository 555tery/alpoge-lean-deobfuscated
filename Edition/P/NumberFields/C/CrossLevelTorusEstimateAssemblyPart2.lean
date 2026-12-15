/- Reading edition
Combines compatibility of opposite filtrations, cancellation for their sums and the lower
grading filtration bound to establish cross-level torus approximation.
-/

import P.NumberFields.C.CrossLevelFiltrationEstimatesPart2
import P.NumberFields.O.OppositeTorusActionComparisonPart2

open Filter
noncomputable section
namespace ArithmeticCore.NumberFields.AuxiliaryEstimates
open AuxiliaryTheory AuxiliaryTheory.EffectiveMixedShimuraModelForm MetricCone AuxiliaryTheory.CoordinateModels ArithmeticCore.NumberFields

theorem cross_level_torus_approx_of_bounds (comm : CrossLevelOppositeCompatibility) (eval_pairing_cancels : CrossLevelSumCancellation) (agreeOn : LowerGradingFiltrationBound) : CrossLevelTorusApproximation := by
  intro p _ _ W _ Dg S U lam m hU hI ok o ho ι c t hTCond N N' hc hReductionBound hunif hNSpec hNBound hDivMulLe hNPrimeAux
  obtain ⟨c', hc'⟩ := agreeOn p W Dg S U lam m hU hI ok o ho ι c hTCond N' hc hReductionBound hunif hDivMulLe hNPrimeAux
  have hC := comm p W Dg S U lam m hU hI ok o ho ι N N' hNSpec hNBound hDivMulLe hNPrimeAux
  have hk := eval_pairing_cancels p W Dg S U lam m hU hI ok o ho ι c hTCond N N' hc hReductionBound hunif hNSpec hNBound hDivMulLe hNPrimeAux
  refine ⟨c' + c', hc'.mono fun D hD => ?_⟩
  have e : inverseFrobeniusUnit D t⁻¹ = (inverseFrobeniusUnit D t)⁻¹ := by simp [inverseFrobeniusUnit]
  rw [e]
  exact AuxLemmas10.inverse_torus_approx_of_cancellation (Fact.out : p.Prime).ne_zero hC hk hD (inverseFrobeniusUnit D t)

end ArithmeticCore.NumberFields.AuxiliaryEstimates
