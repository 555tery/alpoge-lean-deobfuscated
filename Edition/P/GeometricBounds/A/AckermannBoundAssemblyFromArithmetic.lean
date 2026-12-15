/- Reading edition
Combines auxiliary parameter estimates, arithmetic lattice estimates and a logarithmic
Wronskian bound to obtain conditional uniform and normalized Ackermann bounds.
-/

import P.GeometricBounds.Q.QuantitativeHeightInequalityAssembly
import P.GeometricBounds.A.AckermannGrowthIterationEstimates
import P.GeometricBounds.C.CurvesAuxiliaryEstimatesBundle
import P.GeometricBounds.M.MainConclusionsAssembly

namespace ArithmeticCore.MilnorWood2.CombinedExplicitBoundsForm
open ArithmeticModel

theorem assemble_ackermann_bounds (p : AuxiliaryParameterEstimates) (s : Preliminaries) (forms2 : LogWronskianValuationBound) :
    (EffectiveTranscendence.MainPeriodSpecializationBound → AckermannUniformBounds) ∧
        (EffectiveTranscendence.MainPeriodBound → AckermannNormalizedBound) :=
  have c := Curves2.slope_one_ingredients
  have h := height_inequalities_hold_above p s finite_place_facts c.baseData14 (c.compareInputs discr_root_formula finite_place_facts
    (good_reduction_reduction discr_root_formula finite_place_facts) c.baseData14 (c.leftInput3 discr_root_formula)
    (c.rightInput3 discr_root_formula) c.comparisonData5) forms2 ack_four_iterate_is_growth tower_bound_le_ack_four_iterate
  ⟨fun v => h.1 v (fun g => ack 16 (g + 5)) eleven_jumps_le_ack_sixteen,
    fun v => h.2 v (fun g => ack 16 (g + 5)) eleven_jumps_le_ack_sixteen⟩

end ArithmeticCore.MilnorWood2.CombinedExplicitBoundsForm
