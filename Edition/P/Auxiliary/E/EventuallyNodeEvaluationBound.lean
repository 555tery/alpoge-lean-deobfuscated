/- Reading edition
Proves that the node evaluation bound holds eventually for all sufficiently large
threshold parameters in a degree-theory context.
-/

module

public import P.Auxiliary.S.SupportDegreeAndReductionDefectBounds
import P.Auxiliary.P.PrimeDefectBoundsForSupportFibers

@[expose] public section

open MeasureTheory Filter Topology
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace AuxiliaryTheory
open MetricCone CompleteCATZeroSpace
namespace DegreeTheory
variable {A : ArithmeticModel} (d : DegreeTheory A)

theorem eventually_nodeEvaluationBound : ∀ᶠ C in atTop, d.NodeEvaluationBound C := by
  obtain ⟨C₀, h₀, hCSpec⟩ := ((eventually_ge_atTop 0).and d.eventually_section_degree_defect_bound).exists
  filter_upwards [eventually_ge_atTop (16 * C₀ + 416)] with C hC k E p hp
  exact ⟨ArithmeticModel.finite_basic_h_fiber_of_ne_zero E.toData2 E.fin (PrimeDefects2.cast_coprime_pair_ne_zero ℚ hp),
      PrimeDefects2.fiber_degree_and_reduction_error_bound d E h₀ hCSpec hC hp⟩

end DegreeTheory
end AuxiliaryTheory
