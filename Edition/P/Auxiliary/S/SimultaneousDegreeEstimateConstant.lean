/- Reading edition
Combines eventual box, disjoint block and other degree bounds to obtain one nonnegative
constant satisfying all the degree estimates.
-/

module

public import P.Auxiliary.C.ConeDegreeAndLocalHeightEstimates
public import P.Auxiliary.A.AdjustedHeightAndLocalDefectBounds
public import P.Auxiliary.S.SupportDegreeAndReductionDefectBounds
public import P.Auxiliary.C.ConeGenericFiberAdditivity
public import P.Auxiliary.D.DegreeTheoryConeLimitExistence
import P.Auxiliary.M.MidpointSplittingBlockDegree
import P.Auxiliary.E.EventuallyNodeEvaluationBound
import P.Auxiliary.E.EvaluationBoundsFromPrimeValuations
import P.Auxiliary.E.EventuallyValuationPairingLowerBound
import P.Auxiliary.E.EventuallyFourPointAbcBound

@[expose] public section

open Filter
namespace AuxiliaryTheory.DegreeTheory
variable {A : ArithmeticModel} (d : DegreeTheory A)

theorem exists_degreeEstimates : ∃ C, d.DegreeEstimates C := by
  have h : ∀ᶠ C in atTop, d.DegreeEstimates C := by
    filter_upwards [eventually_ge_atTop 0, d.eventually_discretizationBound, d.box_estimate_of_components,
        d.eventually_disjointBlockDegreeBound, d.eventually_evaluation_degree_bound, d.eventually_local_evaluation_bounds,
        d.eventually_good_reduction_bound, d.eventually_nodeEvaluationBound,
      d.eventually_valuationPairingLowerBound, d.eventually_fourPointAbcBound] with C h₀ h₁ h₂ h₃ h₄ h₅ h₆ h₇ h₈ h₉
    exact ⟨h₀, h₁, h₂, h₃, h₄, h₅, h₆, h₇, h₈, h₉⟩
  exact h.exists

end AuxiliaryTheory.DegreeTheory
