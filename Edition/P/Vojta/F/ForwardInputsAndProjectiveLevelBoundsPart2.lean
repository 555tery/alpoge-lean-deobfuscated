/- Reading edition
Assembles the preliminary forward step inputs and applies growth comparisons to obtain
bounds at projective levels six and three.
-/

import P.Vojta.P.ProjectiveEstimateAssemblyPart2
import P.Vojta.F.ForwardStepMultipointWittVanishing
import P.Vojta.I.IntegerPolynomialCoefficientSizeBounds
import P.Vojta.E.ExplicitPrimeSelectionGrowthReductionPart2
import P.Vojta.D.DegreeOneHeightDescent
import P.Vojta.P.PerturbationLiftConstantBound
import P.Vojta.F.ForwardStepWeightTransferPart2
import P.Vojta.I.IteratedGrowthPowerBounds
import P.Vojta.B.BaseGrowthIterationEstimates
import P.Vojta.H.HeightBoundsForPolynomialQuotients
import P.Vojta.W.WeightedRootSumsToWittChartIdentities
import P.Vojta.I.InputStepSpecialization
import P.Vojta.Q.QuantitativeInputsAssembly
import P.Vojta.D.DenominatorProductGrowthBound
import P.Vojta.Q.QuarticResidueRepresentatives
import P.Vojta.I.IndependenceToDegreeOneHeightPart2
import P.Vojta.S.SmallResiduesAfterGrowthStep
import P.Vojta.S.SimpleRootWeightGrowth
import P.Vojta.S.SmallDeterminantBasisFromIndependence
import P.Vojta.H.HouseBoundsForSpecialization
import P.Vojta.W.WittVanishingToExplicitIndependence
import P.Vojta.B.BoundedDegreeOneRepresentation
import P.Vojta.W.WeightedWittRootSumsFromSimpleRoots
import P.Vojta.N.NewtonPowerSumUniversalPolynomials
import P.Vojta.P.PrimeSelectionToWittVanishing
import P.Arithmetic.E.ExplicitAbcAndPrimeSelectionBoundsPart2
import P.Arithmetic.N.NumberFieldVanishingReductionAssembly
import P.Vojta.A.AuxiliaryHeightTransferProof

namespace ArithmeticCore.V.FourPointHypotheses
open ArithmeticCore.V.Vojta ArithmeticCore.V.Vojta.TransferCertificate

theorem forward_step_inputs : ArithmeticBoundInputs :=
  ⟨ArithmeticBoundInputs.quotient_height_bound_of_forward_step, ArithmeticBoundInputs.specialization_height_bound_step, ArithmeticBoundInputs.reduced_representative_after_forward_step,
    ArithmeticBoundInputs.short_relation_bound_after_forward_step, ArithmeticBoundInputs.multipoint_witt_vanishing_after_forward_step, ArithmeticBoundInputs.witt_membership_bound,
    ArithmeticBoundInputs.unit_adjustment_bound_after_forward_step, ArithmeticBoundInputs.degree_one_representation_step, ArithmeticBoundInputs.power_sum_polynomial_exists_after_step,
    ArithmeticBoundInputs.main_statement_holds2, ArithmeticBoundInputs.witt_perturbation_family_of_forward_step, ArithmeticBoundInputs.degree_one_period_input⟩

theorem unconditional_level_six_bound (a : ℕ) : PeriodTransferBound a (importedProjectiveLevelBound a 6) fun _ => True := by
  have up : ∀ i j, i < j → ForwardStep a (importedProjectiveLevelBound a i) (importedProjectiveLevelBound a j) := fun _ _ h => forward_step_projective_level_of_lt growth_properties h
  have leaf : ∀ {P}, holdsAfterForwardStep P → ∀ j, P (importedProjectiveLevelBound a (j + 1)) := fun h j => h a _ _ (up 0 _ j.succ_pos)
  have hLevelAddBound : ∀ b Q, importedProjectiveLevelBound a 2 (b + Q) ≤ (Q + 2) ^ importedProjectiveLevelBound a 2 b := fun b Q => by
    have := iterated_base_growth_add_bound a (9 ^ 2 - 1) b Q
    rwa [Nat.sub_add_cancel (by norm_num)] at this
  have s := forward_step_inputs
  have wi := prime_selection_to_witt_vanishing a _ _ (up 1 2 (by norm_num))
    (leaf (prime_selection_reduction PrimeBounds.uniform_selection number_field_vanishing_reduction) 0)
  have st := vanishing_to_explicit_independence a _ _ (up 2 3 (by norm_num)) hLevelAddBound wi (leaf s.algebra 1) (leaf s.short 1)
    (leaf s.specializationHeight 1)
  have hMergeStep := denominator_product_bound2 a _ _ (up 3 4 (by norm_num)) (leaf s.wittMembership 2) (leaf s.specializationHeight 2) st
  have hMergeStepUp := independence_to_degree_one_height a _ _ (up 4 5 (by norm_num)) hMergeStep (leaf s.merge 3) (leaf s.jacobianMatrix 3)
    (leaf s.input 3) (leaf s.specializationHeight 3) (leaf s.height 3)
  have hBaseStep := simple_root_weight_step a _ _ (up 0 1 (by norm_num))
  have de := weighted_root_sum_to_chart_transfer a _ _ (up 2 5 (by norm_num))
    (simple_root_to_weighted_root_sum a _ _ (up 1 2 (by norm_num)) hBaseStep)
  exact degree_one_to_general_height auxiliary_height_transfer a _ _ (up 5 6 (by norm_num)) (leaf s.weights 4) (leaf s.base 4) de hMergeStepUp

theorem elimination_bound_at_level_three (clear : WittConstruction.HomogeneousClearing) (elim : PolynomialElimination.Elimination) (a : ℕ) :
    BoundedFrobeniusDerivativeRepresentation a (importedProjectiveLevelBound a 3) :=
  elimination_reduction clear elim a _ _ (forward_step_projective_level_of_lt (i := 0) growth_properties)

end ArithmeticCore.V.FourPointHypotheses
