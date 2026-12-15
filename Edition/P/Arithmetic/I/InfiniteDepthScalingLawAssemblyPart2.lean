/- Reading edition
Bundles Witt coordinate laws, limit estimates, degree compatibility results, window weight
estimates, and further lifting results into the hypotheses for infinite depth scaling.
-/

import P.Arithmetic.I.InfiniteDepthScalingReductionDependencies
import P.Arithmetic.W.WittCoordinateLawAssembly
import P.Arithmetic.L.LimitEstimateLawsFromPrimeLifts
import P.Arithmetic.D.DegreeCompatibilityFromEstablishedLawsPart2
import P.Arithmetic.W.WindowWeightEstimateAssemblyPart2
import P.Arithmetic.A.ArithmeticLatticeEstimateAssembly
import P.Arithmetic.I.IndependentRenamingLawDerivation
import P.Arithmetic.S.SegmentEstimateConclusion
import P.Arithmetic.L.LiftedRuleCriterionAssembly

namespace ArithmeticCore.E.InfiniteDepthScaling

theorem infinite_depth_scaling_laws : InfiniteDepthScalingLaws where
  var := witt_coordinate_laws
  isWellFormed := limit_estimate_laws
  rep := DegreeCompatible.degree_compatibility_transfer_laws
  degree_compatibility_conclusions := DegreeCompatible.degree_compatibility_conclusions
  fib := WindowWeightTheory.window_weight_estimates
  window_weight_conclusion := WindowWeightTheory.window_weight_conclusion
  steps :=
    let ⟨e1, e2, one_le_I_two, hWLowerBound, mk, exists_homogeneous_form2, hMeasureEq2, r1, r2, _, combined_hypotheses⟩ := Preliminaries.arithmetic_lattice_estimates
    ⟨e1, e2, one_le_I_two, hWLowerBound, mk, exists_homogeneous_form2, hMeasureEq2, r1, r2, combined_hypotheses⟩
  patchState := HasBoundedFibers.assemble_bounded_fiber_reductions witt_coordinate_laws limit_estimate_laws DegreeCompatible.degree_compatibility_transfer_laws
  exact := IsAdmissibleZeta.additionLawsExistIff
  cmFieldPropertiesProof := LiftedConstraints.isWindowWeight.rule_system_bound_assembly LiftedConstraints.atomCount_up_le LiftedConstraints.up_false_atom_bounds_and_support LiftedConstraints.up_true_t_atom_bounds_and_support LiftedConstraints.rule_K_atomCount_and_piece_bounds2 LiftedConstraints.isWindowWeight.rule_component_bounds_of_wellFormed

end ArithmeticCore.E.InfiniteDepthScaling
