/- Reading edition
Combines independence, support point and level lifting results with the supplied limit
estimates and additional laws to derive the bounded fiber reduction conclusion.
-/

import P.Arithmetic.I.IndependentLevelLawAssembly
import P.Arithmetic.I.IndependentCoordinateRenamingPart2
import P.Arithmetic.D.DisjointRenamingDisplacement
import P.Arithmetic.L.LevelLiftingByDisjointRenamingPart2
import P.Arithmetic.L.LevelMonotonicityAndIteration
import P.Arithmetic.I.IndependentApproximationAndNearFixednessPart2
import P.Arithmetic.N.NearFixednessUnderLabelSymmetryPart2

namespace ArithmeticCore.E.HasBoundedFibers
open ArithmeticCore.E.DegreeCompatible

theorem assemble_bounded_fiber_reductions (hV : wittCoordinateLaws) (hW : limitEstimateLaws) (hR :
    DegreeTransferLaws) : IndependentRenamingLaws :=
  assemble_independent_renaming_laws hV hW hR isWindowWeight.Indep.indep_rename_reduction
      isWindowWeight.Indep.indep_displacement_reduction isWindowWeight.AvoidsZeroDirection.disjoint_move_reduction
      isWindowWeight.LevelStepLifting.level_step_lifting_reduction
    isWindowWeight.Top.level_index_mono_reduction isWindowWeight.Top.functional_bound_of_level_step
        isWindowWeight.PrimePowerApproximation.independent_approximation_reduction
        isWindowWeight.PrimePowerApproximation.inverse_action_transfer_reduction
        isWindowWeight.HasLabelSymmetry.near_fixed_transform_reduction
    isWindowWeight.HasLabelSymmetry.near_fixed_pair_reduction isWindowWeight.HasLabelSymmetry.near_fixed_smul_reduction
        isWindowWeight.HasLabelSymmetry.near_fixed_of_dist_reduction
        isWindowWeight.PrimePowerApproximation.near_fixed_mono_reduction
        isWindowWeight.HasLabelSymmetry.near_fixed_comp_reduction

end ArithmeticCore.E.HasBoundedFibers
