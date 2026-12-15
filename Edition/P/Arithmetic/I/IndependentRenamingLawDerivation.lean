/- Reading edition
Instantiates the assembly theorem with the individual proofs to derive all independent
renaming laws from the underlying hypotheses and degree transfer laws.
-/

import P.Arithmetic.I.IndependentRenamingLawAssembly
import P.Arithmetic.I.IndependentCoordinateRenaming
import P.Arithmetic.D.DisjointSupportAndCenteredDisplacement
import P.Arithmetic.L.LevelLiftingByDisjointRenaming
import P.Arithmetic.L.LevelMonotonicityAndFunctionalIteration
import P.Arithmetic.I.IndependentApproximationAndNearFixedness
import P.Arithmetic.N.NearFixednessUnderLabelSymmetry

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
