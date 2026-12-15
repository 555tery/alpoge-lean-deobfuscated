/- Reading edition
Combines auxiliary results on Witt expansions and orbit constructions to show that the
specified action on transported orbit lines agrees with renaming their parameters.
-/

import P.NumberFields.O.OrbitLineRenamingCompatibility
import P.NumberFields.T.TeichmullerExpansionModuloPrimePowers
import P.NumberFields.C.CoordinateHyperplaneRepresentation
import P.NumberFields.S.SwappedLineLawProof
import P.NumberFields.L.LevelVectorCoordinateSwap
import P.NumberFields.L.LiftedGeneratorActionBasics
import P.NumberFields.F.FreshFixedCoordinateExists
import P.NumberFields.B.BasisLineRepresentationSupport
import P.NumberFields.P.PrimitiveLineRepresentationRenaming
import P.NumberFields.W.WittCoordinateWordExpansion
import P.NumberFields.S.SwapRenamingWordDuplicate
import P.NumberFields.O.OrbitPointRenamingUnderSwaps
import P.NumberFields.D.DisjointSupportGradingCancellation
import P.NumberFields.R.RenamingPreservesGradingCancellation
import P.NumberFields.S.ShiftedLineCancellationProof

namespace ArithmeticCore.NumberFields
open AuxiliaryEstimates AuxiliaryEstimates.ProjectiveLineIndex

theorem orbit_line_renaming_compat : OrbitLineRenamingCompatibility :=
  orbitLineRenaming_of_inputs swapped_line_law swap_generator_exists liftedGeneratorAction_properties
      exists_fixed_fresh_coordinate basis_lines_supported renaming_line_compatibility
      (supported_teichmuller_words_exist exists_teichmuller_expansion_mod_pow)
    swap_renaming_word_compat renaming_orbit_point_compat coordinate_filtration_renaming supported_step_cancellation
        renaming_preserves_steps shifted_line_cancellation

end ArithmeticCore.NumberFields
