/- Reading edition
Combines a collection of intermediate estimates into a single result and derives the
auxiliary hypothesis used in the uniform estimate.
-/

import P.NumberFields.P.PrimePowerLiftsToFrobeniusData
import P.NumberFields.W.WittFrameCompletionAndFiltrationLimits
import P.NumberFields.W.WittSpecialLinearGenerationCopy
import P.NumberFields.D.DefectPowersAndIndexedOrbitWords
import P.NumberFields.W.WittWordExpansionOrbitPoints
import P.NumberFields.W.WittFrameComponentAssembly
import P.NumberFields.T.TwoCoordinateCompatibilityDuplicate
import P.NumberFields.W.WittFrameBlockApproximation
import P.NumberFields.C.CorePushforwardAndIntervalApproximation
import P.NumberFields.R.RowGramBoundFromBlockTorus

noncomputable section
namespace ArithmeticCore.NumberFields.AuxiliaryEstimates
open ArithmeticCore.NumberFields

theorem combined_auxiliary_estimate : CoreAuxiliaryEstimatesExist :=
  core_auxiliary_estimates_of_orbit_laws filtration_approximation_laws witt_matrix_generation_mod_pow
      witt_frame_completion packed_of_teichmuller_word_congr uniform_tensorPow_depth_approximation
      orbit_points_of_word_estimates orbit_lines_of_orbit_points
    orbit_line_renaming_compat frame_gradings_of_orbit_lines transport_frames_hold combination_laws_of_transport
        frame_continuity_of_combination two_coordinate_level_compatibility row_compatibility_of_two_coord
        block_torus_of_level_compatibility row_gram_bound_of_block_torus
    two_row_bound_of_row_gram_bound core_pushforward_preservation

theorem auxiliary_input_of_combined_estimate : primePowerLiftsWithLevelRealizations :=
    interval_combination_of_scheme combined_auxiliary_estimate

end ArithmeticCore.NumberFields.AuxiliaryEstimates
