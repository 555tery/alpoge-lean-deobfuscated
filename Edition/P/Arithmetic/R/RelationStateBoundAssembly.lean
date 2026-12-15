/- Reading edition
Combines dual basis existence, vertical tangent compatibility, relation extension, simple
relation extraction, state reindexing, fibre, and kernel reduction lemmas to deduce the
intermediate bound.
-/

import P.Arithmetic.U.UniversalPolynomialSizeBounds
import P.Arithmetic.U.UniversalPolynomialEvaluation
import P.Arithmetic.B.BlockLogHeightSplitProof
import P.Arithmetic.B.BlockLogHeightSumBoundProof
import P.Arithmetic.I.InstanceSizeBoundsProof
import P.Arithmetic.E.ExistenceOfMaximalTranscendenceState
import P.Arithmetic.R.RelationExtendsTranscendenceState
import P.Arithmetic.M.MaximalStateConsequencesProof
import P.Arithmetic.P.PointOrTangentHeightAssembly

namespace ArithmeticCore.WeightedCopyFamily
open QuantitativeMatrixDescent

theorem combine_relation_state_bounds : pointOrTangentBoundReduction := fun dual vertical relation simple coneMetricMatrix fibre hPowTwentyOne =>
  point_or_tangent_assembly dual vertical coneMetricMatrix fibre hPowTwentyOne universal_poly_size_bounds universal_poly_eval_deriv block_log_height_split (block_log_height_sum_bound block_log_height_split)
    descent_bound_properties maximal_state_exists (maximal_state_consequences relation (relation_extension_state_step relation simple))

end ArithmeticCore.WeightedCopyFamily
