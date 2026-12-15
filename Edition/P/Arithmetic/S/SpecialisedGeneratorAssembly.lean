/- Reading edition
Derives bounds on specialised scaled generators from integral scaling estimates by
chaining previously established lemmas on regular and spanning embeddings.
-/

import P.Arithmetic.T.TraceHeightBound
import P.Arithmetic.H.HeightBoundsViaCharacteristicPolynomials
import P.Arithmetic.F.FinitePlaceTraceBound
import P.Arithmetic.C.ComplexRootAndTraceEstimates
import P.Arithmetic.T.TraceDualCoordinateRecovery
import P.Arithmetic.A.AdjoinSpanByBoundedProducts
import P.Arithmetic.L.LinearProjectionOfTangentEquations
import P.Arithmetic.S.ScaledEmbeddingMonicRelations
import P.Arithmetic.A.ArchimedeanExpansionEstimates
import P.Arithmetic.D.DualityAndSpanningData
import P.Arithmetic.L.LinearPeriodBoundReduction

namespace ArithmeticCore.PointBounds2
open ArithmeticCore.ExtendedVars.PointBounds2.LinearPeriodBounds

theorem specialised_generator_bounds_hold : LinearPeriodBounds := fun H =>
  linear_period_bound_reduction (extension_height_bound H trace_height_bound2) trace_height_bound2 weightedSpan2
      (embedding_span_result_of_duality trace_span_reconstruction_holds)
    (archimedean_expansion_bound linear_projection_compatibility scaled_embedding_monic_relation
        finite_place_trace_le_one infinite_place_trace_bound)

end ArithmeticCore.PointBounds2
