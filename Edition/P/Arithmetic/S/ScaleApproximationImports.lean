/- Reading edition
Module skeleton that imports the scale approximation components and opens the auxiliary
theory namespaces, without declaring new results.
-/

import P.Arithmetic.P.PlainLimitScaleComparison
import P.Arithmetic.C.CenteredCoordinateApproximationProof
import P.Arithmetic.C.CoordinateUpdateGramEstimates
import P.Arithmetic.S.ScalePrimeLimitDataBounds
import P.Arithmetic.P.PlainLimitErrorAssembly
import P.Arithmetic.F.FiberIdentityGramEstimate
import P.Arithmetic.P.PrimeSelectionInPowerIntervalsPart2

open Filter Topology
open scoped NNReal BigOperators
noncomputable section
namespace ArithmeticCore.E.scaleParams
open AuxiliaryTheory AuxiliaryTheory.EffectiveMixedShimuraModelForm AuxiliaryTheory.EffectiveMixedShimuraModelForm.ScaleAssembly MetricCone

end ArithmeticCore.E.scaleParams
