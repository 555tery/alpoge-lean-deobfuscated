/- Reading edition
Combines exponential decay, binary polynomial, trace lifting, kernel cycle and further
component results to prove the Archimedean from scales statement.
-/

import P.Arithmetic.R.ResidueAgreementAcrossComplexEdges
import P.Arithmetic.A.AffineGradingPowerKernelCycle
import P.Arithmetic.N.NormalizedWronskUnitsAndTraceLifting
import P.Arithmetic.C.CrossTermIdentitiesAndBinaryBound

namespace ArithmeticCore.GaussNorm

theorem archimedeanFromScales_holds : WeightedColumnReductionOfAuxiliaryData :=
  normalization_reduction_of_local_data exponentialDecay_holds binaryPolynomial_holds traceLifting_holds
      kernelCycle_holds growth_parameters_map scalar_residues_agree_across_edges coord_residues_agree_across_edges

end ArithmeticCore.GaussNorm
