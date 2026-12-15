/- Reading edition
Collects regular lifting, variable elimination, rational pair reduction and extension,
kernel bounds, relation transfer, descent, and existence of a universal admissible point.
-/

module
public import P.Vojta.R.RegularSystemLiftFromPrimeIdealsPart2
public import P.Vojta.R.RegularSystemFreeVariableElimination
public import P.Vojta.R.RationalPairExtensionFromRegularLifts
public import P.Vojta.R.RationalPairReductionByElimination
public import P.Vojta.B.BoundedKernelVectorsFromMinorsPart2
public import P.Vojta.C.CoordinateRelationsFromPolynomialKernelsPart2
public import P.Vojta.R.RelationTransferViaIndependentGradientsPart2
public import P.Vojta.R.RationalPairExtensionOrReduction
public import P.Vojta.R.RationalExtensionFromInitialPair
public import P.Vojta.U.UniversalRationalAdmissiblePoint

@[expose] public section

namespace ArithmeticCore.V.Main7.SubstMap

theorem rational_extension_principles : RegularSystemExtension ∧ RegularSystemDerivativeElimination ∧ DifferentialExtensionFromLift ∧ SumProductReductionFromElimination ∧ BoundedKernelVectorOfQuotientHeight ∧ RegularPointHeightFromSmallSolutions ∧
    AuxPolynomialTransferStep ∧ RationalPairDescentOfExtensionAndReduction ∧ RationalExtensionReduction ∧ ExistsUniversallyAdmissibleSpecialization :=
  ⟨regular_system_lift_holds, regular_system_variable_elimination, pair_extension_of_regular_lift, pair_reduction_of_variable_elimination, bounded_kernel_vector_of_quotient_height, coordinate_relation_of_kernel_bound, relation_transfer_of_coordinate_bound,
    extension_or_reduction_assembly, rationalExtensionByDescent_holds, universal_admissible_point⟩

end ArithmeticCore.V.Main7.SubstMap
