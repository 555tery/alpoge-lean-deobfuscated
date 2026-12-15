/- Reading edition
Discharges the volume excess bound for first integrals by supplying the product formula,
gate hypothesis, and ultraproduct foundation packages to the main assembly theorem.
-/

module
public import P.Vojta.A.AssembledLogJacobianBounds
public import P.Vojta.T.TensorValuationExtensionAssembly
public import P.Vojta.U.UltraproductEvaluationHomomorphism
public import P.Vojta.U.UltraproductSpecializationPoints
public import P.Vojta.D.DerivationExpansionFromUniqueness
public import P.Vojta.L.LocalVolumePositivityAndAttainment
public import P.Vojta.L.LogJacobianTranscendenceCriterion
public import P.Vojta.L.LogJacobianDeterminantSplitting
public import P.Vojta.J.JacobianDefectTransferToParameters
public import P.Vojta.L.LocalVolumeComparisonAtRationalPlaces
public import P.Vojta.V.VolumeExcessSumOverPlaces

@[expose] public section

namespace ArithmeticCore.V.AbcCriteria.FirstIntegralHeightBound
open Assumptions2

theorem volume_excess_of_product_and_gate (product : RationalProductFormulaAndHeight) (gate : JacobianDefectAsymptotics) : FirstIntegralHeightBound :=
  volume_excess_of_first_integrals LogJacobianBounds.dual_derivations_exist LogJacobianBounds.finite_dual_derivations_exist place_residue_properties (exists_ultraproduct_points place_residue_properties)
    (derivation_consequences_of_uniqueness LogJacobianBounds.derivation_eq_zero_of_basis).1 (derivation_consequences_of_uniqueness LogJacobianBounds.derivation_eq_zero_of_basis).2
    TensorValuationExtension.tensor_valuation_extension_results.1 gate product local_volume_bound_of_product lift_of_basis_and_expansion lift_of_derivation_expansion compatibility_of_dual_and_embedding
    combine_lifted_derivation_conditions volume_excess_of_first_integrals2

end ArithmeticCore.V.AbcCriteria.FirstIntegralHeightBound
