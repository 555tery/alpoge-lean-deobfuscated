/- Reading edition
Packages the component hypotheses and combines polynomial bounds, tangent estimates,
quotient representations and regular box transfer to derive the certificate conclusion.
-/

module
public import P.Arithmetic.T.TransferMasterGrowthBound

@[expose] public section

namespace ArithmeticCore.ExtendedVars.PrimeDefects.TransferCertificate
open ArithmeticCore.V.Vojta ArithmeticCore.One

structure TransferComponents : Prop where
  local_bound2 : QuotientOfSizeTransfer
  inherit : BoundedVanishingExtension
  cramer : BoundedLinearSystemSolution
  tangent : ImplicitDerivativeBoundReduction
  natural : CertificateMapCompatibility
  sizes : CertificateSizeBounds
  chartCondition : AdmissibleFiniteness
  span : ExistsNonzeroMinorOfSpanningRows
  equations : EquationsAndJacobianTransfer
  auxiliary : TangentAndSpanTransfer
  toChartAtlas : ChartClassValueTransfer
  values : RequiredCoordinateBoundsReduction
  etale : LiftedEquationsBoundedAndRegular
  model : ModelTransferReduction
  gate : ExplicitBoundGate
  diagonalStep : ColumnExchangeModelConstructionReduction

theorem encoding_reduction_of_transfers (t : TransferComponents) (bounded : PolynomialBoundProperties) : ColumnExchangeModelReduction :=
  t.diagonalStep t.etale (t.values (t.tangent bounded t.cramer) t.local_bound2 t.natural t.sizes t.chartCondition) t.span t.chartCondition
    (t.model bounded t.inherit t.equations t.auxiliary t.toChartAtlas t.natural) t.gate

end ArithmeticCore.ExtendedVars.PrimeDefects.TransferCertificate
