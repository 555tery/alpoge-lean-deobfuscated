/- Reading edition
Combines six auxiliary results to establish a conditional statement using germ regularity,
linearity, and dependence hypotheses.
-/

module
public import P.Vojta.P.PerDegreeRelationTransferAssembly
public import P.Vojta.G.GermDerivationBasisAndEval
public import P.Vojta.T.TangentTranslationReindexing
public import P.Vojta.I.ImplicitSystemChartReduction
public import P.Vojta.V.VanishingTrailingCoefficient
public import P.Vojta.S.SpecializedRelationHeightTransferPart2
public import P.Vojta.R.RelationTransferParameterEstimates

@[expose] public section

namespace ArithmeticCore.V.AtlasAssembly

theorem assemble_differential_dependence_step : TransferPerDegreeGate :=
  assemble_transfer_per_degree germ_derivation_evaluation tangent_translation_bound_reindex implicit_system_reduction
      residueRelation transfer_specialized_relation relation_transfer_parameter_bounds

end ArithmeticCore.V.AtlasAssembly
