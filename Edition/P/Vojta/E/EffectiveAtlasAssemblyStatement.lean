/- Reading edition
Defines the master assembly proposition combining atlas search, chart differential,
valuation cover, pluriform regularity, and computable growth reductions to imply search
termination and effective atlas and height bounds.
-/

module
public import P.Vojta.E.EffectiveAtlasAndHeightStatements

@[expose] public section

namespace ArithmeticCore.V.SchemeSetting2
open ArithmeticCore.V.Vojta

def EffectiveAtlasAssemblyStatement : Prop :=
  SignedPolynomialCorrectness → CertificateCheckPrimrec → CertificateBoundComputability → AtlasExistenceReduction → AtlasSearchReduction → CertificateBoundReduction →
    EncodingBoundReduction → BoundedAtlasReduction → ChartDifferentialExpansion → ChartHeightReduction → ValuationCoverByAlgebras →
    V.DualDerivationsExist → TrdegOverRational → RationalDerivationBasis → PluriFormEvaluation → DivisorialRegularity →
    LocalFormGenerator → GrowthClosureProperties → GrowthAmplificationComputable → Main7.WeakExplicitBoundStatement → Field.BoundedMonicRelationStatement →
    EffectiveHeights.ComputableHeightAndCountBounds → CertificateSearchTotal ∧ ∀ h, EffectiveAtlasAndHeightBounds h

end ArithmeticCore.V.SchemeSetting2
