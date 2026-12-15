/- Reading edition
Defines implications from division and geometric hypotheses to finite coset decompositions
for abelian and semiabelian varieties, and from the latter decomposition to the torsion
case.
-/

import P.AdditionalResults.F.FiniteCosetIntersectionStatements
import P.Consequences.L.LogCotangentIntermediateStatements
import P.AdditionalResults.S.SemiabelianPresentationTransferCriteria

namespace AbelianSetting2

open ArithmeticResults.LogCotangent2

def FiniteCosetsFromDivisionStatement : Prop :=
  AbelianChartsExist → ProjectiveGroupModel → ClosedSetHomogeneousCuts → OrdinaryCotangentRealization → ArithmeticResults.LogCotangent2.finiteCosetIntersection →
    AbelianSetting2.finiteCosetIntersection

namespace AbelianGroupModel

def FiniteCosetsFromDivisionStatement : Prop :=
  SemiabelianExtensionModel → TorusExtensionModelExistence → ImportedGroupLawExistence → ProjectiveChartRealization → projModelIntegralDivision →
    ArithmeticResults.LogCotangent2.finiteCosetIntersection → AbelianGroupModel.finiteCosetIntersection

def TorsionCosetsFromFiniteCosets : Prop := AbelianGroupModel.finiteCosetIntersection → TorsionClosedFinite

end AbelianGroupModel
end AbelianSetting2
