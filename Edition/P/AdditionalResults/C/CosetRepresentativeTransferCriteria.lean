/- Reading edition
Formulates transfers from logarithmic coset estimates to bounds for representatives of
abelian division points and semiabelian points, assuming finiteness of relation families.
-/

import P.AdditionalResults.B.BoundedDivisionAndSemiabelianCosets
import P.Consequences.C.CosetHeightBoundWithoutBoundary
import P.Consequences.S.StabilizersDifferentialsAndArithmeticDescent
import P.AdditionalResults.C.ClosedLociAndHeightTransferCriteria
import P.AdditionalResults.S.SemiabelianPresentationTransferCriteria

namespace AbelianSetting2

open ArithmeticResults.LogCotangent2

def DivisionCosetBoundTransfer : Prop := ProjectiveGroupModel → ClosedSetHomogeneousCuts → OrdinaryCotangentRealization →
    ClosedLocusAndInclusionProperties → FiniteRelationFamilies →
  ∀ α, BoundaryFreeCosetHeightBound α → BoundedDivisionCosetRepresentatives α

namespace AbelianGroupModel

def SemiabelianCosetBoundTransfer : Prop := AbelianChartsExist → ProjectiveGroupModel → OrdinaryCotangentRealization →
    ClosedLocusAndInclusionProperties → ClosedSubgroupFiniteIndexModel → LogFormPresentation →
  FiniteRelationFamilies → ∀ α β, importedCosetListWith α β → BoundedSemiabelianCosetRepresentatives α β

end AbelianGroupModel
end AbelianSetting2
