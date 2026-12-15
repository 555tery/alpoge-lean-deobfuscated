/- Reading edition
Formulates how projective models and cotangent realizations supply addition laws and how
addition identities and coset estimates yield bounds in imported coordinates.
-/

import P.AdditionalResults.A.AbelianDifferenceLawPresentations
import P.Consequences.E.ExplicitLogCotangentHeightStatements
import P.AdditionalResults.A.AbelianProjectiveTransferStatements

namespace AbelianSetting2

open ArithmeticResults.LogCotangent2 ArithmeticCore.V.Vojta

def PresentationBounds : Prop := ProjectiveGroupModel → OrdinaryCotangentRealization → ∀ G G', IteratedLift 1 G G' →
    AdditionLawIdentities G →
  CosetOrHeightBound2 G → importedOffCosetsWith G' (growthValue G')

def AdditionLawsFromProjectiveModel : Prop := ProjectiveGroupModel → ClosedSetHomogeneousCuts →
    OrdinaryCotangentRealization → importedAdditionLawsExist

end AbelianSetting2
