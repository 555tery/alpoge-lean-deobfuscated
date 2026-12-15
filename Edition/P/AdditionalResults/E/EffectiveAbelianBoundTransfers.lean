/- Reading edition
Defines transfer statements for bounded coset representatives, finite-place proximity,
divisor support, and polynomial images, together with a common chart size criterion.
-/

import P.AdditionalResults.Q.QuantitativeAbelianChartConditions
import P.Consequences.C.ChangingEquationsForLogarithmicForms
import P.Consequences.C.CosetHeightBoundWithoutBoundary
import P.AdditionalResults.C.ClosedLociAndHeightTransferCriteria

namespace AbelianSetting2

open ArithmeticResults.LogCotangent2 ArithmeticCore.V.Vojta

def AbelianCosetBoundTransfer : Prop := ProjectiveGroupModel → OrdinaryCotangentRealization → ClosedLocusAndInclusionProperties →
  ∀ G G', IteratedLift 1 G G' → BoundedLogFormReconstruction G → BoundaryFreeCosetHeightBound G → BoundedCosetRepresentatives2 G'

def FinitePlaceProximityTransfer : Prop := ProjectiveGroupModel → OrdinaryCotangentRealization → ClosedLocusAndInclusionProperties →
  ∀ G G', IteratedLift 1 G G' → BoundedLogFormReconstruction G → EmptyBoundaryProximityBound G (growthValue G) →
      FinitePlaceProximityBound G'

def DivisorHeightBoundTransfer : Prop := ProjectiveGroupModel → OrdinaryCotangentRealization →
    ClosedLocusAndInclusionProperties → DerivativeWitnessOfEmptyBoundary →
  EmptyBoundaryDerivativeRegularity → ∀ G G', IteratedLift 1 G G' → BoundedLogFormReconstruction G →
      SinglePolynomialHeightBound G (growthValue G) → DivisorSupportHeightBound G'

def PolynomialImageHeightTransfer : Prop := ProjectiveGroupModel → ClosedSetHomogeneousCuts →
    OrdinaryCotangentRealization → ClosedLocusAndInclusionProperties → DerivativeWitnessOfEmptyBoundary →
  EmptyBoundaryDerivativeRegularity → ∀ G G', IteratedLift 1 G G' → BoundedLogFormReconstruction G →
      PolynomialFamilyHeightBound G (growthValue G) → PolynomialImageHeightBound G'

def CommonChartSize : Prop := importedAdditionLawsExist → ExistsCommonChartSize

end AbelianSetting2
