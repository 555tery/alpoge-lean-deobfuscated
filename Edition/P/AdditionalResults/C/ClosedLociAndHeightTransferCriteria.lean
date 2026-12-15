/- Reading edition
Defines conditions relating homogeneous equations to closed subsets and formulates
transfers of reduced-divisor and codimension-two height bounds to abelian varieties.
-/

import P.AdditionalResults.D.DivisorAndHigherCodimensionHeights
import P.Consequences.L.LogFormGenericityAndHeightStatements
import P.AdditionalResults.A.AbelianProjectiveTransferStatements

namespace AbelianSetting2

open CategoryTheory AlgebraicGeometry MonObj ArithmeticResults.LogCotangent2 MvPolynomial

def ClosedLocusAndInclusionProperties : Prop :=
  ∀ (K : Ground2) (A : AbelianVariety2 K) (r : ℕ) (c : A.importedCharts (r + 1)),
    (∀ (q : MvPolynomial (Fin (r + 1)) K) (m : ℕ), q.IsHomogeneous m → ∃ Z : Set A.X.left, IsClosed Z ∧
      ∀ P y, c.RepresentsPoint P y → (Set.range P.left ⊆ Z ↔ aeval y q = 0)) ∧
    ∀ Y Z : Set A.X.left, IsClosed Y → IsClosed Z →
      (∀ P : A.RationalPoint2 (algebraMap K Algebraic2), Set.range P.left ⊆ Y → Set.range P.left ⊆ Z) → Y ⊆ Z

def HomogeneousGenericPoints : Prop := ProjectiveGroupModel → OrdinaryCotangentRealization →
    ClosedLocusAndInclusionProperties → DerivativeWitnessOfEmptyBoundary →
  ArithmeticResults.LogCotangent2.ReducedDivisorHeightBound → AbelianSetting2.ReducedDivisorHeightBound

def CodimensionTwoHeightTransfer : Prop := ProjectiveGroupModel → ClosedSetHomogeneousCuts →
    OrdinaryCotangentRealization → ClosedLocusAndInclusionProperties → DerivativeWitnessOfEmptyBoundary →
  ArithmeticResults.LogCotangent2.CodimensionTwoHeightBound → AbelianSetting2.CodimensionTwoHeightBound

end AbelianSetting2
