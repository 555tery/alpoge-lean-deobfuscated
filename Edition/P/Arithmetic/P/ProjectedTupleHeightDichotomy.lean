/- Reading edition
Formulates a dichotomy between exceptionality of every selected coordinate tuple and a
discriminant dependent height bound under a general type hypothesis on compatible models.
-/

import P.Arithmetic.E.ExplicitHeightTransferStatements

namespace ArithmeticCore.ProjectiveHeights2

open MvPolynomial NumberField Module Height V.SchemeSetting2 V.Vojta HeightTransfer2

def projectedTupleHeightBound (G : ℕ → ℕ) : Prop := ∀ (g t M N : ℕ) (π : Fin (N + 1) → Fin (M + 1)) (L : Type) [Field L] [CharZero L]
  (Y : Fin (M + 1) → L) (F : Type) [Field F] [NumberField F] (j : F →+* L) (y : Fin (N + 1) → F), M ≤ g → N ≤ g →
  t ≤ g → π 0 = 0 → Y 0 = 1 → j ∘ y = Y ∘ π →
  (∀ (K : Type) [Field K] [CharZero K] (Z : Fin (M + 1) → K), Specialises2 Z Y →
    (∀ P, Bounded2 g P → aeval Y P = 0 → aeval Z P = 0) → ∀ (X : ImportedHeightTransferSite N) (ι : X.K →+* K),
        ι ∘ X.x = Z ∘ π → t ≤ X.n →
      IsGeneralType2 ℚ X.K X.n) →
  (∀ c : Fin t → Fin (N + 1), Exceptional2 (G g) (y ∘ c)) ∨
    logHeight y ≤ G (g + finrank ℚ F) * (1 + Real.log |(discr F : ℝ)|)

def IsUniformSignNetwork : Prop := projectedTupleHeightBound fun g => ack 21 (g + 5)

end ArithmeticCore.ProjectiveHeights2
