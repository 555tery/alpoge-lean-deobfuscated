/- Reading edition
States that an element of a Galois number field fixed by the inertia group at a place over
q has an integer valued valuation at that place.
-/

module
public import P.Arithmetic.W.WittCertificateAuxiliaryPolynomialCriteria

@[expose] public section

noncomputable section
namespace ArithmeticCore.UniformSelection.Approximation3
open ArithmeticCore.UniformSelection.Core NumberField

def InertiaFixedValuationInteger : Prop := ∀ (L : Type) [Field L] [NumberField L] [IsGalois ℚ L] (w :
    pairConsistencyIndicator L) (q : ℕ) (y : L),
  Over w q → (∀ h, ActsTriviallyOnResidueField2 w h → h y = y) → ∃ n : ℤ, normalizedValue2 w q y = n

end ArithmeticCore.UniformSelection.Approximation3
