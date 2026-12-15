/- Reading edition
Defines the proposition that every dimension has an abelian variety over a number field
whose base change to every extension admits a smooth model with the Néron property.
-/

import P.AbelianHeights.S.SmoothModelsAndFormConductors

namespace ArithmeticCore.AbelianHeights2.TensorValuationExtension
open AlgebraicGeometry NumberField Neron2

def neronModelsExist : Prop := ∀ g, ∃ (K : IntermediateField ℚ (AlgebraicClosure ℚ)) (_ : NumberField K)
  (A : AbelianVariety2 K), A.dim = g ∧ ∀ (L : Type) [Field L] [NumberField L] (a : K →+* L),
    ∃ (A' : AbelianVariety2 L) (ψ : A.functionField2 →+* A'.functionField2) (𝒩 : ImportedSmoothModel A' (𝓞 L)),
      IsCompositum2 a (algebraMap K _) (algebraMap L _) ψ ∧ 𝒩.IsNeron2

end ArithmeticCore.AbelianHeights2.TensorValuationExtension
