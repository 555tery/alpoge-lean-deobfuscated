/- Reading edition
States that each dimension has an abelian variety over a number field with proper models
after every base change.
-/

module
public import P.AbelianHeights.S.SmoothModelsAndFormConductors

@[expose] public section

noncomputable section
namespace ArithmeticCore.AbelianHeights2.Dual
open AlgebraicGeometry NumberField Neron2

def ProperModelsAllDimensions : Prop := ∀ g, ∃ (K : IntermediateField ℚ (AlgebraicClosure ℚ)) (_ : NumberField K)
  (A : AbelianVariety2 K), A.dim = g ∧ ∀ (L : Type) [Field L] [NumberField L] (a : K →+* L),
    ∃ (A' : AbelianVariety2 L) (ψ : A.functionField2 →+* A'.functionField2) (𝒩 : ImportedSmoothModel A' (𝓞 L)),
      IsCompositum2 a (algebraMap K _) (algebraMap L _) ψ ∧ IsProper 𝒩.hom

end ArithmeticCore.AbelianHeights2.Dual
