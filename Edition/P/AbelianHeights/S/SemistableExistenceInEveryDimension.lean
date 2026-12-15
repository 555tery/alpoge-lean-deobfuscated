/- Reading edition
States that for every dimension g there is an abelian variety over a number field inside
the algebraic closure of ℚ having a semistable smooth model over its ring of integers.
-/

module
public import P.AbelianHeights.M.ModelMultiplierDegreeCriteria

@[expose] public section

noncomputable section
namespace ArithmeticCore.AbelianHeights2.Semistable2
open NumberField Neron2

def ExistsSemistableOfEveryDim : Prop := ∀ g, ∃ (K : IntermediateField ℚ (AlgebraicClosure ℚ)) (_ : NumberField K)
  (A : AbelianVariety2 K) (𝒩 : ImportedSmoothModel A (𝓞 K)), A.dim = g ∧ IsSemistable2 𝒩

end ArithmeticCore.AbelianHeights2.Semistable2
