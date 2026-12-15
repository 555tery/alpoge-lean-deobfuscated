/- Reading edition
Defines the uniform statement that the Faltings-type height of a regular model is bounded
by degree times a quantity built from bad places and the discriminant.
-/

module
public import P.AbelianHeights.S.SmoothModelsAndFormConductors

@[expose] public section

noncomputable section
namespace ArithmeticCore.AbelianHeights2.Neron2
open NumberField IsDedekindDomain Module

def faltingsHeightBound (C : ℕ → ℕ → ℕ → ℕ) : Prop :=
  uniformHeightStatement2 C fun K _ _ _ m H => m.relFaltingsHeight2 ≤ ((finrank ℚ K * H : ℝ) : EReal)

def PointedCurveExistence : Prop := ∀ g, ∃ (K : IntermediateField ℚ (AlgebraicClosure ℚ)) (_ : NumberField K) (A : AbelianVariety2 K)
  (S : Finset (HeightOneSpectrum (𝓞 K))) (m : ImportedTopFormModel K A.functionField2 A.dim), A.dim = g ∧
    A.hasSiegelPeriodMatrix ∧ (∀ w ∉ S, A.HasGoodReductionAt2 w) ∧ m.Regular2 ∧
    ∀ (L : Type) [Field L] [NumberField L] (a : K →+* L), ∃ (A' : AbelianVariety2 L)
      (ψ : A.functionField2 →+* A'.functionField2), IsCompositum2 a (algebraMap K _) (algebraMap L _) ψ

end ArithmeticCore.AbelianHeights2.Neron2
