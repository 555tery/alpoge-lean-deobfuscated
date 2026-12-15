/- Reading edition
States that for every regular top-form model of an abelian variety over a number field,
the relative height equals degree times a number bounded by every eventual ideal-height
bound.
-/

module
public import P.AbelianHeights.S.SmoothModelsAndFormConductors

@[expose] public section

noncomputable section
namespace ArithmeticCore.AbelianHeights2.Dual
open NumberField Module Neron2

def ArchimedeanTopFormBound : Prop := ∀ (K : IntermediateField ℚ (AlgebraicClosure ℚ)) [NumberField K] (A : AbelianVariety2 K)
  (m : ImportedTopFormModel K A.functionField2 A.dim), m.Regular2 → ∃ h : ℝ, m.relFaltingsHeight2 = (finrank ℚ K * h : ℝ) ∧
    ∀ H, (Eventually2 K A.functionField2 fun L' K' _ _ _ _ _ =>
      DegreeBelow2 m (smoothMultipliers2 L' (𝓞 L') (m.formIn2 L' K')) H) → h ≤ H

end ArithmeticCore.AbelianHeights2.Dual
