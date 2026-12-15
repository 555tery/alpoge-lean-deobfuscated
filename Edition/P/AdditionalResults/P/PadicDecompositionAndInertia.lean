/- Reading edition
Defines the subgroup preserving a chosen p-adic norm and the condition that an
automorphism acts trivially on residues of integral elements.
-/

import P.AdditionalResults.A.AbelianVarietyPointsAndFinitePlaces

namespace Hypotheses

open NumberField AbelianVarietyArithmetic
variable {K : ComplexSubfield}

def CoordinateRankEmbedding.normPreservingSubgroup {w : FinitePlace6 K} (E : CoordinateRankEmbedding w) : Subgroup (absoluteGaloisGroup K) where
  carrier := {g | ∀ z, ‖E.e (g.1 z)‖ = ‖E.e z‖}
  one_mem' _ := rfl
  mul_mem' {a b} ha hb z := (ha (b.1 z)).trans (hb z)
  inv_mem' {a} ha z := by
    rw [← ha]
    exact congrArg (fun y => ‖E.e y‖) (a.1.apply_symm_apply z)

abbrev CoordinateRankEmbedding.isInertia {w : FinitePlace6 K} (E : CoordinateRankEmbedding w) (g : absoluteGaloisGroup K) : Prop := ActsByResiduePower E.e 1 g.1

variable [NumberField K]
end Hypotheses
