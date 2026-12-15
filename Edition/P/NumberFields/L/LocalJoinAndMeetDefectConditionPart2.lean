/- Reading edition
Formulates a condition comparing the errors in preserving joins and meets of generated
submodules with the same local join defect.
-/

import P.NumberFields.B.BoxDefectStatementsPart2

open scoped NNReal BigOperators
noncomputable section
namespace ArithmeticCore.NumberFields.BoxEstimates.Box
open AuxiliaryTheory AuxiliaryTheory.EffectiveMixedShimuraModelForm MetricCone NumberField HeightElimination
    ArithmeticCore.NumberFields ArithmeticCore.NumberFields.SlopeEstimates

def JoinMeetReductionDistanceBounds : Prop :=
  ∀ (A : LocalExpansionData) (U U' : A.M.Sub Unit), A.Generated U → A.Generated U' →
    A.ImportedBelow (fun P => ValuedLattice.dist2 (A.reduce2 P (U ⊔ U')) (A.reduce2 P U ⊔ A.reduce2 P U')) (fun ℓ =>
        A.B.localJoinDefect ℓ U U') ∧
    A.ImportedBelow (fun P => ValuedLattice.dist2 (A.reduce2 P (U ⊓ U')) (A.reduce2 P U ⊓ A.reduce2 P U')) (fun ℓ =>
        A.B.localJoinDefect ℓ U U')

end ArithmeticCore.NumberFields.BoxEstimates.Box
