/- Reading edition
Defines nonnegativity, an upper bound, and a triangle inequality for relative height away
from a prime, together with join and meet estimates involving the join defect.
-/

import P.NumberFields.B.BoxEstimateLawsForHeightFiltrationsPart2

open scoped NNReal BigOperators
noncomputable section
namespace ArithmeticCore.NumberFields.BoxEstimates
open AuxiliaryTheory AuxiliaryTheory.EffectiveMixedShimuraModelForm MetricCone NumberField HeightElimination
    ArithmeticCore.NumberFields ArithmeticCore.NumberFields.SlopeEstimates

def RelativeHeightAwayBounds : Prop :=
  ∀ (A : LocalExpansionData) (q : Nat.Primes) (a : A.CoordPolynomial) (U U' : A.M.Sub Unit), a ≠ 0 →
    0 ≤ A.B.relativeHeightAwayFrom q a U U' ∧ A.B.relativeHeightAwayFrom q a U U' ≤ logNorm2 a * ValuedLattice.rel U U'

def RelativeHeightAwayTriangle : Prop :=
  ∀ (A : LocalExpansionData) (q : Nat.Primes) (a : A.CoordPolynomial) (U U' targetSteps : A.M.Sub Unit), a ≠ 0 →
    A.B.relativeHeightAwayFrom q a U targetSteps ≤ A.B.relativeHeightAwayFrom q a U U' + A.B.relativeHeightAwayFrom q a U' targetSteps

def RelativeHeightAwayJoinMeetBounds : Prop :=
  ∀ (A : LocalExpansionData) (q : Nat.Primes) (a : A.CoordPolynomial) (U U' V : A.M.Sub Unit), a ≠ 0 → A.Generated U → A.Generated U' →
    A.B.relativeHeightAwayFrom q a (U ⊔ U') V ≤ A.B.relativeHeightAwayFrom q a U V + A.B.relativeHeightAwayFrom q a U' V +
        A.B.joinDefectAwayFrom q U U' ∧
    A.B.relativeHeightAwayFrom q a V (U ⊓ U') ≤ A.B.relativeHeightAwayFrom q a V U + A.B.relativeHeightAwayFrom q a V U' +
        A.B.joinDefectAwayFrom q U U' ∧
    logNormAwayFrom q a * ValuedLattice.rel U U' - A.B.relativeHeightAwayFrom q a U U' ≤ A.B.joinDefectAwayFrom q U U'

end ArithmeticCore.NumberFields.BoxEstimates
