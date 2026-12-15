/- Reading edition
Defines a weight assigning both rows the selected level and its predecessor when present,
together with a shear adding the second row scaled to the first.
-/

import P.NumberFields.W.WittOrbitAndFrameEstimateAssemblyPart2

open Filter
open scoped NNReal BigOperators
noncomputable section
namespace ArithmeticCore.NumberFields.AuxiliaryEstimates.SaturatedFiltration
open AuxiliaryTheory AuxiliaryTheory.EffectiveMixedShimuraModelForm MetricCone ArithmeticCore.NumberFields

variable {p : ℕ} [Fact p.Prime] [NeZero p]

def adjacentLevelWeights2 {n : ℕ} (j : Fin n) : Bool × Fin n → ℝ≥0 := fun x =>
  (if x.2 = j then 1 else 0) + if (x.2 : ℕ) + 1 = j then 1 else 0

def twoRowShear {A : Type} (t : ResidueClosureWittVectors p) (w : Matrix Bool A (ResidueClosureWittVectors p)) :
    Matrix Bool A (ResidueClosureWittVectors p) :=
  inverseBasisMatrix (fun _ : Unit => false) (fun _ => true) t w

end ArithmeticCore.NumberFields.AuxiliaryEstimates.SaturatedFiltration
