/- Reading edition
Combines the reduction error estimate with an exceptional prime bound to control lattice
expression evaluation uniformly over all assignments in the residue lattice.
-/

module

public import P.Arithmetic.F.FiltrationStepAndDistanceEstimates

@[expose] public section

open scoped NNReal BigOperators

noncomputable section

namespace ArithmeticCore.E.Preliminaries
open AuxiliaryTheory AuxiliaryTheory.EffectiveMixedShimuraModelForm AuxiliaryTheory.CoordinateModels MetricCone ValuedLattice

def admissibleRegion : Prop := ∀ (A : ArithmeticModel) (d : DegreeTheory A) (α : Type) (f : α → A.M.Sub Unit) (D η : ℝ) (x : LatticeExpression α),
  x.everyAtom (fun a => A.Generated (f a) ∧ -D ≤ d.deg (f a)) → 0 < η →
  ∃ B : Finset Nat.Primes, (B.card : ℝ) ≤ atomCount3 x * (4 + atomCount3 x * (D + 4)) / (η * Real.log 2) ∧
    ∀ P, P ∉ B → ∀ V : α → (A.res P).M.Sub Unit,
      dist2 (A.red P (x.eval f)) (x.eval V) ≤ atomSum2 (fun a => dist2 (A.red P (f a)) (V a)) x + atomCount3 x * η

theorem reduction_estimate_of_defect_bound (r2 : hVolumeBound) (hMeasureEq2 : ExistsLocalChart) : admissibleRegion := by
  intro A d α f D η x hx hη
  obtain ⟨B, hB, hP⟩ := hMeasureEq2 A d α f D η x hx hη
  exact ⟨B, hB, fun P hPMem V => (r2 A d P α f V x (LatticeExpression.everyAtom.mono (fun _ h => h.1) hx)).trans
    (add_le_add le_rfl (hP P hPMem))⟩

end ArithmeticCore.E.Preliminaries
