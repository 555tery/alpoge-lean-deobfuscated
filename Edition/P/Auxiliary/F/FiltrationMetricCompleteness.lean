/- Reading edition
Establishes the complete filtration metric, proves density of filtrations with finitely
many steps, and extracts subsequences whose steps converge almost everywhere in lattice
distance.
-/

module

public import P.Auxiliary.J.JointMeasuresAndFiltrationSums
import P.Auxiliary.F.FiniteStepFiltrationApproximation
import P.Auxiliary.F.FiltrationLimitsFromSummableStepDistances

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace AuxiliaryTheory
universe u

namespace Filtration2
variable {L : Type*} [CompleteValuedLattice L]
theorem filtrationDist_self (x : Filtration2 L) : filtrationDist x x = 0 := Filtration5.filtrationDist_self x
theorem filtrationDist_comm (x y : Filtration2 L) : filtrationDist x y = filtrationDist y x := by simp only [filtrationDist, add_comm]
theorem filtrationDist_triangle (x y z : Filtration2 L) : filtrationDist x z ≤ filtrationDist x y + filtrationDist y z :=
    Filtration5.filtrationDist_triangle x y z
theorem eq_of_filtrationDist_eq_zero {x y : Filtration2 L} (h : filtrationDist x y = 0) : x = y :=
    Filtration5.eq_of_filtrationDist_eq_zero h
instance : MetricSpace (Filtration2 L) where
  dist := filtrationDist
  dist_self := filtrationDist_self
  dist_comm := filtrationDist_comm
  dist_triangle := filtrationDist_triangle
  eq_of_dist_eq_zero := eq_of_filtrationDist_eq_zero
theorem dist_eq_sqrt_shiftOverlap (x y : Filtration2 L) : dist x y = √(2 * ∫ r in Set.Ioi (0:ℝ),
    (shiftOverlap x y r + shiftOverlap y x r)) := rfl
theorem dist_sq_eq_integral_shiftOverlap (x y : Filtration2 L) : dist x y ^ 2 = ∫ p, (p.1 - p.2) ^ 2 ∂jointMeasure x y :=
    filtrationDist_sq_eq_integral x y
theorem integrable_step_dist_and_bound (x y : Filtration2 L) : Integrable (fun a => ValuedLattice.dist2 (x.step a) (y.step a)) ∧
    ∫ a, ValuedLattice.dist2 (x.step a) (y.step a) ≤ √(mass2 L) * dist x y :=
  ⟨Filtration5.integrable_step_dist x y, Filtration5.integrable_step_dist_and_bound x y⟩
theorem exists_finite_step_approx (x : Filtration2 L) {ε : ℝ} (hε : 0 < ε) : ∃ y : Filtration2 L, (Set.range y.step).Finite ∧
    (∀ a, y.step a = ⊤ ∨ y.step a = ⊥ ∨ ∃ b, y.step a = x.step b) ∧ dist x y < ε := Filtration5.exists_finite_step_approx x hε
theorem dense_finite_step_range : Dense {x : Filtration2 L | (Set.range x.step).Finite} := fun x =>
  Metric.mem_closure_iff.2 fun _ hε => (exists_finite_step_approx x hε).imp fun _ h => ⟨h.1, h.2.2⟩
theorem importedComplete : CompleteSpace (Filtration2 L) :=
  Metric.complete_of_convergent_controlled_sequences ((1 / 2) ^ ·) (fun _ => by positivity) fun u hu =>
    (Filtration5.exists_limit_of_geometric_tail_bound u hu).imp fun _ => tendsto_iff_dist_tendsto_zero.2
theorem exists_subseq_step_dist_tendsto_zero {x : ℕ → Filtration2 L} {y : Filtration2 L} (h : Tendsto x atTop (𝓝 y)) :
    ∃ k : ℕ → ℕ, StrictMono k ∧
    ∀ᵐ a, Tendsto (fun n => ValuedLattice.dist2 ((x (k n)).step a) (y.step a)) atTop (𝓝 0) :=
  Filtration5.exists_subseq_step_dist_tendsto_zero (tendsto_iff_dist_tendsto_zero.1 h)
end Filtration2

end AuxiliaryTheory
