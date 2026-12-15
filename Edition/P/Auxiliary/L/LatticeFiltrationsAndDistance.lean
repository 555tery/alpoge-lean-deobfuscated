/- Reading edition
Defines integrable antitone lattice-valued step filtrations, a predicate characterizing
them, shifted overlap integrals between two filtrations, and a distance obtained as the
root of twice the integrated overlaps.
-/

module

public import P.Auxiliary.V.ValuedModularLatticesAndCompleteness

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace AuxiliaryTheory
universe u

@[ext] structure Filtration2 (L : Type*) [CompleteValuedLattice L] where
  step : ℝ → L
  anti : Antitone step
  left : ∀ a, step a = ⨅ b ∈ Set.Iio a, step b
  top : ⨆ a, step a = ⊤
  bot : ⨅ a, step a = ⊥
  lowerIntegrable : IntegrableOn (fun a => a * val (step a)) (Set.Ioi 0)
  upperIntegrable : IntegrableOn (fun a => a * (mass2 L - val (step a))) (Set.Iio 0)

structure IsFiltration {L : Type*} [CompleteValuedLattice L] (step : ℝ → L) : Prop where
  anti : Antitone step
  left : ∀ a, step a = ⨅ b ∈ Set.Iio a, step b
  top : ⨆ a, step a = ⊤
  bot : ⨅ a, step a = ⊥
  lowerIntegrable : IntegrableOn (fun a => a * val (step a)) (Set.Ioi 0)
  upperIntegrable : IntegrableOn (fun a => a * (mass2 L - val (step a))) (Set.Iio 0)

namespace Filtration2
variable {L : Type*} [CompleteValuedLattice L]
@[reducible] def of_dist_le2 (s : ℝ → L) (h : IsFiltration s) : Filtration2 L := ⟨s, h.anti, h.left, h.top,
    h.bot, h.lowerIntegrable, h.upperIntegrable⟩
theorem isFiltration_step (x : Filtration2 L) : IsFiltration x.step := ⟨x.anti, x.left, x.top, x.bot,
    x.lowerIntegrable, x.upperIntegrable⟩
def shiftOverlap (x y : Filtration2 L) (r : ℝ) : ℝ := ∫ a, ValuedLattice.rel (x.step a) (y.step (a - r))
def filtrationDist (x y : Filtration2 L) : ℝ := √(2 * ∫ r in Set.Ioi (0:ℝ), (shiftOverlap x y r + shiftOverlap y x r))
end Filtration2

end AuxiliaryTheory
