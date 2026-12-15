/- Reading edition
Defines the Gram pairing through a joint measure, describes how joint measures transform
under filtration operations, and proves superadditivity of integrated degree and Gram
pairings for finite-range summands.
-/

module

public import P.Auxiliary.F.FiltrationJointMeasureMarginals
import P.Filtrations.F.FiltrationPairingSuperadditivity
import P.Auxiliary.S.ShiftOverlapAndJointMeasureMoments

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace AuxiliaryTheory
universe u

namespace Filtration2
variable {L : Type*} [CompleteValuedLattice L]
def gram2 (x y : Filtration2 L) : ℝ := ∫ p, p.1 * p.2 ∂jointMeasure x y
theorem filtrationDist_sq_eq_integral (x y : Filtration2 L) : filtrationDist x y ^ 2 = ∫ p,
    (p.1 - p.2) ^ 2 ∂jointMeasure x y := Filtration5.filtrationDist_sq_eq_integral x y
theorem integrable_rel (x y : Filtration2 L) (r : ℝ) (hr : 0 ≤ r) :
    Integrable fun a => ValuedLattice.rel (x.step a) (y.step (a - r)) := Filtration5.integrable_rel x y r
theorem pairing_eq_of_comparable (x y : Filtration2 L) (r : ℝ) (hr : 0 ≤ r) : shiftOverlap x y r = ∫ p,
    max (p.1 - p.2 - r) 0 ∂jointMeasure x y :=
  Filtration5.pairing_eq_of_comparable x y r
theorem integrableOn_pair (x y : Filtration2 L) : IntegrableOn (shiftOverlap x y) (Set.Ioi 0) := Filtration5.integrableOn_pair x y
theorem sum_step_mem_sublattice {S : Sublattice L} {x y : Filtration2 L} (hx : (Set.range x.step).Finite) (hxS : ∀ a, x.step a ∈ S)
    (hyS : ∀ a, y.step a ∈ S) (c : ℝ) : (sum2 x y).step c ∈ S := Pairing2.sum_step_mem_sublattice hx hxS hyS c
theorem sum_comm2 (x y : Filtration2 L) : sum2 x y = sum2 y x := Pairing2.sum_comm2 x y
theorem integratedDegree_add_le_sum (deg : L → ℝ) (S : Sublattice L) (h0 : deg ⊥ = 0)
    (sup : ∀ a ∈ S, ∀ b ∈ S, deg a + deg b ≤ deg (a ⊔ b) + deg (a ⊓ b)) {x y : Filtration2 L}
    (hx : (Set.range x.step).Finite) (hy : (Set.range y.step).Finite) (hxS : ∀ a, x.step a ∈ S)
    (hyS : ∀ a, y.step a ∈ S) : integratedDegree deg x + integratedDegree deg y ≤ integratedDegree deg (sum2 x y) :=
  Pairing2.integratedDegree_add_le_sum deg S h0 sup hx hy hxS hyS
theorem jointMeasure_comp (φ ψ : ℝ → ℝ) (hφ : FrobeniusData φ) (hψ : FrobeniusData ψ) (x y : Filtration2 L) :
    jointMeasure (comp φ hφ x) (comp ψ hψ y) = (jointMeasure x y).map fun p => (φ p.1, ψ p.2) := Pairing2.jointMeasure_comp φ ψ hφ hψ x y
theorem jointMeasure_self (x : Filtration2 L) : jointMeasure x x = x.extendedGroupLaw.map fun a => (a, a) := Pairing2.jointMeasure_self x
theorem jointMeasure_scale (s t : ℝ≥0) (x y : Filtration2 L) :
    jointMeasure (scale_transfer_props s x) (scale_transfer_props t y) = (jointMeasure x y).map fun p => ((s : ℝ) * p.1, (t : ℝ) * p.2) :=
  Pairing2.jointMeasure_scale s t x y
theorem jointMeasure_sum_right (x y : Filtration2 L) : jointMeasure x (sum2 x y) = (jointMeasure x y).map fun p =>
    (p.1, p.1 + p.2) := Pairing2.jointMeasure_sum_right x y
theorem measure_sum (x y : Filtration2 L) : (sum2 x y).extendedGroupLaw = (jointMeasure x y).map fun p =>
    p.1 + p.2 := Pairing2.measure_sum x y
theorem gram_add_le_gram_sum (z : Filtration2 L) {x y : Filtration2 L} (hx : (Set.range x.step).Finite) (hy : (Set.range y.step).Finite) :
    gram2 z x + gram2 z y ≤ gram2 z (sum2 x y) := Pairing2.pairing_add_le_pairing_sum z hx hy
end Filtration2

end AuxiliaryTheory
