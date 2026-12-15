/- Reading edition
Relates evaluated constraints to bounded coannihilators and uses multiplication by
low-weight polynomials to establish a normalized dimension gain bound.
-/

import P.NumberFields.N.NormalizedDimensionAndLocalityAxiomsPart2
import P.Arithmetic.W.WittConstraintDimensionGain

open scoped NNReal BigOperators
noncomputable section
namespace ArithmeticCore.NumberFields.PrimeSelectionBound
open AuxiliaryTheory AuxiliaryTheory.CoordinateModels.WittPolynomials MvPolynomial NumberField ConstantTuple2
open AuxiliaryTheory.CoordinateModels (LatticeExpression dimensionGain)

namespace GainLowerBoundFromMultiplier
variable {ι V : Type} [Fintype ι] [DecidableEq ι] {p : ℕ} [Fact p.Prime] {dep : ι → ℕ} {N : ℝ}
  {y : V → ι → ResidueClosureWittVectors p}

omit [Fintype ι] in
theorem eval_le_dualAnnihilator (x : LatticeExpression (Constraint ι V)) :
    x.eval (constraintAnnihilator p dep N y) ≤ (expressionSubspace p dep N y x).dualAnnihilator := by
  induction x with
  | atom a =>
    cases a <;> exact le_rfl
  | sup x x' hx hx' =>
    show x.eval (constraintAnnihilator p dep N y) ⊔ x'.eval (constraintAnnihilator p dep N y) ≤
      (expressionSubspace p dep N y x ⊓ expressionSubspace p dep N y x').dualAnnihilator
    exact sup_le (hx.trans (Submodule.dualAnnihilator_anti inf_le_left))
      (hx'.trans (Submodule.dualAnnihilator_anti inf_le_right))
  | inf x x' hx hx' =>
    show x.eval (constraintAnnihilator p dep N y) ⊓ x'.eval (constraintAnnihilator p dep N y) ≤
      (expressionSubspace p dep N y x ⊔ expressionSubspace p dep N y x').dualAnnihilator
    rw [Submodule.dualAnnihilator_sup_eq]
    exact inf_le_inf hx hx'

theorem map_subtype_le_coannihilator (x : LatticeExpression (Constraint ι V)) :
    (expressionSubspace p dep N y x).map (truncatedSpace p dep (PrimeCoordinates.PrimeFieldClosure p) N).subtype ≤
      boundedCoannihilator p dep (PrimeCoordinates.PrimeFieldClosure p) N (x.eval (constraintAnnihilator p dep N y)) := by
  have h := le_iff_bounded_coannihilator_le.1 (eval_le_dualAnnihilator (p := p) (dep := dep) (N := N) (y := y) x)
  refine le_trans ?_ h
  have e : (expressionSubspace p dep N y x).dualAnnihilator =
      truncatedAnnihilator p dep (PrimeCoordinates.PrimeFieldClosure p) N ((expressionSubspace p dep N y x).map
          (truncatedSpace p dep (PrimeCoordinates.PrimeFieldClosure p) N).subtype) := by
    rw [truncatedAnnihilator, Submodule.comap_map_eq_of_injective (truncatedSpace p dep
        (PrimeCoordinates.PrimeFieldClosure p) N).injective_subtype]
  rw [e, bounded_coannihilator_annihilator]
  exact le_inf le_rfl (Submodule.map_subtype_le _ _)

theorem eval_atom_univ_eq_truncated_annihilator (v : V) (θ : ℝ) :
    (LatticeExpression.atom (Constraint.t v Finset.univ θ) : LatticeExpression (Constraint ι V)).eval (constraintAnnihilator p dep N y) =
      truncatedAnnihilator p dep (PrimeCoordinates.PrimeFieldClosure p) N (translatedWeightAbove dep
          (PrimeCoordinates.PrimeFieldClosure p) (y v) (indicatorWeight2 Finset.univ) (θ * N)) :=
  rfl

end GainLowerBoundFromMultiplier

open GainLowerBoundFromMultiplier in
theorem gain_lower_bound_holds : GainLowerBoundFromMultiplier := by
  intro ι V _ _ p _ dep N y v θ x' F hF _ hG
  have hb : ∀ Q ∈ weightBelow p dep (PrimeCoordinates.PrimeFieldClosure p) 1 (θ * N),
      F * Q ∈ boundedCoannihilator p dep (PrimeCoordinates.PrimeFieldClosure p) N (x'.eval (constraintAnnihilator p dep N y)) := by
    intro Q hQ
    obtain ⟨h, hA⟩ := hG Q hQ
    have hm := Submodule.mem_map_of_mem (f := (truncatedSpace p dep (PrimeCoordinates.PrimeFieldClosure p) N).subtype) hA
    exact map_subtype_le_coannihilator x' hm
  have key := finrank_weightBelow_le_dimensionGain (N := N) (b := x'.eval (constraintAnnihilator p dep N y)) (θ := θ * N) hF hb
  rw [← eval_atom_univ_eq_truncated_annihilator (N := N) (y := y) v θ] at key
  rw [normalizedDimensionGain]
  exact div_le_div_of_nonneg_right key (Nat.cast_nonneg _)

end ArithmeticCore.NumberFields.PrimeSelectionBound
