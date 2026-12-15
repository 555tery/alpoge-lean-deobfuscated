/- Reading edition
Characterizes satisfaction of joined expressions and restricts full grid constraints to
the smaller grid to transfer three polynomial satisfaction results.
-/

import P.ExplicitBounds.D.DiscreteRuleProofObligations
import P.ExplicitBounds.W.WittTaylorRemainderConstraints
import P.ExplicitBounds.F.FrobeniusLiftPowerConstraints
import P.ExplicitBounds.R.RelationMonomialConstraintSplitting

noncomputable section
namespace ArithBounds.DiscreteRules
open ArithmeticCore ArithmeticCore.ConstantTuple2
open AuxiliaryTheory AuxiliaryTheory.CoordinateModels.WittPolynomials MvPolynomial
open AuxiliaryTheory.CoordinateModels (LatticeExpression)

private theorem mem_satisfying_joinExpressions_iff {ι V : Type} [Fintype ι] [DecidableEq ι] {p : ℕ}
    [Fact p.Prime] {dep : ι → ℕ} {N : ℝ}
    {y : V → ι → ℤ} {q : truncatedSpace p dep (PrimeCoordinates.PrimeFieldClosure p) N} (x₀ :
        LatticeExpression (Constraint ι V)) (l : List (LatticeExpression
        (Constraint ι V))) :
    q ∈ expressionSubmodule p dep N y (LatticeExpression.joinExpressions x₀ l) ↔ q ∈ expressionSubmodule p dep N y x₀ ∧
        ∀ w ∈ l, q ∈ expressionSubmodule p dep N y w := by
  induction l with
  | nil => exact ⟨fun h => ⟨h, fun _ hw => absurd hw List.not_mem_nil⟩, fun h => h.1⟩
  | cons a l ih =>
    show q ∈ expressionSubmodule p dep N y a ⊓ expressionSubmodule p dep N y (LatticeExpression.joinExpressions x₀ l) ↔ _
    rw [Submodule.mem_inf, ih, List.forall_mem_cons]
    tauto

variable [Size2]

private theorem satisfying_fullGrid_le_reducedGrid {ι κ φ : Type} [Fintype ι] [Fintype κ] [Fintype φ]
    {n s k p : ℕ} [Fact p.Prime] {N : ℝ}
    {y : PrimeDefectBounds.PointBounds2 ι s (PrimeDefectBounds.tupleGridBound ι n s k) → PrimeDefectBounds.PrimeDefects ι κ φ s → ℤ}
    (i : Fin s) :
    expressionSubmodule p (PrimeDefectBounds.defectDepth ι κ φ n s) N y (PrimeDefectBounds.gridConstraint κ n i) ≤
        expressionSubmodule p (PrimeDefectBounds.defectDepth ι κ φ n s) N y (gridConstraint κ n i) := by
  intro q hq
  unfold PrimeDefectBounds.gridConstraint at hq
  unfold gridConstraint
  rw [mem_satisfying_joinExpressions_iff] at hq ⊢
  refine ⟨hq.1, fun w hw => ?_⟩
  obtain ⟨g, -, rfl⟩ := List.mem_map.1 hw
  exact hq.2 _ (List.mem_map.2 ⟨extendGridIndex g, by simp, rfl⟩)

theorem relation_monomial_constraint : RelationMonomialConstraint := by
  intro h ι κ φ _ _ _ n s k c1 c2 hKPos3 hNLeK2 hSLeK hCardLe30 z ρ u p _ N
      y' hρ hy i B A weightBound h₁ h₂ h₃
  obtain ⟨hm, hA⟩ := PrimeDefectBounds.relation_monomial_constraint h ι κ φ n s k c1 c2 hKPos3 hNLeK2 hSLeK hCardLe30
      z ρ u p N
      y' hρ hy i B A weightBound h₁ h₂ h₃
  exact ⟨hm, sup_le_sup_right (satisfying_fullGrid_le_reducedGrid i) _ hA⟩

theorem lift_power_constraint : LiftPowerConstraint := by
  intro h ι κ φ _ _ _ n s k c1 c2 hKPos3 hNLeK2 hSLeK hCardLe30 z ρ u p _ N
      y' hu hy i f gg E A weightBound h₀ h₁ h₂ h₃
  obtain ⟨hm, hA⟩ := PrimeDefectBounds.lift_power_constraint h ι κ φ n s k c1 c2 hKPos3 hNLeK2 hSLeK hCardLe30 z ρ u
      p N y'
      hu hy i f gg E A weightBound h₀ h₁ h₂ h₃
  exact ⟨hm, sup_le_sup_right (satisfying_fullGrid_le_reducedGrid i) _ hA⟩

theorem taylor_remainder_constraint : TaylorRemainderConstraint := by
  intro h ι κ φ _ _ _ n s k c1 c2 hKPos3 hNLeK2 hSLeK hCardLe30 z ρ u p _ N
      y' hy i C A otherWeight weightBound h₀ h₁ h₂ h₃
  obtain ⟨S, hS, hm, hA⟩ :=
      PrimeDefectBounds.taylor_remainder_constraint h ι κ φ n s k c1 c2 hKPos3 hNLeK2 hSLeK hCardLe30 z ρ u p N
          y' hy i C A otherWeight weightBound
      h₀ h₁ h₂ h₃
  exact ⟨S, hS, hm, satisfying_fullGrid_le_reducedGrid i hA⟩

end ArithBounds.DiscreteRules
