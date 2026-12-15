/- Reading edition
Transfers the standard frame comparison estimate to arbitrary frames by deriving equality
of relative lattice values from invariance of expression valuations.
-/

import P.NumberFields.W.WittComparisonReductionStatementsPart3

open scoped NNReal BigOperators
noncomputable section
namespace ArithmeticCore.NumberFields.CMFieldProperties2.ScaledWittComparison
open AuxiliaryTheory AuxiliaryTheory.CoordinateModels ArithmeticCore.NumberFields
open AuxiliaryTheory.PrimeCoordinates (PrimeFieldClosure)

private theorem rel_eval_eq_of_val_eval_eq {α L : Type} [Lattice L] [ValuedLattice L] {f g : α → L}
    (h : ∀ x : LatticeExpression α, ValuedLattice.val (x.eval f) = ValuedLattice.val (x.eval g)) (x y : LatticeExpression α) :
    ValuedLattice.rel (x.eval f) (y.eval f) = ValuedLattice.rel (x.eval g) (y.eval g) := by
  have hxy := h (.inf x y)
  simp only [LatticeExpression.eval] at hxy
  simp only [ValuedLattice.rel, h x, hxy]

private theorem standard_matrix_isFrame {ι : Type} [Fintype ι] [DecidableEq ι] (dep : ι → ℕ) (p : ℕ) [Fact p.Prime] :
    IsFrame2 (Matrix.of (standardFrame dep p)) := by
  unfold IsFrame2
  have hrows : (fun α l => (Matrix.of (standardFrame dep p) α l).coeff 0) =
      fun α => Pi.basisFun (PrimeFieldClosure p) (G.IsPlaneNorm dep) α := by
    funext α l
    by_cases hl : l = α
    · subst hl; simp [standardFrame]
    · simp [standardFrame, hl]
  rw [hrows]
  exact (Pi.basisFun (PrimeFieldClosure p) (G.IsPlaneNorm dep)).linearIndependent

theorem frame_comparison_of_standard : frameComparisonOfStandard := by
  intro hF hU ι _ _ dep n k hι hN hk ε hε scaleParam coeffParam hc A ρ v₀ σ₀ hA hv₀ hP p _ _ W ζ ξ σ l B _ _ Z w V y hC hY hw
    hσ hp
  obtain ⟨E, hE, -⟩ := hC.transport (I := Empty) (τ := fun _ => Unit) Z (Matrix.of w) (fun i => i.elim)
    (fun i => i.elim) hY hw (fun i => i.elim)
  have hrel := rel_eval_eq_of_val_eval_eq (fun x => hF p W n ζ ξ (σ ^ 2) σ l dep Z w E (standardFrame dep p) x hC hY hw hE
    (standard_matrix_isFrame dep p))
  have hbase : scaledRelativeMass ξ Z w σ ⟨A, ε, hA, hε⟩ = scaledRelativeMass ξ E (standardFrame dep p) σ ⟨A, ε, hA, hε⟩ := hrel _ _
  obtain ⟨h1, h2⟩ := hU dep n k hι hN hk ε hε scaleParam coeffParam hc A ρ v₀ σ₀ hA hv₀ hP p W ζ ξ σ l E y hC hE hσ hp
  refine ⟨hbase ▸ h1, fun x x' hx hx' hk' => ?_⟩
  rw [hbase]
  convert h2 x x' hx hx' hk' using 3
  exact hrel _ _

end ArithmeticCore.NumberFields.CMFieldProperties2.ScaledWittComparison
