/- Reading edition
Proves that mapping commutes with lattice expression constructors and scaling, then
identifies lifted evaluations and establishes vanishing at the origin under scaled
congruences.
-/

import P.Arithmetic.L.LiftedRuleRealizationCriteria

noncomputable section
namespace ArithmeticCore.E.LiftedConstraints
open AuxiliaryTheory
open AuxiliaryTheory.CoordinateModels (LatticeExpression InfiniteDepthScaling)

section CMFieldProperties2
variable {α β : Type}

theorem map_inf3 (g : α → β) (x y : LatticeExpression α) : (x ⊓ y).map g = x.map g ⊓ y.map g := rfl

theorem map_sup3 (g : α → β) (x y : LatticeExpression α) : (x ⊔ y).map g = x.map g ⊔ y.map g := rfl

theorem map_atom (g : α → β) (a : α) : (LatticeExpression.atom a).map g = LatticeExpression.atom (g a) := rfl

theorem map_inf_list (g : α → β) (x₀ : LatticeExpression α) (l : List (LatticeExpression α)) :
    (LatticeExpression.infList x₀ l).map g = LatticeExpression.infList (x₀.map g) (l.map (LatticeExpression.map g)) := by
  induction l with
  | nil => rfl
  | cons y l ih => exact congrArg (LatticeExpression.inf (y.map g)) ih

theorem map_join_expressions (g : α → β) (x₀ : LatticeExpression α) (l : List (LatticeExpression α)) :
    (LatticeExpression.joinExpressions x₀ l).map g = LatticeExpression.joinExpressions (x₀.map g) (l.map (LatticeExpression.map g)) := by
  induction l with
  | nil => rfl
  | cons y l ih => exact congrArg (LatticeExpression.sup (y.map g)) ih

theorem map_compose {γ : Type} (g : α → LatticeExpression β) (h : β → γ) (x : LatticeExpression α) :
    (x.compose_sum g).map h = x.compose_sum fun a => (g a).map h :=
  LatticeExpression.compose_compose _ _ _
end CMFieldProperties2

section InfiniteDepthScaling
variable {ι : Type} [Fintype ι] [DecidableEq ι] {dep : ι → ℕ} (s : InfiniteDepthScaling) {V V' : Type} [Zero V] [Zero V']
  (f : V → V') (hf : f 0 = 0)
include hf

theorem map_stage_datum_of_y_eq_zero (a : G.StageDatum dep V) (ha : a.y = 0) :
    a.map f = (⟨0, a.s, a.t, a.β⟩ : G.StageDatum dep V') := by
  unfold G.StageDatum.map
  rw [ha, hf]

theorem map_M2 : (G.InfiniteDepthScaling.M dep s (V := V)).map (G.StageDatum.map f) = G.InfiniteDepthScaling.M dep s (V := V') := by
  have hMapEq : ∀ b, (G.InfiniteDepthScaling.slotCell dep s b : LatticeExpression (G.StageDatum dep V)).map (G.StageDatum.map f) = G.InfiniteDepthScaling.slotCell dep s b := fun b =>
    congrArg₂ LatticeExpression.inf (congrArg LatticeExpression.atom (map_stage_datum_of_y_eq_zero f hf _ rfl))
      (congrArg LatticeExpression.atom (map_stage_datum_of_y_eq_zero f hf _ rfl))
  unfold G.InfiniteDepthScaling.M
  generalize (Finset.univ : Finset (G.SignedDigitExpansion dep)).toList = L
  cases L with
  | nil => exact congrArg LatticeExpression.atom (map_stage_datum_of_y_eq_zero f hf _ rfl)
  | cons b l =>
    rw [map_inf_list, hMapEq, List.map_map, show (LatticeExpression.map (G.StageDatum.map f) ∘ G.InfiniteDepthScaling.slotCell dep s) = G.InfiniteDepthScaling.slotCell dep s from
      funext hMapEq]

theorem map_witt_coordinate_polynomial2 : (G.InfiniteDepthScaling.CoordPolynomial dep s (V := V)).map (G.StageDatum.map f) = G.InfiniteDepthScaling.CoordPolynomial dep s (V := V') := by
  unfold G.InfiniteDepthScaling.CoordPolynomial
  rw [map_inf3, map_M2 s f hf, map_join_expressions, List.map_map, map_atom, map_stage_datum_of_y_eq_zero f hf _ rfl]
  congr 2
  refine List.map_congr_left fun b _ => ?_
  exact congrArg LatticeExpression.atom (map_stage_datum_of_y_eq_zero f hf _ rfl)

theorem map_S_map_constraint {W : Type} (g : W → V) (a : ArithmeticCore.Constraint ι W) :
    (G.InfiniteDepthScaling.S dep s (G.mapConstraint g a)).map (G.StageDatum.map f) = G.InfiniteDepthScaling.S dep s (G.mapConstraint (f ∘ g) a) := by
  cases a with
  | t z U θ =>
    simp only [G.mapConstraint, G.InfiniteDepthScaling.S]
    rw [map_sup3, map_inf3, map_M2 s f hf, map_witt_coordinate_polynomial2 s f hf, map_atom]
    rfl
  | c ω γ =>
    simp only [G.mapConstraint, G.InfiniteDepthScaling.S]
    rw [map_sup3, map_inf3, map_M2 s f hf, map_witt_coordinate_polynomial2 s f hf, map_atom, map_stage_datum_of_y_eq_zero f hf _ rfl]
    rfl
end InfiniteDepthScaling

theorem eval_constraint_eq_mapped_lift : mappedLiftEvaluationIdentity := by
  intro T s p _ _ W ζ σ E y' h0 b x
  have hf : (fun v : CoordinateFamily T => fun l => ((y' v.1 l : ℤ) : ZMod (p ^ T.n))) 0 = 0 := funext h0
  unfold G.evalConstraintExpr up
  rw [map_compose]
  refine congrArg (LatticeExpression.eval _) (congrArg (fun F => LatticeExpression.compose_sum F x) (funext fun a => ?_))
  exact (map_S_map_constraint s (fun v : CoordinateFamily T => fun l => ((y' v.1 l : ℤ) : ZMod (p ^ T.n))) hf
    (fun v => ((v, b) : CoordinateFamily T)) a).symm

theorem lifted_constraint_estimate_of_zero : liftCongrZeroAtOrigin := by
  intro T Q J q y e p y' hY hV hR l
  have hy : y T.o l = 0 := by rw [hV.zero]; rfl
  have he : e T.o l = 0 := by rw [hV.small T.o hY.zero]; rfl
  have h := hR T.o l
  rw [hy, he, pow_zero, one_mul] at h
  have h' : ((y' T.o l : ℤ) : ZMod (p ^ T.n)) = ((0 : ℤ) : ZMod (p ^ T.n)) :=
    (ZMod.intCast_eq_intCast_iff _ _ _).2 (by rw [Nat.cast_pow]; exact h)
  rw [h', Int.cast_zero]

end ArithmeticCore.E.LiftedConstraints
