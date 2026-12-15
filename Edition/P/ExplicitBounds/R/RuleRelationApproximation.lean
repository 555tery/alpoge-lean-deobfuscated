/- Reading edition
Shows that mapping lifted expressions recovers finite field evaluation and combines atom
count and valuation estimates to bound errors in rule relations by 2wε.
-/

import P.ExplicitBounds.R.RuleExpressionListBounds
import P.ExplicitBounds.L.LiftedConstraintAtomCounts
import P.ExplicitBounds.L.LiftedStageAtomValidity
import P.ExplicitBounds.W.WeightedListInequalityTransfer

noncomputable section

namespace ArithBounds.LatticeRealization
open AuxiliaryTheory ArithmeticCore
open AuxiliaryTheory.CoordinateModels (LatticeExpression InfiniteDepthScaling)
open AuxiliaryTheory.CoordinateModels.AuxiliaryEstimate (atomCount)

section CMFieldProperties2

variable {α β : Type}

private theorem map_inf3 (g : α → β) (x y : LatticeExpression α) : (x ⊓ y).map g = x.map g ⊓ y.map g := rfl

private theorem map_sup3 (g : α → β) (x y : LatticeExpression α) : (x ⊔ y).map g = x.map g ⊔ y.map g := rfl

private theorem map_atom (g : α → β) (a : α) : (LatticeExpression.atom a).map g = LatticeExpression.atom (g a) := rfl

private theorem map_infList (g : α → β) (x₀ : LatticeExpression α) (l : List (LatticeExpression α)) :
    (LatticeExpression.infList x₀ l).map g = LatticeExpression.infList (x₀.map g) (l.map (LatticeExpression.map g)) := by
  induction l with
  | nil => rfl
  | cons y l ih => exact congrArg (LatticeExpression.inf (y.map g)) ih

private theorem map_joinExpressions (g : α → β) (x₀ : LatticeExpression α) (l : List (LatticeExpression α)) :
    (LatticeExpression.joinExpressions x₀ l).map g = LatticeExpression.joinExpressions (x₀.map g) (l.map (LatticeExpression.map g)) := by
  induction l with
  | nil => rfl
  | cons y l ih => exact congrArg (LatticeExpression.sup (y.map g)) ih

private theorem map_compose {γ : Type} (g : α → LatticeExpression β) (h : β → γ) (x : LatticeExpression α) :
    (x.compose_sum g).map h = x.compose_sum fun a => (g a).map h :=
  LatticeExpression.compose_compose _ _ _

end CMFieldProperties2

section InfiniteDepthScaling

variable {ι : Type} {dep : ι → ℕ} (s : InfiniteDepthScaling) {V V' : Type} [Zero V] [Zero V'] (f : V → V')
  (hf : f 0 = 0)
include hf

private theorem map_stageDatum_of_y_zero (a : G.StageDatum dep V) (ha : a.y = 0) :
    a.map f = (⟨0, a.s, a.t, a.β⟩ : G.StageDatum dep V') := by
  unfold G.StageDatum.map
  rw [ha, hf]

variable [Fintype ι] [DecidableEq ι]

private theorem map_scale_M :
    (G.InfiniteDepthScaling.M dep s (V := V)).map (G.StageDatum.map f) = G.InfiniteDepthScaling.M dep s (V := V') := by
  have hStageMap : ∀ b, (G.InfiniteDepthScaling.slotCell dep s b : LatticeExpression (G.StageDatum dep V)).map (G.StageDatum.map f) =
      G.InfiniteDepthScaling.slotCell dep s b := fun b =>
    congrArg₂ LatticeExpression.inf (congrArg LatticeExpression.atom (map_stageDatum_of_y_zero f hf _ rfl))
      (congrArg LatticeExpression.atom (map_stageDatum_of_y_zero f hf _ rfl))
  unfold G.InfiniteDepthScaling.M
  generalize (Finset.univ : Finset (G.SignedDigitExpansion dep)).toList = L
  cases L with
  | nil => exact congrArg LatticeExpression.atom (map_stageDatum_of_y_zero f hf _ rfl)
  | cons b l =>
    rw [map_infList, hStageMap, List.map_map,
      show LatticeExpression.map (G.StageDatum.map f) ∘ G.InfiniteDepthScaling.slotCell dep s =
          G.InfiniteDepthScaling.slotCell dep s from funext hStageMap]

private theorem map_wittCoordinatePolynomial :
    (G.InfiniteDepthScaling.CoordPolynomial dep s (V := V)).map (G.StageDatum.map f) =
        G.InfiniteDepthScaling.CoordPolynomial dep s (V := V') := by
  unfold G.InfiniteDepthScaling.CoordPolynomial
  rw [map_inf3, map_scale_M s f hf, map_joinExpressions, List.map_map, map_atom,
    map_stageDatum_of_y_zero f hf _ rfl]
  congr 2
  exact List.map_congr_left fun b _ => congrArg LatticeExpression.atom (map_stageDatum_of_y_zero f hf _ rfl)

private theorem map_scale_S_mapConstraint {W : Type} (g : W → V) (a : ArithmeticCore.Constraint ι W) :
    (G.InfiniteDepthScaling.S dep s (G.mapConstraint g a)).map (G.StageDatum.map f) =
        G.InfiniteDepthScaling.S dep s (G.mapConstraint (f ∘ g) a) := by
  cases a with
  | t z U θ =>
    simp only [G.mapConstraint, G.InfiniteDepthScaling.S]
    rw [map_sup3, map_inf3, map_scale_M s f hf, map_wittCoordinatePolynomial s f hf, map_atom]
    rfl
  | c ω γ =>
    simp only [G.mapConstraint, G.InfiniteDepthScaling.S]
    rw [map_sup3, map_inf3, map_scale_M s f hf, map_wittCoordinatePolynomial s f hf, map_atom,
      map_stageDatum_of_y_zero f hf _ rfl]
    rfl

end InfiniteDepthScaling

theorem evalExpr_eq_eval_mapped_lift (T : ArithmeticCore.RuleSystem) (s : InfiniteDepthScaling) (p : ℕ) [Fact p.Prime] [NeZero p]
    (W : PrimeCoordinates.ResidueClosureModel p) (ζ : EffectiveMixedShimuraModelForm.PrimePowerCombination W T.n) (σ : ℝ)
    (E : G.IsPlaneNorm T.dep → PrimeCoordinates.SampleDomain → ZMod (p ^ T.n)) (y' : T.V → T.ι → ℤ)
    (hy' : ∀ l, ((y' T.o l : ℤ) : ZMod (p ^ T.n)) = 0) (b : Bool) (x : LatticeExpression (ArithmeticCore.Constraint
        T.ι T.V)) :
    G.evalConstraintExpr s ζ E σ y' x =
      ((scaleTagged T s b x).map
        (G.StageDatum.map
            fun v : TaggedVertex T => fun l => ((y' v.1 l : ℤ) : ZMod (p ^ T.n)))).eval
        (G.stageSubspace ζ E σ) := by
  unfold G.evalConstraintExpr scaleTagged
  rw [map_compose]
  refine congrArg (LatticeExpression.eval _) (congrArg (fun F => LatticeExpression.compose_sum F x) (funext fun a => ?_))
  exact (map_scale_S_mapConstraint s (fun v : TaggedVertex T => fun l => ((y' v.1 l : ℤ) : ZMod (p ^ T.n)))
    (funext hy') (fun v => ((v, b) : TaggedVertex T)) a).symm

theorem liftCongr_zero_at_origin (T : ArithmeticCore.RuleSystem) (Q : ℕ) (J : ℝ) (q : ℕ) (y : T.V → T.ι → ℤ)
    (e : T.V → T.ι → ℕ) (p : ℕ) (y' : T.V → T.ι → ℤ) (hT : T.WellFormed) (hV :
        ArithmeticCore.E.AdmissibleCoordinates T Q J q y e)
    (hy' : ∀ v, ArithmeticCore.E.scaledCongruence q ((p : ℤ) ^ T.n) (y v) (e v) (y' v)) (l : T.ι) :
    ((y' T.o l : ℤ) : ZMod (p ^ T.n)) = 0 := by
  have h := hy' T.o l
  rw [hV.zero, hV.small T.o hT.zero] at h
  simp only [Pi.zero_apply, pow_zero, one_mul] at h
  rw [ZMod.intCast_zmod_eq_zero_iff_dvd, Nat.cast_pow]
  exact Int.modEq_zero_iff_dvd.1 h

private theorem rule_expression_bounds : certificateListBounds :=
  assemble_rule_expression_bounds atomCount_lifted_expression_le false_lift_atoms_valid true_lift_t_atoms_valid
      rule_K_atomCount_and_piece_bounds
    rule_bounds_of_valid

private theorem AlmostSuperadditive.rel_eval_approx_of_mem {T : ArithmeticCore.RuleSystem} {s : InfiniteDepthScaling} {m : ℕ}
    {dp : T.V → T.ι → ℝ} {w : ℕ} {ε : ℝ} (L : AlmostSuperadditive T s m dp w ε) (h : StandingAssumptions T s m)
    (hε : 0 ≤ ε) (hw : 35 * m ^ 3 ≤ w) {p : ℕ} [Fact p.Prime] [NeZero p] {W : PrimeCoordinates.ResidueClosureModel p}
    (ζ : EffectiveMixedShimuraModelForm.PrimePowerCombination W T.n) (σ : ℝ) (E : G.IsPlaneNorm T.dep →
        PrimeCoordinates.SampleDomain → ZMod (p ^
        T.n))
    (y' : T.V → T.ι → ℤ) (hy' : ∀ l, ((y' T.o l : ℤ) : ZMod (p ^ T.n)) = 0)
    (hConstraintBound2 : L.approximates T (certificateList T s) ζ σ E
        (fun v l => ((y' v l : ℤ) : ZMod (p ^ T.n))))
    (b b' : Bool) (u u' : LatticeExpression (ArithmeticCore.Constraint T.ι T.V)) (h₁ : scaleTagged T s b u ∈ certificateList T s)
    (h₂ : scaleTagged T s b u ⊓ scaleTagged T s b' u' ∈ certificateList T s) :
    |ValuedLattice.rel (L.evalScaled T b u) (L.evalScaled T b' u') -
        ValuedLattice.rel (G.evalConstraintExpr s ζ E σ y' u) (G.evalConstraintExpr s ζ E σ y' u')| ≤ 2 * (w * ε) := by
  have hWeightMulLe : ∀ x ∈ certificateList T s, (atomCount x : ℝ) * ε ≤ w * ε := fun x hx =>
    mul_le_mul_of_nonneg_right (by exact_mod_cast ((rule_expression_bounds T s m h).1 x hx).2.trans hw)
      hε
  rw [evalExpr_eq_eval_mapped_lift T s p W ζ σ E y' hy' b u,
    evalExpr_eq_eval_mapped_lift T s p W ζ σ E y' hy' b' u', two_mul]
  exact abs_rel_sub_le _ _ _ _ _ _ ((hConstraintBound2 _ h₁).trans (hWeightMulLe _ h₁))
      ((hConstraintBound2 _ h₂).trans (hWeightMulLe _ h₂))

theorem AlmostSuperadditive.rule_rel_approx_bounds {T : ArithmeticCore.RuleSystem} {s : InfiniteDepthScaling} {m : ℕ}
    {dp : T.V → T.ι → ℝ} {w : ℕ} {ε : ℝ} (L : AlmostSuperadditive T s m dp w ε) (h : StandingAssumptions T s m)
    (hε : 0 ≤ ε) (hw : 35 * m ^ 3 ≤ w) (p : ℕ) [Fact p.Prime] [NeZero p] (W : PrimeCoordinates.ResidueClosureModel p)
    (ζ : EffectiveMixedShimuraModelForm.PrimePowerCombination W T.n) (σ : ℝ) (E : G.IsPlaneNorm T.dep →
        PrimeCoordinates.SampleDomain → ZMod (p ^
        T.n))
    (y' : T.V → T.ι → ℤ) (hy' : ∀ l, ((y' T.o l : ℤ) : ZMod (p ^ T.n)) = 0)
    (hConstraintBound2 : L.approximates T (certificateList T s) ζ σ E
        (fun v l => ((y' v l : ℤ) : ZMod (p ^ T.n))))
    (r : ArithmeticCore.Rule2 T.ι T.V) (hr : r ∈ T.rules) :
    |ValuedLattice.rel (L.evalScaled T true r.S) (L.evalScaled T false (r.K T.o)) -
        ValuedLattice.rel (G.evalConstraintExpr s ζ E σ y' r.S) (G.evalConstraintExpr s ζ E σ y' (r.K T.o))| ≤ 2 * (w * ε)
            ∧
      ∀ f ∈ r.pl, |ValuedLattice.rel (L.evalScaled T true r.S) (L.evalScaled T false f.P) -
          ValuedLattice.rel (G.evalConstraintExpr s ζ E σ y' r.S) (G.evalConstraintExpr s ζ E σ y' f.P)| ≤ 2 * (w * ε) ∧
        |ValuedLattice.rel (L.evalScaled T true r.S) (L.evalScaled T true (.atom (.t r.z {f.ϖ} r.θ))) -
          ValuedLattice.rel (G.evalConstraintExpr s ζ E σ y' r.S) (G.evalConstraintExpr s ζ E σ y' (.atom (.t r.z {f.ϖ} r.θ)))| ≤
          2 * (w * ε) := by
  have hmem := (rule_expression_bounds T s m h).2.2 r hr
  have key := L.rel_eval_approx_of_mem h hε hw ζ σ E y' hy' hConstraintBound2
  exact ⟨key _ _ _ _ hmem.1 hmem.2.1, fun f hf =>
    ⟨key _ _ _ _ hmem.1 (hmem.2.2 f hf).1, key _ _ _ _ hmem.1 (hmem.2.2 f hf).2⟩⟩

end ArithBounds.LatticeRealization
