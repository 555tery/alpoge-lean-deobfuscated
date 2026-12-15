/- Reading edition
Proves that constraint expansion commutes with reduction and transfers finite stage
dimension estimates to eventual comparisons in the infinite depth lattice model.
-/

import P.Arithmetic.D.DimensionComparisonAndRuleTransfer

open Filter Topology
open scoped NNReal BigOperators
noncomputable section
namespace ArithmeticCore.G
open AuxiliaryTheory AuxiliaryTheory.EffectiveMixedShimuraModelForm
open AuxiliaryTheory.CoordinateModels (LatticeExpression ExponentVector InfiniteDepthScaling)

namespace ConstraintReduction
variable {ι : Type} [Fintype ι] [DecidableEq ι] {dep : ι → ℕ}

theorem exists_representative_of_blocks {l : ι} (hl : 0 < dep l) : ∃ β : SignedDigitExpansion dep, SignedDigitExpansion.slot β = l := ⟨⟨(l, 0), hl⟩, rfl⟩

theorem single_one_ne_zero (β : SignedDigitExpansion dep) : (Pi.single β 1 : SignedDigitExpansion dep → ℝ≥0) ≠ 0 := by
  intro h
  have := congrFun h β
  simp at this

theorem slot_weights_ne_zero (hd : ∀ l, 0 < dep l) {ω : ι → ℝ≥0} {l : ι} (hl : ω l ≠ 0) :
    (fun β : SignedDigitExpansion dep => ω (SignedDigitExpansion.slot β)) ≠ 0 := by
  obtain ⟨β, hβ⟩ := exists_representative_of_blocks (dep := dep) (hd l)
  intro h
  have := congrFun h β
  simp only [Pi.zero_apply] at this
  rw [hβ] at this
  exact hl this

theorem coordinate_list_ne_nil [Nonempty ι] (hd : ∀ l, 0 < dep l) : (Finset.univ : Finset (SignedDigitExpansion dep)).toList ≠ [] := by
  obtain ⟨l⟩ := ‹Nonempty ι›
  obtain ⟨β, -⟩ := exists_representative_of_blocks (dep := dep) (hd l)
  intro h
  have : β ∈ (Finset.univ : Finset (SignedDigitExpansion dep)).toList := Finset.mem_toList.2 (Finset.mem_univ β)
  rw [h] at this
  simp at this

theorem zero_has_log_budget_below {R : GrowthScale} {τ : ι → ℝ≥0} (hτ : ∀ l, 0 < τ l) : Admissible3 R τ 0 := by
  intro l
  refine ⟨⟨0, Filter.Eventually.of_forall fun i => by simp⟩, ?_⟩
  have e : (fun i => Real.log (max 1 |(((0 : ι → IntegerSequence) l i : ℤ) : ℝ)|)) = fun _ => 0 := by
    funext i
    simp
  rw [e]
  have e' : R.budget (fun _ => (0 : ℝ)) = 0 := by
    simp only [GrowthScale.budget, GrowthScale.ultralimitFiltration, zero_div]
    exact tendsto_const_nhds.limUnder_eq
  rw [e']
  exact_mod_cast hτ l

section All
variable (s : InfiniteDepthScaling) {R : GrowthScale} {τ : ι → ℝ≥0}

theorem M_of_zero_input [Nonempty ι] (hd : ∀ l, 0 < dep l) (h0 : Admissible3 R τ 0) :
    (InfiniteDepthScaling.M dep s (V := ι → IntegerSequence)).everyAtom fun a => Admissible3 R τ a.y ∧ a.SlotIndex := by
  have hNonzero := coordinate_list_ne_nil (dep := dep) hd
  unfold InfiniteDepthScaling.M
  split
  · rename_i h
    exact absurd h hNonzero
  · rename_i β l h
    refine (LatticeExpression.everyAtom_infList _ _ _).2 ⟨⟨⟨h0, Or.inl (single_one_ne_zero _)⟩, h0, Or.inr (single_one_ne_zero _)⟩, ?_⟩
    refine List.forall_mem_map.2 fun β' _ => ?_
    exact ⟨⟨h0, Or.inl (single_one_ne_zero β')⟩, h0, Or.inr (single_one_ne_zero β')⟩

theorem witt_coordinate_polynomial_of_zero_input [Nonempty ι] (hd : ∀ l, 0 < dep l) (h0 : Admissible3 R τ 0) :
    (InfiniteDepthScaling.CoordPolynomial dep s (V := ι → IntegerSequence)).everyAtom fun a => Admissible3 R τ a.y ∧ a.SlotIndex := by
  obtain ⟨l⟩ := ‹Nonempty ι›
  refine ⟨M_of_zero_input s hd h0, (LatticeExpression.everyAtom_supList _ _ _).2 ⟨⟨h0, Or.inr ?_⟩, ?_⟩⟩
  · exact slot_weights_ne_zero (ω := 1) (l := l) hd one_ne_zero
  · exact List.forall_mem_map.2 fun β _ => ⟨h0, Or.inl (single_one_ne_zero β)⟩

theorem constraint_atoms_bounded_nonzero [Nonempty ι] (hd : ∀ l, 0 < dep l) (h0 : Admissible3 R τ 0) {V : Type} {Y : V → ι → IntegerSequence}
    (hY : ∀ v, Admissible3 R τ (Y v)) {k : ℕ} {a : Constraint ι V} (ha : a.withinBounds k) :
    (InfiniteDepthScaling.S dep s (mapConstraint Y a)).everyAtom fun a => Admissible3 R τ a.y ∧ a.SlotIndex := by
  cases a with
  | t z T θ =>
    obtain ⟨⟨l, hl⟩, -⟩ := ha
    refine ⟨⟨M_of_zero_input s hd h0, hY z, Or.inl ?_⟩, witt_coordinate_polynomial_of_zero_input s hd h0⟩
    exact slot_weights_ne_zero (ω := fun l => if l ∈ T then 1 else 0) (l := l) hd (by simp [hl])
  | c ω γ =>
    obtain ⟨-, ⟨l, hl⟩, -⟩ := ha
    refine ⟨⟨M_of_zero_input s hd h0, h0, Or.inr ?_⟩, witt_coordinate_polynomial_of_zero_input s hd h0⟩
    exact slot_weights_ne_zero (l := l) hd (lt_of_lt_of_le one_half_pos hl).ne'

end All

section Map
variable (s : InfiniteDepthScaling) {V V' : Type} [Zero V] [Zero V'] (f : V → V') (hf : f 0 = 0)
include hf

theorem map_base2 : (InfiniteDepthScaling.M dep s (V := V)).map (StageDatum.map f) = InfiniteDepthScaling.M dep s := by
  unfold InfiniteDepthScaling.M
  generalize (Finset.univ : Finset (SignedDigitExpansion dep)).toList = L
  cases L with
  | nil => simp only [LatticeExpression.map, LatticeExpression.compose_atom, StageDatum.map, hf]
  | cons β l =>
    simp only [LatticeExpression.map, LatticeExpression.infList_compose, List.map_map, Function.comp_def, LatticeExpression.compose_inf, LatticeExpression.compose_atom, StageDatum.map,
      InfiniteDepthScaling.slotCell, InfiniteDepthScaling.volume3, hf]
    rfl

theorem map_cutoff : (InfiniteDepthScaling.CoordPolynomial dep s (V := V)).map (StageDatum.map f) = InfiniteDepthScaling.CoordPolynomial dep s := by
  have hM := map_base2 (dep := dep) s f hf
  simp only [LatticeExpression.map] at hM
  simp only [InfiniteDepthScaling.CoordPolynomial, LatticeExpression.map, LatticeExpression.compose_inf, hM]
  simp only [LatticeExpression.supList_compose, List.map_map, Function.comp_def, LatticeExpression.compose_atom, StageDatum.map, InfiniteDepthScaling.volume3, InfiniteDepthScaling.cut2, hf]

theorem map_constraint_stage (b : Constraint ι V) : (InfiniteDepthScaling.S dep s b).map (StageDatum.map f) = InfiniteDepthScaling.S dep s (mapConstraint f b) := by
  have hM := map_base2 (dep := dep) s f hf
  have hO := map_cutoff (dep := dep) s f hf
  simp only [LatticeExpression.map] at hM hO
  cases b with
  | t z T θ =>
    simp only [InfiniteDepthScaling.S, mapConstraint, LatticeExpression.map, LatticeExpression.compose_sup, LatticeExpression.compose_inf, hM, hO]
    rfl
  | c ω γ =>
    simp only [InfiniteDepthScaling.S, mapConstraint, LatticeExpression.map, LatticeExpression.compose_sup, LatticeExpression.compose_inf, hM, hO]
    simp only [LatticeExpression.compose_atom, StageDatum.map, InfiniteDepthScaling.cut2, hf]

end Map

theorem map_expanded_constraints (s : InfiniteDepthScaling) {U V V' : Type} [Zero V] [Zero V'] (f : V → V') (hf : f 0 = 0) (Y : U → V)
    (x : LatticeExpression (Constraint ι U)) :
    (x.compose_sum fun a => InfiniteDepthScaling.S dep s (mapConstraint Y a)).map (StageDatum.map f) =
      x.compose_sum fun a => InfiniteDepthScaling.S dep s (mapConstraint (fun v => f (Y v)) a) := by
  rw [LatticeExpression.map, LatticeExpression.compose_compose]
  refine congrArg (LatticeExpression.compose_sum · x) (funext fun a => ?_)
  have e : mapConstraint (fun v => f (Y v)) a = mapConstraint f (mapConstraint Y a) := by cases a <;> rfl
  rw [e, ← map_constraint_stage s f hf]
  rfl

theorem crtSplit_zero (i m : ℕ) : reduceAt i m (0 : ι → IntegerSequence) = 0 := by
  funext l
  simp [reduceAt]

theorem eventually_rel_eval_sub_reduction_le {X : ExponentVector} {R : GrowthScale} {τ : ι → ℝ≥0} (W : InfiniteDepthModel dep X R τ) (s : InfiniteDepthScaling) [Nonempty ι]
    (hd : ∀ l, 0 < dep l) (h0 : Admissible3 R τ 0) {V : Type} {Y : V → ι → IntegerSequence} (hY : ∀ v, Admissible3 R τ (Y v)) {k : ℕ}
    {q : LatticeExpression (Constraint ι V) × LatticeExpression (Constraint ι V)} (hq : q.1.everyAtom (Constraint.withinBounds k) ∧ q.2.everyAtom (Constraint.withinBounds k)) {δ : ℝ}
    (hδ : 0 < δ) :
    ∀ᶠ p in R.indexedPrimeFilter, |ValuedLattice.rel (W.eval s Y q.1) (W.eval s Y q.2) -
      ValuedLattice.rel (evalConstraintExpr s (W.ζ p) (W.E p) (W.σ p) (fun v l => Y v l p.1) q.1)
        (evalConstraintExpr s (W.ζ p) (W.E p) (W.σ p) (fun v l => Y v l p.1) q.2)| ≤ δ := by
  have hEventually30 := W.red (q.1.compose_sum fun a => InfiniteDepthScaling.S dep s (mapConstraint Y a)) (q.2.compose_sum fun a => InfiniteDepthScaling.S dep s (mapConstraint Y a))
    (hq.1.compose_sum fun _ ha => constraint_atoms_bounded_nonzero s hd h0 hY ha) (hq.2.compose_sum fun _ ha => constraint_atoms_bounded_nonzero s hd h0 hY ha)
  filter_upwards [Metric.tendsto_nhds.1 hEventually30 δ hδ] with p hp
  rw [map_expanded_constraints s _ (crtSplit_zero _ _), map_expanded_constraints s _ (crtSplit_zero _ _), Real.dist_eq, abs_sub_comm] at hp
  exact hp.le

end ConstraintReduction

open ConstraintReduction in
theorem limit_comparison_of_stage_comparison (X : ExponentVector) : LimitComparisonOfStageComparison X := by
  intro hD R ι _ _ dep τ W k V Y 𝒲 η hNonzero hKCondition hτ hY hFamilyCondition hη
  have hd : ∀ l, 0 < dep l := fun l => (hKCondition l).1
  have h0 : Admissible3 R τ 0 := zero_has_log_budget_below hτ
  obtain ⟨s, v₀, σ₀, hv₀, hSigmaSpec⟩ := hD dep R.n k 𝒲 (η / 2) hNonzero hKCondition hFamilyCondition (half_pos hη)
  refine ⟨s, ?_⟩
  have hEventually30 := (eventually_all_finite 𝒲.finite_toSet).2 fun q hq =>
    eventually_rel_eval_sub_reduction_le W s hd h0 hY (hFamilyCondition q hq) (mul_pos (half_pos hη) hv₀)
  filter_upwards [hEventually30, W.ex, W.hundred_le_lam.eventually_ge_atTop σ₀, W.small 1] with p hp hex hEventually17 hLogPowLe4
  obtain ⟨hℓ, hLocalConclusion⟩ := hSigmaSpec p.2 (W.W p.2) (W.ζ p) (W.σ p) (W.E p) (fun v l => Y v l p.1) hex.1 hex.2 hEventually17
    (by simpa using hLogPowLe4)
  refine ⟨_, hv₀.trans_le hℓ, fun q hq => ?_⟩
  refine (abs_sub_le _ _ _).trans ((add_le_add (hp q hq) (hLocalConclusion q hq)).trans ?_)
  nlinarith [mul_le_mul_of_nonneg_left hℓ (half_pos hη).le]
