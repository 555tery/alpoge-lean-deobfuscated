/- Reading edition
Uses zero substitution and compatibility with finite meets and joins to identify standard
frame evaluations of the base, cutoff and constant constraints.
-/

import P.NumberFields.W.WittComparisonReductionStatementsPart3

open scoped NNReal
noncomputable section
namespace ArithmeticCore.NumberFields.CMFieldProperties2.ScaledWittComparison
open AuxiliaryTheory AuxiliaryTheory.EffectiveMixedShimuraModelForm AuxiliaryTheory.CoordinateModels ArithmeticCore.NumberFields
open AuxiliaryTheory.PrimeCoordinates (ResidueClosureModel)

namespace StandardFrameEvaluation

variable {ι : Type} [Fintype ι] [DecidableEq ι] {dep : ι → ℕ}

abbrev is_trivial_scaling (V : Type) [Zero V] : G.StageDatum dep Unit → G.StageDatum dep V := G.StageDatum.map fun _ => (0 : V)

theorem map_inf_list2 {α β : Type} (f : α → β) (x : LatticeExpression α) (l : List (LatticeExpression α)) :
    (LatticeExpression.infList x l).map f = LatticeExpression.infList (x.map f) (l.map (LatticeExpression.map f)) := by
  induction l with
  | nil => rfl
  | cons y l ih => exact congrArg (LatticeExpression.inf (y.map f)) ih

theorem map_join_expressions2 {α β : Type} (f : α → β) (x : LatticeExpression α) (l : List (LatticeExpression α)) :
    (LatticeExpression.joinExpressions x l).map f = LatticeExpression.joinExpressions (x.map f) (l.map (LatticeExpression.map f)) := by
  induction l with
  | nil => rfl
  | cons y l ih => exact congrArg (LatticeExpression.sup (y.map f)) ih

variable (dep) (s : InfiniteDepthScaling) (V : Type) [Zero V]

theorem map_scaling_m_of_unit : (G.InfiniteDepthScaling.M dep s (V := Unit)).map (is_trivial_scaling V) =
    G.InfiniteDepthScaling.M dep s (V := V) := by
  unfold G.InfiniteDepthScaling.M
  split
  · rfl
  · rw [map_inf_list2, List.map_map]
    rfl

theorem map_scaling_expression_of_unit : (G.InfiniteDepthScaling.CoordPolynomial dep s (V :=
    Unit)).map (is_trivial_scaling V) = G.InfiniteDepthScaling.CoordPolynomial dep s (V := V) := by
  show LatticeExpression.inf (LatticeExpression.map _ _) (LatticeExpression.map _ _) = _
  rw [map_scaling_m_of_unit, map_join_expressions2, List.map_map]
  rfl

theorem map_constant_constraint (ω : ι → ℝ≥0) (γ : ℝ) :
    (G.InfiniteDepthScaling.S dep s (V := Unit) (.c ω γ)).map (is_trivial_scaling V) =
        G.InfiniteDepthScaling.S dep s (V := V) (.c ω γ) := by
  show LatticeExpression.sup (LatticeExpression.inf (LatticeExpression.map _ _) _) (LatticeExpression.map _ _) = _
  rw [map_scaling_m_of_unit, map_scaling_expression_of_unit]
  rfl

variable {dep} {p : ℕ} [Fact p.Prime] [NeZero p] {W : ResidueClosureModel p} {n : ℕ} {ζ : PrimePowerCombination W n}
    {ξ : WittFrameCombination W n}
  {κ : ℝ} {l : ℝ≥0} {E : G.IsPlaneNorm dep → SampleDomain → ZMod (p ^ n)}

omit [Fintype ι] [DecidableEq ι] in
theorem shear_zero3 {A M : Type} [Zero A] [AddZeroClass M] [SMulWithZero A M] (w : G.IsPlaneNorm dep → M) :
    G.survives dep (0 : ι → A) w = w := by
  funext ⟨β, b⟩
  cases b <;> simp [G.survives]

omit [Fintype ι] [NeZero p] in
theorem matrix_of_standard_frame_eq_one : Matrix.of (standardFrame dep p) = 1 := by
  ext α γ
  simp [standardFrame, Matrix.one_apply, Pi.single_apply, eq_comm]

theorem standard_stage_comp_zero_eq (hc : AuxiliaryEstimates ζ ξ κ l) (hE : Uniform2 fun ω α => E α ω) (σ : ℝ) :
    stageSubmodule2 ξ E (standardFrame dep p) σ ∘ is_trivial_scaling (ι → ResidueClosureWittVectors p) =
        G.stageSubspace ζ E σ ∘ is_trivial_scaling (ι → ZMod (p ^ n)) := by
  funext x
  simp only [Function.comp_apply, stageSubmodule2, G.stageSubspace, G.StageDatum.map]
  rw [shear_zero3, shear_zero3, matrix_of_standard_frame_eq_one, hc.spanningFamily.base E _ hE]

end StandardFrameEvaluation
open StandardFrameEvaluation in
theorem standard_frame_evaluation : StandardFrameEvaluation := by
  intro ι _ _ dep p _ _ W n ζ ξ κ l E hc hE σ s
  have key := standard_stage_comp_zero_eq hc hE σ
  have hM : (G.InfiniteDepthScaling.M dep s (V := ι → ResidueClosureWittVectors p)).eval (stageSubmodule2 ξ E (standardFrame dep p) σ) =
      (G.InfiniteDepthScaling.M dep s (V := ι → ZMod (p ^ n))).eval (G.stageSubspace ζ E σ) := by
    rw [← map_scaling_m_of_unit dep s (ι → ResidueClosureWittVectors p), ← map_scaling_m_of_unit dep s (ι →
        ZMod (p ^ n)), LatticeExpression.eval_map2, LatticeExpression.eval_map2, key]
  have hO : (G.InfiniteDepthScaling.CoordPolynomial dep s (V := ι → ResidueClosureWittVectors p)).eval
      (stageSubmodule2 ξ E (standardFrame dep p) σ) =
      (G.InfiniteDepthScaling.CoordPolynomial dep s (V := ι → ZMod (p ^ n))).eval (G.stageSubspace ζ E σ) := by
    rw [← map_scaling_expression_of_unit dep s (ι → ResidueClosureWittVectors p),
        ← map_scaling_expression_of_unit dep s (ι → ZMod (p ^ n)), LatticeExpression.eval_map2,
        LatticeExpression.eval_map2, key]
  refine ⟨hM, hO, ?_, fun ω γ => ?_⟩
  · simp only [scaledRelativeMass, G.stageRelativeDimension, hM, hO]
  · rw [← map_constant_constraint dep s (ι → ResidueClosureWittVectors p), ← map_constant_constraint dep s (ι →
      ZMod (p ^ n)), LatticeExpression.eval_map2, LatticeExpression.eval_map2, key]

end ArithmeticCore.NumberFields.CMFieldProperties2.ScaledWittComparison
