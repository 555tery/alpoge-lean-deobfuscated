/- Reading edition
Uses elementary row additions and invariance of lattice expressions under zero
substitution to identify the dimensions of translated and untranslated filtration
expressions.
-/

import P.NumberFields.W.WittComparisonReductionStatementsPart2
import P.Arithmetic.S.ScaleEvaluationAndResidueReduction

open Filter MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace ArithmeticCore.NumberFields.CMFieldProperties2.ScaledWittComparison
open AuxiliaryTheory AuxiliaryTheory.EffectiveMixedShimuraModelForm AuxiliaryTheory.CoordinateModels AuxiliaryTheory.CoordinateModels.AuxiliaryEstimate ArithmeticCore.NumberFields
open AuxiliaryTheory.PrimeCoordinates (ResidueClosureModel)

private theorem eval_congr_of_every_atom {α L : Type} [Lattice L] {f g : α → L} {x : LatticeExpression α} (h : x.everyAtom fun a => f a = g a) :
    x.eval f = x.eval g := by
  induction x with
  | atom a => exact h
  | sup x y ih ih' => exact congrArg₂ (· ⊔ ·) (ih h.1) (ih' h.2)
  | inf x y ih ih' => exact congrArg₂ (· ⊓ ·) (ih h.1) (ih' h.2)

section InfiniteDepthScaling
variable {ι : Type} [Fintype ι] [DecidableEq ι] {dep : ι → ℕ}

private def isFixedOrderedStage {V : Type} [Zero V] (x : G.StageDatum dep V) : Prop := x.y = 0 ∧ x.s ≤ x.t

omit [Fintype ι] in
private theorem everyAtom_slotCell_fixed_ordered {V : Type} [Zero V] (s : InfiniteDepthScaling) (β : G.SignedDigitExpansion dep) : (G.InfiniteDepthScaling.slotCell dep s (V := V) β).everyAtom isFixedOrderedStage :=
  ⟨⟨rfl, le_rfl⟩, ⟨rfl, fun _ => zero_le⟩⟩

private theorem every_atom_scaling_m {V : Type} [Zero V] (s : InfiniteDepthScaling) : (G.InfiniteDepthScaling.M dep s (V := V)).everyAtom isFixedOrderedStage := by
  unfold G.InfiniteDepthScaling.M
  split
  · exact ⟨rfl, le_rfl⟩
  · refine (LatticeExpression.everyAtom_infList _ _ _).2 ⟨everyAtom_slotCell_fixed_ordered s _, fun x hx => ?_⟩
    obtain ⟨β, -, rfl⟩ := List.mem_map.1 hx
    exact everyAtom_slotCell_fixed_ordered s β

private theorem every_atom_scaling_expression {V : Type} [Zero V] (s : InfiniteDepthScaling) : (G.InfiniteDepthScaling.CoordPolynomial dep s (V := V)).everyAtom isFixedOrderedStage := by
  refine ⟨every_atom_scaling_m s, (LatticeExpression.everyAtom_supList _ _ _).2 ⟨⟨rfl, fun _ => zero_le⟩, fun x hx => ?_⟩⟩
  obtain ⟨β, -, rfl⟩ := List.mem_map.1 hx
  exact ⟨rfl, le_rfl⟩

private theorem map_zero_base {V V' : Type} [Zero V] [Zero V'] (s : InfiniteDepthScaling) :
    (G.InfiniteDepthScaling.M dep s (V := V)).map (G.StageDatum.map fun _ => (0 : V')) = G.InfiniteDepthScaling.M dep s (V := V') := by
  unfold G.InfiniteDepthScaling.M
  rcases h : (Finset.univ : Finset (G.SignedDigitExpansion dep)).toList with _ | ⟨β, l⟩
  · rfl
  · simp only [LatticeExpression.map, LatticeExpression.infList_compose, List.map_map]
    rfl

private theorem map_zero_cutoff {V V' : Type} [Zero V] [Zero V'] (s : InfiniteDepthScaling) :
    (G.InfiniteDepthScaling.CoordPolynomial dep s (V := V)).map (G.StageDatum.map fun _ => (0 : V')) = G.InfiniteDepthScaling.CoordPolynomial dep s (V := V') := by
  unfold G.InfiniteDepthScaling.CoordPolynomial
  show LatticeExpression.compose_sum _ (LatticeExpression.inf _ _) = LatticeExpression.inf _ _
  rw [LatticeExpression.compose_sum]
  congr 1
  · exact map_zero_base s
  · rw [LatticeExpression.supList_compose, List.map_map]
    rfl

private theorem eval_base_congr_on_zero {V V' L : Type} [Zero V] [Zero V'] [Lattice L] (s : InfiniteDepthScaling) (f : G.StageDatum dep V → L)
    (g : G.StageDatum dep V' → L) (h : ∀ a b e, f ⟨0, a, b, e⟩ = g ⟨0, a, b, e⟩) :
    (G.InfiniteDepthScaling.M dep s (V := V)).eval f = (G.InfiniteDepthScaling.M dep s (V := V')).eval g := by
  rw [← map_zero_base (V := V) (V' := V') s, LatticeExpression.eval_map2]
  refine eval_congr_of_every_atom (LatticeExpression.everyAtom.mono (fun x hx => ?_) (every_atom_scaling_m s))
  obtain ⟨y, a, b, e⟩ := x
  obtain ⟨rfl, -⟩ := hx
  exact h a b e

private theorem eval_cutoff_congr_on_zero {V V' L : Type} [Zero V] [Zero V'] [Lattice L] (s : InfiniteDepthScaling) (f : G.StageDatum dep V → L)
    (g : G.StageDatum dep V' → L) (h : ∀ a b e, f ⟨0, a, b, e⟩ = g ⟨0, a, b, e⟩) :
    (G.InfiniteDepthScaling.CoordPolynomial dep s (V := V)).eval f = (G.InfiniteDepthScaling.CoordPolynomial dep s (V := V')).eval g := by
  rw [← map_zero_cutoff (V := V) (V' := V') s, LatticeExpression.eval_map2]
  refine eval_congr_of_every_atom (LatticeExpression.everyAtom.mono (fun x hx => ?_) (every_atom_scaling_expression s))
  obtain ⟨y, a, b, e⟩ := x
  obtain ⟨rfl, -⟩ := hx
  exact h a b e
end InfiniteDepthScaling

section Frame
variable {ι : Type} [Fintype ι] [DecidableEq ι] {dep : ι → ℕ} {p : ℕ} [Fact p.Prime]

omit [Fintype ι] [DecidableEq ι] in
private theorem shear_zero2 {A M : Type} [Semiring A] [AddCommMonoid M] [Module A M] (w : G.IsPlaneNorm dep → M) :
    G.survives dep (0 : ι → A) w = w := by
  funext ⟨β, b⟩
  cases b <;> simp [G.survives]

omit [Fintype ι] in
private theorem standard_frame_matrix_eq_one : Matrix.of (standardFrame dep p) = 1 := by
  ext α l
  by_cases h : α = l
  · subst h
    simp [standardFrame]
  · simp [standardFrame, h, Ne.symm h]

private theorem linear_independent_update_add_smul {K V ι : Type*} [Field K] [AddCommGroup V] [Module K V] [Fintype ι]
    [DecidableEq ι] {v : ι → V} (hWitness : LinearIndependent K v) {i j : ι} (hij : i ≠ j) (c : K) :
    LinearIndependent K (Function.update v i (v i + c • v j)) := by
  rw [Fintype.linearIndependent_iff] at hWitness ⊢
  intro g hg
  have sum : ∀ u : ι → K, ∑ k, u k • Function.update v i (v i + c • v j) k = ∑ k, u k • v k + (u i * c) • v j := by
    intro u
    have : ∀ k, u k • Function.update v i (v i + c • v j) k = u k • v k + if k = i then (u i * c) • v j else 0 := by
      intro k
      by_cases hk : k = i
      · subst hk
        simp [smul_add, mul_smul]
      · simp [hk]
    simp only [this, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
  rw [sum] at hg
  have hg' : ∑ k, ((g + Pi.single j (g i * c) : ι → K)) k • v k = 0 := by
    simp only [Pi.add_apply, add_smul, Finset.sum_add_distrib, Pi.single_apply, ite_smul, zero_smul,
      Finset.sum_ite_eq', Finset.mem_univ, ite_true]
    exact hg
  have hi := hWitness _ hg' i
  simp only [Pi.add_apply, Pi.single_apply, hij, ite_false, add_zero] at hi
  intro k
  have hk := hWitness _ hg' k
  by_cases hkj : k = j
  · subst hkj
    simpa [hi] using hk
  · simpa [Pi.single_apply, hkj] using hk

private theorem is_frame_update_row_add_smul2 {A σ : Type} [Fintype σ] [DecidableEq σ] {M : Matrix σ A (ResidueClosureWittVectors p)}
    (h : IsFrame2 M) {α γ : σ} (hNonzero : α ≠ γ) (χ : ResidueClosureWittVectors p) : IsFrame2 (M.updateRow α (M α + χ • M γ)) := by
  unfold IsFrame2 at h ⊢
  have e : (fun a l => ((M.updateRow α (M α + χ • M γ)) a l).coeff 0) =
      Function.update (fun a l => (M a l).coeff 0) α
        ((fun l => (M α l).coeff 0) + χ.coeff 0 • fun l => (M γ l).coeff 0) := by
    funext a l
    by_cases ha : a = α
    · subst ha
      simp [Matrix.updateRow_apply, WittVector.add_coeff_zero, WittVector.mul_coeff_zero]
    · simp [Matrix.updateRow_apply, ha]
  rw [e]
  exact linear_independent_update_add_smul h hNonzero _

private theorem isFrame_standard : IsFrame2 (Matrix.of (standardFrame dep p)) := by
  unfold IsFrame2
  have e : (fun α l => (Matrix.of (standardFrame dep p) α l).coeff 0) = fun α => Pi.basisFun (PrimeCoordinates.PrimeFieldClosure p) (G.IsPlaneNorm dep) α := by
    funext α l
    by_cases h : l = α
    · subst h
      simp [standardFrame]
    · simp [standardFrame, h]
  rw [e]
  exact (Pi.basisFun _ _).linearIndependent

private def partialShear6 (z : ι → ResidueClosureWittVectors p) (S : Finset (G.SignedDigitExpansion dep)) : G.IsPlaneNorm dep → G.IsPlaneNorm dep → ResidueClosureWittVectors p := fun α =>
  if α.2 = false ∧ α.1 ∈ S then standardFrame dep p α + z (G.SignedDigitExpansion.slot α.1) • standardFrame dep p (α.1, true)
  else standardFrame dep p α

omit [Fintype ι] in
private theorem partial_shear_empty2 (z : ι → ResidueClosureWittVectors p) : partialShear6 z (∅ : Finset (G.SignedDigitExpansion dep)) = standardFrame dep p := by
  funext α
  simp [partialShear6]

private theorem partial_shear_univ_eq_shear (z : ι → ResidueClosureWittVectors p) : partialShear6 z (Finset.univ : Finset (G.SignedDigitExpansion dep)) = G.survives dep z (standardFrame dep p) := by
  funext ⟨β, b⟩
  cases b <;> simp [partialShear6, G.survives]

omit [Fintype ι] in
private theorem partial_shear_insert2 (z : ι → ResidueClosureWittVectors p) {S : Finset (G.SignedDigitExpansion dep)} {β : G.SignedDigitExpansion dep} (hβ : β ∉ S) :
    Matrix.of (partialShear6 z (insert β S)) = (Matrix.of (partialShear6 z S)).updateRow (β, false)
      (Matrix.of (partialShear6 z S) (β, false) + ((p : ResidueClosureWittVectors p) ^ 0 * z (G.SignedDigitExpansion.slot β)) • Matrix.of (partialShear6 z S) (β, true)) := by
  ext ⟨β', b⟩ l
  by_cases h : (β', b) = (β, false)
  · obtain ⟨rfl, rfl⟩ := Prod.mk.inj h
    simp [partialShear6, hβ]
  · rw [Matrix.updateRow_ne h]
    cases b
    · have : β' ≠ β := fun e => h (by rw [e])
      simp [partialShear6, this]
    · simp [partialShear6]

variable [NeZero p] {W : ResidueClosureModel p} {n : ℕ} {ζ : PrimePowerCombination W n} {ξ : WittFrameCombination W n} {κ : ℝ}

private theorem partial_shear_frame_and_invariance (hξ : WittFrameCombinationLaws ζ ξ κ) {E : G.IsPlaneNorm dep → SampleDomain → ZMod (p ^ n)} (hE : Uniform2 fun ω α => E α ω)
    (z : ι → ResidueClosureWittVectors p) {s t : G.SignedDigitExpansion dep → ℝ≥0} (hst : s ≤ t) (S : Finset (G.SignedDigitExpansion dep)) :
    IsFrame2 (Matrix.of (partialShear6 z S)) ∧
      ξ E (Matrix.of (partialShear6 z S)) (G.wt dep s t) = ξ E (Matrix.of (standardFrame dep p)) (G.wt dep s t) := by
  induction S using Finset.induction_on with
  | empty => rw [partial_shear_empty2]; exact ⟨isFrame_standard, rfl⟩
  | insert β S hβ ih =>
    rw [partial_shear_insert2 z hβ]
    have ne : ((β, false) : G.IsPlaneNorm dep) ≠ (β, true) := by simp
    refine ⟨is_frame_update_row_add_smul2 ih.1 ne _, ?_⟩
    rw [hξ.shearMatrix E _ _ _ _ 0 _ ne hE ih.1 fun m => ?_, ih.2]
    show ∑ j : Fin n, (if m + 0 ≤ (j : ℕ) then (if (j : ℕ) = G.SignedDigitExpansion.depth3 β then s β else 0) else 0) ≤
      ∑ j : Fin n, (if m ≤ (j : ℕ) then (if (j : ℕ) = G.SignedDigitExpansion.depth3 β then t β else 0) else 0)
    refine Finset.sum_le_sum fun j _ => ?_
    rw [add_zero]
    split_ifs
    exacts [hst β, le_rfl, le_rfl]
end Frame

section Values
variable {ι : Type} [Fintype ι] [DecidableEq ι] {dep : ι → ℕ} {p : ℕ} [Fact p.Prime] [NeZero p] {W : ResidueClosureModel p}
  {n : ℕ} {ζ : PrimePowerCombination W n} {ξ : WittFrameCombination W n} {κ : ℝ} {E : G.IsPlaneNorm dep → SampleDomain → ZMod (p ^ n)}

private theorem standard_stage_eq_subspace_at_zero (hξ : WittFrameCombinationLaws ζ ξ κ) (hE : Uniform2 fun ω α => E α ω) (σ : ℝ) (a b : G.SignedDigitExpansion dep → ℝ≥0)
    (e : ℝ) : stageSubmodule2 ξ E (standardFrame dep p) σ ⟨0, a, b, e⟩ = G.stageSubspace ζ E σ ⟨0, a, b, e⟩ := by
  unfold stageSubmodule2 G.stageSubspace
  rw [shear_zero2, shear_zero2, standard_frame_matrix_eq_one]
  beta_reduce
  rw [hξ.base E _ hE]

private theorem sheared_stage_eq_standard_of_le (hξ : WittFrameCombinationLaws ζ ξ κ) (hE : Uniform2 fun ω α => E α ω) (σ : ℝ) (z : ι → ResidueClosureWittVectors p)
    {a b : G.SignedDigitExpansion dep → ℝ≥0} (hab : a ≤ b) (e : ℝ) :
    stageSubmodule2 ξ E (G.survives dep z (standardFrame dep p)) σ ⟨0, a, b, e⟩ = stageSubmodule2 ξ E (standardFrame dep p) σ ⟨0, a, b, e⟩ := by
  unfold stageSubmodule2
  rw [shear_zero2, shear_zero2, ← partial_shear_univ_eq_shear]
  beta_reduce
  rw [(partial_shear_frame_and_invariance hξ hE z hab _).2]
end Values

theorem translated_stage_dimension_eq : translatedStageDimensionEquality := by
  intro ι _ _ dep p _ _ W n ζ ξ κ l E d P hF hC ok z T a hT
  have hξ := hC.spanningFamily
  have hE := d.exists_uniform_multiplier_of_lifts
  have hB : Nonempty (G.SignedDigitExpansion dep) := ⟨hT.choose⟩
  have hEpsDelta : P.ε * P.Δ = P.ε ^ 2 * P.N := by rw [ok.delta_eq_eps_mul_N]; ring
  have hN : 0 < P.N := pos_of_mul_pos_right (by linarith [ok.hundred_le_lam] : 0 < P.ε ^ 2 * P.N) (sq_nonneg _)
  have hε := ok.ε_pos
  have hOk := ok.A_pos
  have hq : 0 < P.ε * P.A / P.N := by positivity
  set c := √(P.ε * P.A / P.N) with hc
  have pos_coeff : 0 < c := Real.sqrt_pos.2 hq
  have hCSq : c ^ 2 = P.ε * P.A / P.N := Real.sq_sqrt hq.le
  let s : InfiniteDepthScaling := ⟨c, P.ε, pos_coeff, hε⟩
  set σ := P.A / c with hσ
  have hSigmaNe2 : σ ≠ 0 := (div_pos hOk pos_coeff).ne'
  have hA : P.A = s.A * σ := by
    show P.A = c * (P.A / c)
    field_simp
  have hNEq : P.N = s.N * σ := by
    show P.N = P.ε / c * (P.A / c)
    rw [div_mul_div_comm, ← sq, hCSq]
    field_simp
  have hΔ : P.Δ = s.ε * P.N := ok.delta_eq_eps_mul_N
  let x : LatticeExpression (G.StageDatum dep (ι → ResidueClosureWittVectors p)) :=
    G.InfiniteDepthScaling.M dep s ⊓ .atom ⟨0, ratIndicator (coordinatesOverSlots dep T), 0, a / σ⟩ ⊔ G.InfiniteDepthScaling.CoordPolynomial dep s
  have IsAdmissibleUniformization : (G.InfiniteDepthScaling.M dep s (V := ι → ResidueClosureWittVectors p)).eval (stageSubmodule2 ξ E (standardFrame dep p) σ) = d.interp.M P :=
    (eval_base_congr_on_zero s (stageSubmodule2 ξ E (standardFrame dep p) σ) (G.stageSubspace ζ E σ) (standard_stage_eq_subspace_at_zero hξ hE σ)).trans (G.ScaleEvaluation.eval_M_eq_geometric_M d hB hA)
  have hWittEval : (G.InfiniteDepthScaling.CoordPolynomial dep s (V := ι → ResidueClosureWittVectors p)).eval (stageSubmodule2 ξ E (standardFrame dep p) σ) = d.interp.CoordPolynomial P :=
    (eval_cutoff_congr_on_zero s (stageSubmodule2 ξ E (standardFrame dep p) σ) (G.stageSubspace ζ E σ) (standard_stage_eq_subspace_at_zero hξ hE σ)).trans (G.ScaleEvaluation.eval_lower_eq_geometric_lower d hB hA hNEq hΔ)
  have hMEval : (G.InfiniteDepthScaling.M dep s (V := ι → ResidueClosureWittVectors p)).eval (stageSubmodule2 ξ E (G.survives dep z (standardFrame dep p)) σ) = d.interp.M P := by
    rw [← IsAdmissibleUniformization]
    exact eval_congr_of_every_atom (LatticeExpression.everyAtom.mono (fun ⟨y, a, b, e⟩ ⟨hy, hab⟩ => by subst hy; exact sheared_stage_eq_standard_of_le hξ hE σ z hab e)
      (every_atom_scaling_m s))
  have hWittEvalSurv : (G.InfiniteDepthScaling.CoordPolynomial dep s (V := ι → ResidueClosureWittVectors p)).eval (stageSubmodule2 ξ E (G.survives dep z (standardFrame dep p)) σ) = d.interp.CoordPolynomial P := by
    rw [← hWittEval]
    exact eval_congr_of_every_atom (LatticeExpression.everyAtom.mono (fun ⟨y, a, b, e⟩ ⟨hy, hab⟩ => by subst hy; exact sheared_stage_eq_standard_of_le hξ hE σ z hab e)
      (every_atom_scaling_expression s))
  have hStageEval2 : (stageSubmodule2 ξ E (G.survives dep z (standardFrame dep p)) σ) ⟨0, ratIndicator (coordinatesOverSlots dep T), 0, a / σ⟩ = translatedStage ξ E z T a := by
    simp only [stageSubmodule2, translatedStage, shear_zero2, div_mul_cancel₀ a hSigmaNe2, mul_one]
  have hStageEval : (stageSubmodule2 ξ E (standardFrame dep p) σ) ⟨0, ratIndicator (coordinatesOverSlots dep T), 0, a / σ⟩ = d.interp.Y 0 (ratIndicator (coordinatesOverSlots dep T)) 0 a := by
    rw [standard_stage_eq_subspace_at_zero hξ hE σ, G.ScaleEvaluation.frame_step_eq_geometric_step d, div_mul_cancel₀ a hSigmaNe2]
    congr 1
    funext β
    simp
  have frame : IsFrame2 (Matrix.of (G.survives dep z (standardFrame dep p))) := by
    rw [← partial_shear_univ_eq_shear]
    exact (partial_shear_frame_and_invariance hξ hE z (le_refl (0 : G.SignedDigitExpansion dep → ℝ≥0)) _).1
  have := hF p W n ζ ξ κ σ l dep E (standardFrame dep p) E (G.survives dep z (standardFrame dep p)) x hC hE isFrame_standard hE frame
  simp only [x, LatticeExpression.eval_sup, LatticeExpression.eval_inf, LatticeExpression.eval_atom, IsAdmissibleUniformization, hWittEval, hMEval, hWittEvalSurv, hStageEval2, hStageEval] at this
  rw [← FiniteRankModel.val_eq_dim, ← FiniteRankModel.val_eq_dim]
  exact this.symm

end ArithmeticCore.NumberFields.CMFieldProperties2.ScaledWittComparison
