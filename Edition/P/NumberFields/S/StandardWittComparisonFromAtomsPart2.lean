/- Reading edition
Collects the translations occurring in lattice expressions and combines atomwise plane
models with a lattice comparison bound to obtain the standard frame estimate.
-/

import P.NumberFields.W.WittComparisonReductionStatementsPart2
import P.Arithmetic.S.ScaleEvaluationAndResidueReduction

open Filter MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace ArithmeticCore.NumberFields.CMFieldProperties2.ScaledWittComparison
open AuxiliaryTheory AuxiliaryTheory.EffectiveMixedShimuraModelForm AuxiliaryTheory.CoordinateModels
    AuxiliaryTheory.CoordinateModels.AuxiliaryEstimate ArithmeticCore.NumberFields
open AuxiliaryTheory.PrimeCoordinates (ResidueClosureModel)

section Points
variable {ι V : Type} {p : ℕ} [Fact p.Prime]

open Classical in
private def constraintPoints (y : V → ι → ResidueClosureWittVectors p) : LatticeExpression (Constraint ι V) →
    Finset (ι → ResidueClosureWittVectors p)
  | .atom (.t v _ _) => {y v}
  | .atom (.c _ _) => ∅
  | .sup x x' => constraintPoints y x ∪ constraintPoints y x'
  | .inf x x' => constraintPoints y x ∪ constraintPoints y x'

private theorem everyAtom_and_translation_mem (y : V → ι → ResidueClosureWittVectors p) {q : Constraint ι V →
    Prop} {s : Finset (ι → ResidueClosureWittVectors p)} :
    ∀ {x : LatticeExpression (Constraint ι V)}, x.everyAtom q → constraintPoints y x ⊆ s →
      x.everyAtom fun a => q a ∧ ∀ v T θ, a = .t v T θ → y v ∈ s
  | .atom (.t v T θ), hx, hs => ⟨hx, fun v' T' θ' e => by
      cases e
      exact hs (by simp [constraintPoints])⟩
  | .atom (.c _ _), hx, _ => ⟨hx, fun _ _ _ e => by cases e⟩
  | .sup _ _, hx, hs => ⟨everyAtom_and_translation_mem y hx.1 (fun _ h => hs (by simp [constraintPoints, h])),
      everyAtom_and_translation_mem y hx.2 (fun _ h => hs (by simp [constraintPoints, h]))⟩
  | .inf _ _, hx, hs => ⟨everyAtom_and_translation_mem y hx.1 (fun _ h => hs (by simp [constraintPoints, h])),
      everyAtom_and_translation_mem y hx.2 (fun _ h => hs (by simp [constraintPoints, h]))⟩
end Points

theorem standard_comparison_of_atom_models : standardFrameComparisonReduction := by
  classical
  intro hMain hHouseZero hVal hValAux hDistEq ι _ _ dep n k hPowNeZero hDepthPos hDepthBound ε hε hEpsLeOne
      hScaledEpsLeOne hOneLeK A ρ v₀ σ₀ hA hV par
  have hne' : Nonempty (G.SignedDigitExpansion dep) := ⟨⟨(hPowNeZero.some, 0), (hDepthPos hPowNeZero.some).1⟩⟩
  set b : ℝ := (Fintype.card (WittPolynomials.CoordIndex dep) : ℝ)
  have hScaledEpsLeOne2 : 100 * (b + 1) * ε ≤ 1 := hScaledEpsLeOne
  intro p _ _ W ζ ξ σ l E V y hC hU hσ hp
  obtain ⟨P, hParamBase, hNEq, hParamScale, hEpsEq, ok, hVolume⟩ := par σ ((le_max_left _ _).trans hσ)
  obtain ⟨cut, two⟩ := ArithmeticCore.E.UniformDimensionBounds.linear_scale_add_three_le_cube (ρ := ρ) (a :=
      ε * (ε / A)) σ ((le_max_right _ _).trans hσ)
  have hDeltaEq : P.Δ = ε * P.N := hEpsEq ▸ ok.delta_eq_eps_mul_N
  have hRadiusDeltaLeP : P.R + P.Δ + 3 ≤ p := by
    rw [hParamScale, hDeltaEq, hNEq, ← mul_assoc ε]
    exact cut.trans hp
  have hp2 : p ≠ 2 := by
    rintro rfl
    exact absurd (two.trans_le hp) (by norm_num)
  have hdn : ∀ i, dep i ≤ n := fun i => (hDepthPos i).2
  have base : ∀ (d : GaussianFiltrationData ζ (σ ^ 2) (coordLevel dep) E) (D : ℕ) (m : AsympMonotone d.interp P D)
      (h : WittLiftWithBasis p (dep := dep) m.a.T D P.N),
      scaledRelativeMass ξ E (standardFrame dep p) σ ⟨A, ε, hA, hε⟩ =
          (G.comparisonData d ok hRadiusDeltaLeP h).X.relativeMass (G.comparisonData d ok hRadiusDeltaLeP h).P := by
    intro d D m h
    rw [(hHouseZero dep p W n ζ ξ (σ ^ 2) l E hC hU σ ⟨A, ε, hA, hε⟩).2.2.1]
    exact congrArg₂ ValuedLattice.rel (G.scale_eval_compat_holds.eval_M_eq_geometric_M d hne' hParamBase)
        (G.scale_eval_compat_holds.eval_lower_eq_geometric_lower d hne' hParamBase hNEq hDeltaEq)
  refine ⟨?_, fun x x' hx hx' hw => ?_⟩
  · obtain ⟨d, D, m, h, -⟩ := hMain dep p W n ζ ξ (σ ^ 2) l E P ok hRadiusDeltaLeP ∅ hp2 hdn hC hU
    let S := G.comparisonData d ok hRadiusDeltaLeP h
    have hLowerBound := (abs_le.1 S.relativeMass_simplex_error).1
    have small : 10 * b * P.ε ≤ 1 / 2 := by rw [hEpsEq]; nlinarith
    have pos : 0 ≤ P.r * volume.real (simplex (WittPolynomials.CoordIndex dep) P.N) := hV.le.trans hVolume
    rw [base d D m h]
    change -(10 * b * P.ε * (P.r * volume.real (simplex _ P.N))) ≤
      S.X.relativeMass S.P - P.r * volume.real (simplex _ P.N) at hLowerBound
    nlinarith
  · obtain ⟨d, D, m, h, hMainConclusion⟩ := hMain dep p W n ζ ξ (σ ^ 2) l E P ok hRadiusDeltaLeP (constraintPoints y x ∪
      constraintPoints y x') hp2 hdn
      hC hU
    let S := G.comparisonData d ok hRadiusDeltaLeP h
    have pr : ∀ a : Constraint ι V, (a.withinBounds k ∧ ∀ v T θ, a = .t v T θ → y v ∈ constraintPoints y x ∪ constraintPoints y x') →
        IsTranslatedOrOriginalPair S ((G.InfiniteDepthScaling.S dep ⟨A, ε, hA, hε⟩ (G.mapConstraint (fun v i =>
            (WittVector.frobenius)^[dep i - 1] (y v i)) a)).eval
          (stageSubmodule2 ξ E (standardFrame dep p) σ)) (constraintAnnihilator p dep P.N y a) := fun a ha =>
      hValAux dep p W n ζ ξ (σ ^ 2) l E d P ok hRadiusDeltaLeP D m h ⟨A, ε, hA,
          hε⟩ σ k y a hHouseZero hVal hC hDepthPos hParamBase hNEq hDeltaEq ha.1
        fun v T θ e hT => hMainConclusion _ (ha.2 v T θ e) T hT
    have key := hDistEq dep S ((le_of_eq hEpsEq).trans hEpsLeOne) (Constraint ι V)
      (fun a => (G.InfiniteDepthScaling.S dep ⟨A, ε, hA, hε⟩ (G.mapConstraint (fun v i =>
          (WittVector.frobenius)^[dep i - 1] (y v i)) a)).eval
        (stageSubmodule2 ξ E (standardFrame dep p) σ)) (constraintAnnihilator p dep P.N y) x x'
      ((everyAtom_and_translation_mem y hx Finset.subset_union_left).mono pr)
      ((everyAtom_and_translation_mem y hx' Finset.subset_union_right).mono pr)
    have hScaledNEq : InfiniteDepthScaling.N ⟨A, ε, hA, hε⟩ * σ = P.N := hNEq.symm
    simp only [evalScaledStage, normalizedDimensionGain, LatticeExpression.eval_compose]
    rw [hScaledNEq, base d D m h]
    refine key.trans (mul_le_mul_of_nonneg_right ?_ S.relativeMass_pos.le)
    change ArithmeticCore.E.UniformDimensionBounds.errorConstant (ArithmeticCore.E.UniformDimensionBounds.o097893 dep) *
        _ * P.ε ≤ 1 / (k : ℝ)
    rw [hEpsEq]
    have hw' : ((atomCount x : ℝ) + atomCount x') ≤ k := by exact_mod_cast hw
    have hw0 : (0 : ℝ) ≤ (atomCount x : ℝ) + atomCount x' := by positivity
    rcases le_or_gt 0 (ArithmeticCore.E.UniformDimensionBounds.errorConstant
        (ArithmeticCore.E.UniformDimensionBounds.o097893 dep)) with hDefaultNonneg | hDefaultNonneg
    · exact (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hw' hDefaultNonneg) hε.le).trans hOneLeK
    · have : ArithmeticCore.E.UniformDimensionBounds.errorConstant (ArithmeticCore.E.UniformDimensionBounds.o097893 dep) *
        ((atomCount x : ℝ) + atomCount x') * ε ≤ 0 :=
        mul_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonpos_of_nonneg hDefaultNonneg.le hw0) hε.le
      exact this.trans (by positivity)

end ArithmeticCore.NumberFields.CMFieldProperties2.ScaledWittComparison
