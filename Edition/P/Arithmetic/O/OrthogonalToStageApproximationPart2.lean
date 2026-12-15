/- Reading edition
Uses a cubic scale bound to construct auxiliary data and verifies compatibility of
evaluated lattice expressions with their partners to derive stage approximation.
-/

import P.Arithmetic.U.UniformComparisonBoundCriteriaPart2

open Filter Topology MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace ArithmeticCore.E.UniformDimensionBounds
open AuxiliaryTheory AuxiliaryTheory.EffectiveMixedShimuraModelForm
open ArithmeticCore.G
open AuxiliaryTheory.CoordinateModels (LatticeExpression ExponentVector InfiniteDepthScaling dimensionGain)
open AuxiliaryTheory.CoordinateModels.AuxiliaryEstimate (GaussianFiltrationData AffineWeightedSystem Orthogonal2 AsympMonotone WittLiftWithBasis coordLevel coordinatesOverSlots ratIndicator eventually_nonempty_geometric_lift nonempty_witt_lift_of_degree_cutoff atomCount)

theorem linear_scale_add_three_le_cube {ρ a : ℝ} (σ : ℝ) (h : max 2 (|ρ + a| + 2) ≤ σ) : ρ * σ + a * σ + 3 ≤ σ ^ 3 ∧ 2 < σ ^ 3 := by
  have h₂ : 2 ≤ σ := (le_max_left _ _).trans h
  have h₃ : ρ + a + 2 ≤ σ := by linarith [le_abs_self (ρ + a), (le_max_right _ _).trans h]
  have h₄ : σ ^ 2 ≤ σ ^ 3 := by nlinarith
  constructor <;> nlinarith

section Prime
variable {ι : Type} [Fintype ι] [DecidableEq ι] {dep : ι → ℕ}
  {p : ℕ} [Fact p.Prime] [NeZero p] {W : PrimeCoordinates.ResidueClosureModel p} {n : ℕ} {ζ : EffectiveMixedShimuraModelForm.PrimePowerCombination W n} {κ : ℝ}
  {E : IsPlaneNorm dep → PrimeCoordinates.SampleDomain → ZMod (p ^ n)} (d : GaussianFiltrationData ζ κ (coordLevel dep) E) {P : Orthogonal2}

theorem exists_auxiliary_model_of_prime_bound (ok : P.withinBounds (coordLevel dep) κ) (hCut3 : P.R + P.Δ + 3 ≤ p) (hp : p ≠ 2) :
    ∃ (D : ℕ) (m : AsympMonotone d.interp P D), Nonempty (WittLiftWithBasis p (dep := dep) m.a.T D P.N) := by
  obtain ⟨c, hc⟩ := d.exists_eventual_translation_data hp
  obtain ⟨D, hD, hD'⟩ := (hc.and (eventually_nonempty_geometric_lift d.interp ok c)).exists
  obtain ⟨m⟩ := hD' hD
  have hΔ : 0 < P.Δ := (mul_pos_iff_of_pos_left ok.ε_pos).1 (lt_of_lt_of_le (by norm_num) ok.hundred_le_lam)
  have hN : 0 < P.N := (mul_pos_iff_of_pos_left ok.ε_pos).1 (ok.delta_eq_eps_mul_N ▸ hΔ)
  exact ⟨D, m, nonempty_witt_lift_of_degree_cutoff (dep := dep) m.a.rep (fun I β => m.cut2 hCut3 I β) (by linarith [ok.five_mul_N_le_R])⟩

variable (ok : P.withinBounds (coordLevel dep) κ) (hCut3 : P.R + P.Δ + 3 ≤ p) {D : ℕ} {m : AsympMonotone d.interp P D}
  (h : WittLiftWithBasis p (dep := dep) m.a.T D P.N)

theorem eval_scale_pair_of_compatibility (hB : ScaleEvalCompatibility) (hCoordinateDependence : ∀ l, 0 < dep l ∧ dep l ≤ n) {s : InfiniteDepthScaling} {σ : ℝ}
    (hA : P.A = s.A * σ) (hN : P.N = s.N * σ) (hΔ : P.Δ = s.ε * P.N) {k : ℕ} {V : Type} (y : V → ι → ℤ)
    (a : Constraint ι V) (ha : a.withinBounds k) :
    (ArithmeticCore.G.comparisonData d ok hCut3 h).Pair ((InfiniteDepthScaling.S dep s (mapConstraint (fun v l => ((y v l : ℤ) : ZMod (p ^ n))) a)).eval (stageSubspace ζ E σ))
      (ArithmeticCore.constraintSpace p dep P.N y a) := by
  cases a with
  | t z T θ =>
    obtain ⟨l, hl⟩ := ha.1
    refine .inl ⟨fun l => (((y z l : ℤ) : ZMod (p ^ n)).val : ℤ), T, θ * P.N,
      ⟨⟨(l, 0), (hCoordinateDependence l).1⟩, Finset.mem_filter.2 ⟨Finset.mem_univ _, hl⟩⟩, hB.eval_shift_constraint d ⟨⟨(l, 0), (hCoordinateDependence l).1⟩⟩ hA hN hΔ _ T θ, ?_⟩
    change CoordinateModels.WittPolynomials.truncatedAnnihilator p dep _ P.N _ = CoordinateModels.WittPolynomials.truncatedAnnihilator p dep _ P.N _
    rw [hB.translatedWeight_val_reduce (n := n) (fun l => (hCoordinateDependence l).2)]
  | c ω γ =>
    obtain ⟨l, hl⟩ := ha.2.1
    exact .inr ⟨ω, γ * P.N, ha.1, ⟨⟨(l, 0), (hCoordinateDependence l).1⟩, hl⟩, hB.eval_weight_constraint d ⟨⟨(l, 0), (hCoordinateDependence l).1⟩⟩ hA hN hΔ ω γ, rfl⟩
end Prime

theorem stage_approximation_of_orthogonal : orthogonalToStageApproximation := by
  intro hB ι _ _ dep n k hPowNeZero hCoordinateDependence hParam C ε hε hC hMain hLeOne hEpsSmall hOneLeK A ρ v₀ σ₀ hA hV par
  have hne' : Nonempty (SignedDigitExpansion dep) := ⟨⟨(hPowNeZero.some, 0), (hCoordinateDependence hPowNeZero.some).1⟩⟩
  set b : ℝ := (Fintype.card (CoordinateModels.WittPolynomials.CoordIndex dep) : ℝ) with hb
  have hEpsSmall2 : 100 * (b + 1) * ε ≤ 1 := hEpsSmall
  intro p _ _ W ζ σ E V y ex hUniform hσ hp
  obtain ⟨P, hParamBase, hNEq, hParamScale, hEpsEq, ok, hVolume⟩ := par σ ((le_max_left _ _).trans hσ)
  obtain ⟨cut, two⟩ := linear_scale_add_three_le_cube (ρ := ρ) (a := ε * (ε / A)) σ ((le_max_right _ _).trans hσ)
  have hDeltaEq : P.Δ = ε * P.N := hEpsEq ▸ ok.delta_eq_eps_mul_N
  have hCut3 : P.R + P.Δ + 3 ≤ p := by
    rw [hParamScale, hDeltaEq, hNEq, ← mul_assoc ε]
    exact cut.trans hp
  have hp2 : p ≠ 2 := by
    rintro rfl
    exact absurd (two.trans_le hp) (by norm_num)
  have ex' : CoordinateModels.IsAdmissibleZeta ζ (σ ^ 2) := ex
  have lt : ∀ β : CoordinateModels.WittPolynomials.CoordIndex dep, coordLevel dep β < n := fun β => lt_of_lt_of_le β.2 (hCoordinateDependence β.1.1).2
  obtain ⟨blocks2⟩ := ex'.blocks (coordLevel dep) E lt hUniform
  let d : GaussianFiltrationData ζ (σ ^ 2) (coordLevel dep) E := ⟨ex', lt, hUniform, blocks2⟩
  obtain ⟨D, m, ⟨h⟩⟩ := exists_auxiliary_model_of_prime_bound d ok hCut3 hp2
  let S := ArithmeticCore.G.comparisonData d ok hCut3 h
  have relativeMass : stageRelativeDimension ⟨A, ε, hA, hε⟩ ζ E σ = S.X.relativeMass S.P :=
    congrArg₂ ValuedLattice.rel (hB.eval_M_eq_geometric_M d hne' hParamBase) (hB.eval_lower_eq_geometric_lower d hne' hParamBase hNEq hDeltaEq)
  refine ⟨?_, fun x x' hx hx' hw => ?_⟩
  · have hAbsLower := (abs_le.1 S.relativeMass_simplex_error).1
    have small : 10 * b * P.ε ≤ 1 / 2 := by rw [hEpsEq]; nlinarith
    have pos : 0 ≤ P.r * volume.real (CoordinateModels.AuxiliaryEstimate.simplex (CoordinateModels.WittPolynomials.CoordIndex dep) P.N) := hV.le.trans hVolume
    rw [relativeMass]
    change -(10 * b * P.ε * (P.r * volume.real (CoordinateModels.AuxiliaryEstimate.simplex _ P.N))) ≤
      S.X.relativeMass S.P - P.r * volume.real (CoordinateModels.AuxiliaryEstimate.simplex _ P.N) at hAbsLower
    nlinarith
  · have pr := eval_scale_pair_of_compatibility d ok hCut3 h hB hCoordinateDependence (s := ⟨A, ε, hA, hε⟩) hParamBase hNEq hDeltaEq (k := k) y
    have key := hMain S ((le_of_eq hEpsEq).trans hLeOne) (Constraint ι V)
      (fun a => (InfiniteDepthScaling.S dep ⟨A, ε, hA, hε⟩ (mapConstraint (fun v l => ((y v l : ℤ) : ZMod (p ^ n))) a)).eval (stageSubspace ζ E σ))
      (ArithmeticCore.constraintSpace p dep P.N y) x x'
      (hx.mono fun a ha => pr a ha) (hx'.mono fun a ha => pr a ha)
    have hScaledNEq : InfiniteDepthScaling.N ⟨A, ε, hA, hε⟩ * σ = P.N := hNEq.symm
    simp only [evalConstraintExpr, CoordinateModels.LatticeExpression.eval_compose]
    rw [hScaledNEq, relativeMass]
    refine key.trans (mul_le_mul_of_nonneg_right ?_ S.relativeMass_pos.le)
    change C * _ * P.ε ≤ 1 / (k : ℝ)
    rw [hEpsEq]
    have hw' : ((atomCount x : ℝ) + atomCount x') ≤ k := by exact_mod_cast hw
    exact (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hw' hC) hε.le).trans hOneLeK

end ArithmeticCore.E.UniformDimensionBounds
