/- Reading edition
Defines compatibility between scaled stage evaluations and their interpretations, then
uses it to compare relative lattice dimensions with normalized dimension gains at large
primes.
-/

import P.Arithmetic.D.DimensionComparisonAndRuleTransfer
import P.CoordinateModels.H.HeightsStatementAssembly

open Filter Topology MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace ArithmeticCore.G
open AuxiliaryTheory AuxiliaryTheory.EffectiveMixedShimuraModelForm
open AuxiliaryTheory.CoordinateModels (LatticeExpression ExponentVector InfiniteDepthScaling dimensionGain)
open AuxiliaryTheory.CoordinateModels.AuxiliaryEstimate (GaussianFiltrationData AffineWeightedSystem Orthogonal2 AsympMonotone WittLiftWithBasis coordLevel coordinatesOverSlots ratIndicator uniform_rel_eval_approx exists_scaled_parameters eventually_nonempty_geometric_lift nonempty_witt_lift_of_degree_cutoff atomCount atomCount_map
  one_le_atomCount)

structure ScaleEvalCompatibility : Prop where
  eval_M_eq_geometric_M : ∀ {ι : Type} [Fintype ι] [DecidableEq ι] {dep : ι → ℕ} {p : ℕ} [Fact p.Prime] [NeZero p]
    {W : PrimeCoordinates.ResidueClosureModel p} {n : ℕ} {ζ : EffectiveMixedShimuraModelForm.PrimePowerCombination W n} {κ : ℝ} {E : IsPlaneNorm dep → PrimeCoordinates.SampleDomain → ZMod (p ^ n)}
    (d : GaussianFiltrationData ζ κ (coordLevel dep) E) {σ : ℝ} {s : InfiniteDepthScaling} {P : Orthogonal2}, Nonempty (SignedDigitExpansion dep) → P.A = s.A * σ →
      (InfiniteDepthScaling.M dep s (V := ι → ZMod (p ^ n))).eval (stageSubspace ζ E σ) = d.interp.M P
  eval_lower_eq_geometric_lower : ∀ {ι : Type} [Fintype ι] [DecidableEq ι] {dep : ι → ℕ} {p : ℕ} [Fact p.Prime] [NeZero p]
    {W : PrimeCoordinates.ResidueClosureModel p} {n : ℕ} {ζ : EffectiveMixedShimuraModelForm.PrimePowerCombination W n} {κ : ℝ} {E : IsPlaneNorm dep → PrimeCoordinates.SampleDomain → ZMod (p ^ n)}
    (d : GaussianFiltrationData ζ κ (coordLevel dep) E) {σ : ℝ} {s : InfiniteDepthScaling} {P : Orthogonal2}, Nonempty (SignedDigitExpansion dep) → P.A = s.A * σ → P.N = s.N * σ →
      P.Δ = s.ε * P.N →
      (InfiniteDepthScaling.CoordPolynomial dep s (V := ι → ZMod (p ^ n))).eval (stageSubspace ζ E σ) = d.interp.CoordPolynomial P
  eval_shift_constraint : ∀ {ι : Type} [Fintype ι] [DecidableEq ι] {dep : ι → ℕ} {p : ℕ} [Fact p.Prime] [NeZero p]
    {W : PrimeCoordinates.ResidueClosureModel p} {n : ℕ} {ζ : EffectiveMixedShimuraModelForm.PrimePowerCombination W n} {κ : ℝ} {E : IsPlaneNorm dep → PrimeCoordinates.SampleDomain → ZMod (p ^ n)}
    (d : GaussianFiltrationData ζ κ (coordLevel dep) E) {σ : ℝ} {s : InfiniteDepthScaling} {P : Orthogonal2}, Nonempty (SignedDigitExpansion dep) → P.A = s.A * σ → P.N = s.N * σ →
      P.Δ = s.ε * P.N →
    ∀ (z : ι → ZMod (p ^ n)) (T : Finset ι) (θ : ℝ),
      (InfiniteDepthScaling.S dep s (.t z T θ)).eval (stageSubspace ζ E σ) =
        d.interp.M P ⊓ d.interp.Y (fun β => ((z β.1.1).val : ℤ)) (ratIndicator (coordinatesOverSlots dep T)) 0
          ((coordinatesOverSlots dep T).card * P.A - θ * P.N) ⊔ d.interp.CoordPolynomial P
  eval_weight_constraint : ∀ {ι : Type} [Fintype ι] [DecidableEq ι] {dep : ι → ℕ} {p : ℕ} [Fact p.Prime] [NeZero p]
    {W : PrimeCoordinates.ResidueClosureModel p} {n : ℕ} {ζ : EffectiveMixedShimuraModelForm.PrimePowerCombination W n} {κ : ℝ} {E : IsPlaneNorm dep → PrimeCoordinates.SampleDomain → ZMod (p ^ n)}
    (d : GaussianFiltrationData ζ κ (coordLevel dep) E) {σ : ℝ} {s : InfiniteDepthScaling} {P : Orthogonal2}, Nonempty (SignedDigitExpansion dep) → P.A = s.A * σ → P.N = s.N * σ →
      P.Δ = s.ε * P.N →
    ∀ (ω : ι → ℝ≥0) (γ : ℝ),
      (InfiniteDepthScaling.S dep s (V := ι → ZMod (p ^ n)) (.c ω γ)).eval (stageSubspace ζ E σ) =
        d.interp.M P ⊓ d.interp.Y 0 0 (fun β => ω β.1.1) (γ * P.N) ⊔ d.interp.CoordPolynomial P
  translatedWeight_val_reduce : ∀ {ι : Type} [Fintype ι] [DecidableEq ι] {dep : ι → ℕ} {p : ℕ} [Fact p.Prime] {n : ℕ},
    (∀ l, dep l ≤ n) → ∀ (y : ι → ℤ) (w : ι → ℝ) (θ : ℝ),
      CoordinateModels.WittPolynomials.translatedWeightAbove dep (PrimeCoordinates.PrimeFieldClosure p) (CoordinateModels.WittPolynomials.integerWittPoint p (PrimeCoordinates.PrimeFieldClosure p) y) w θ =
        CoordinateModels.WittPolynomials.translatedWeightAbove dep (PrimeCoordinates.PrimeFieldClosure p)
          (CoordinateModels.WittPolynomials.integerWittPoint p (PrimeCoordinates.PrimeFieldClosure p) fun l => (((y l : ZMod (p ^ n))).val : ℤ)) w θ

private theorem eventually_linear_add_le_cube_and_two_lt {ρ a : ℝ} : ∃ σ₁ : ℝ, ∀ σ, σ₁ ≤ σ → ρ * σ + a * σ + 3 ≤ σ ^ 3 ∧ 2 < σ ^ 3 := by
  refine ⟨max 2 (|ρ + a| + 2), fun σ h => ?_⟩
  have h₂ : 2 ≤ σ := (le_max_left _ _).trans h
  have h₃ : ρ + a + 2 ≤ σ := by linarith [le_abs_self (ρ + a), (le_max_right _ _).trans h]
  have h₄ : σ ^ 2 ≤ σ ^ 3 := by nlinarith
  constructor <;> nlinarith

section Prime
variable {ι : Type} [Fintype ι] [DecidableEq ι] {dep : ι → ℕ}
  {p : ℕ} [Fact p.Prime] [NeZero p] {W : PrimeCoordinates.ResidueClosureModel p} {n : ℕ} {ζ : EffectiveMixedShimuraModelForm.PrimePowerCombination W n} {κ : ℝ}
  {E : IsPlaneNorm dep → PrimeCoordinates.SampleDomain → ZMod (p ^ n)} (d : GaussianFiltrationData ζ κ (coordLevel dep) E) {P : Orthogonal2}

private theorem exists_asymp_monotone_witt_lift_with_basis (ok : P.withinBounds (coordLevel dep) κ) (hCut3 : P.R + P.Δ + 3 ≤ p) (hp : p ≠ 2) :
    ∃ (D : ℕ) (m : AsympMonotone d.interp P D), Nonempty (WittLiftWithBasis p (dep := dep) m.a.T D P.N) := by
  obtain ⟨c, hc⟩ := d.exists_eventual_translation_data hp
  obtain ⟨D, hD, hD'⟩ := (hc.and (eventually_nonempty_geometric_lift d.interp ok c)).exists
  obtain ⟨m⟩ := hD' hD
  have hΔ : 0 < P.Δ := (mul_pos_iff_of_pos_left ok.ε_pos).1 (lt_of_lt_of_le (by norm_num) ok.hundred_le_lam)
  have hN : 0 < P.N := (mul_pos_iff_of_pos_left ok.ε_pos).1 (ok.delta_eq_eps_mul_N ▸ hΔ)
  exact ⟨D, m, nonempty_witt_lift_of_degree_cutoff (dep := dep) m.a.rep (fun I β => m.cut2 hCut3 I β) (by linarith [ok.five_mul_N_le_R])⟩

variable (ok : P.withinBounds (coordLevel dep) κ) (hCut3 : P.R + P.Δ + 3 ≤ p) {D : ℕ} {m : AsympMonotone d.interp P D}
  (h : WittLiftWithBasis p (dep := dep) m.a.T D P.N)
abbrev comparisonData : AffineWeightedSystem dep := ⟨p, W.M, κ, d.interp, P, ok, D, m, hCut3, h⟩

private theorem scaled_constraint_pair (hB : ScaleEvalCompatibility) (hCoordinateDependence : ∀ l, 0 < dep l ∧ dep l ≤ n) {s : InfiniteDepthScaling} {σ : ℝ}
    (hA : P.A = s.A * σ) (hN : P.N = s.N * σ) (hΔ : P.Δ = s.ε * P.N) {k : ℕ} {V : Type} (y : V → ι → ℤ)
    (a : Constraint ι V) (ha : a.withinBounds k) :
    (comparisonData d ok hCut3 h).Pair ((InfiniteDepthScaling.S dep s (mapConstraint (fun v l => ((y v l : ℤ) : ZMod (p ^ n))) a)).eval (stageSubspace ζ E σ))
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

theorem witt_comparison_of_scale_compatibility (hB : ScaleEvalCompatibility) : StageDimensionComparison CoordinateModels.frameSpreadPredicate := by
  intro ι _ _ dep n k V 𝒲 η _hne hCoordinateDependence hCover hη
  have hne' : Nonempty (SignedDigitExpansion dep) := ⟨⟨(_hne.some, 0), (hCoordinateDependence _hne.some).1⟩⟩
  obtain ⟨C, ε₀, hC, hε₀, H⟩ := uniform_rel_eval_approx dep
  set kw : ℝ := (𝒲.map fun q => ((atomCount q.1 : ℝ) + atomCount q.2)).sum with hWeightAux2
  have hk₀ : ∀ x ∈ 𝒲.map fun q => ((atomCount q.1 : ℝ) + atomCount q.2), 0 ≤ x := by
    intro x hx
    obtain ⟨q, -, rfl⟩ := List.mem_map.1 hx
    positivity
  have hWeightLe : ∀ q ∈ 𝒲, ((atomCount q.1 : ℝ) + atomCount q.2) ≤ kw := fun q hq =>
    List.single_le_sum hk₀ _ (List.mem_map_of_mem hq)
  have hk₁ : 0 ≤ kw := List.sum_nonneg hk₀
  set b : ℝ := (Fintype.card (CoordinateModels.WittPolynomials.CoordIndex dep) : ℝ) with hb
  have hb₀ : 0 ≤ b := Nat.cast_nonneg _
  set ε := min ε₀ (min (1 / (100 * (b + 1))) (η / (C * kw + 1))) with hε
  have εpos : 0 < ε := by positivity
  have hScaledEpsLeOne : 100 * (b + 1) * ε ≤ 1 := by
    have : ε ≤ 1 / (100 * (b + 1)) := (min_le_right _ _).trans (min_le_left _ _)
    rwa [le_div_iff₀ (by positivity), mul_comm] at this
  have hEpsSmall : C * kw * ε ≤ η := by
    have : ε ≤ η / (C * kw + 1) := (min_le_right _ _).trans (min_le_right _ _)
    rw [le_div_iff₀ (by positivity)] at this
    nlinarith
  obtain ⟨A, ρ, v₀, σ₀, hA, hRhoSpec, par⟩ := exists_scaled_parameters (coordLevel dep) εpos hScaledEpsLeOne
  obtain ⟨σ₁, hSigmaThreshold⟩ := eventually_linear_add_le_cube_and_two_lt (ρ := ρ) (a := ε * (ε / A))
  refine ⟨⟨A, ε, hA, εpos⟩, v₀ / 2, max σ₀ σ₁, by positivity, ?_⟩
  intro p _ _ W ζ σ E y ex hExt hσ hp
  obtain ⟨P, hParamBase, hNEq, hParamScale, hEpsEq, ok, hVolume⟩ := par σ ((le_max_left _ _).trans hσ)
  obtain ⟨cut, two⟩ := hSigmaThreshold σ ((le_max_right _ _).trans hσ)
  have hDeltaEq : P.Δ = ε * P.N := hEpsEq ▸ ok.delta_eq_eps_mul_N
  have hCut3 : P.R + P.Δ + 3 ≤ p := by
    rw [hParamScale, hDeltaEq, hNEq, ← mul_assoc ε]
    exact cut.trans hp
  have hp2 : p ≠ 2 := by
    rintro rfl
    exact absurd (two.trans_le hp) (by norm_num)
  have ex' : CoordinateModels.IsAdmissibleZeta ζ (σ ^ 2) := ex
  have lt : ∀ β : CoordinateModels.WittPolynomials.CoordIndex dep, coordLevel dep β < n := fun β => lt_of_lt_of_le β.2 (hCoordinateDependence β.1.1).2
  obtain ⟨blocks2⟩ := ex'.blocks (coordLevel dep) E lt hExt
  let d : GaussianFiltrationData ζ (σ ^ 2) (coordLevel dep) E := ⟨ex', lt, hExt, blocks2⟩
  obtain ⟨D, m, ⟨h⟩⟩ := exists_asymp_monotone_witt_lift_with_basis d ok hCut3 hp2
  let S := comparisonData d ok hCut3 h
  have relativeMass : stageRelativeDimension ⟨A, ε, hA, εpos⟩ ζ E σ = S.X.relativeMass S.P :=
    congrArg₂ ValuedLattice.rel (hB.eval_M_eq_geometric_M d hne' hParamBase) (hB.eval_lower_eq_geometric_lower d hne' hParamBase hNEq hDeltaEq)
  refine ⟨?_, fun q hq => ?_⟩
  · have hAbsLower := (abs_le.1 S.relativeMass_simplex_error).1
    have small : 10 * b * P.ε ≤ 1 / 2 := by rw [hEpsEq]; nlinarith
    have pos : 0 ≤ P.r * volume.real (CoordinateModels.AuxiliaryEstimate.simplex (CoordinateModels.WittPolynomials.CoordIndex dep) P.N) := hRhoSpec.le.trans hVolume
    rw [relativeMass]
    change -(10 * b * P.ε * (P.r * volume.real (CoordinateModels.AuxiliaryEstimate.simplex _ P.N))) ≤
      S.X.relativeMass S.P - P.r * volume.real (CoordinateModels.AuxiliaryEstimate.simplex _ P.N) at hAbsLower
    nlinarith
  · have pr := scaled_constraint_pair d ok hCut3 h hB hCoordinateDependence (s := ⟨A, ε, hA, εpos⟩) hParamBase hNEq hDeltaEq (k := k) y
    have key := H S (hEpsEq.le.trans (min_le_left _ _)) (Constraint ι V)
      (fun a => (InfiniteDepthScaling.S dep ⟨A, ε, hA, εpos⟩ (mapConstraint (fun v l => ((y v l : ℤ) : ZMod (p ^ n))) a)).eval (stageSubspace ζ E σ))
      (ArithmeticCore.constraintSpace p dep P.N y) q.1 q.2
      ((hCover q hq).1.mono fun a ha => pr a ha) ((hCover q hq).2.mono fun a ha => pr a ha)
    have hScaledNEq : InfiniteDepthScaling.N ⟨A, ε, hA, εpos⟩ * σ = P.N := hNEq.symm
    simp only [evalConstraintExpr, CoordinateModels.LatticeExpression.eval_compose]
    rw [hScaledNEq, relativeMass]
    refine key.trans (mul_le_mul_of_nonneg_right ?_ S.relativeMass_pos.le)
    change C * _ * P.ε ≤ η
    rw [hEpsEq]
    exact (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (hWeightLe q hq) hC) εpos.le).trans hEpsSmall

end ArithmeticCore.G
