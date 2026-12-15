/- Reading edition
Combines lattice expression bookkeeping, a cubic growth estimate and an auxiliary weighted
system to establish the main heights statement for the constructed data.
-/

module

public import P.CoordinateModels.S.SpreadPredicateForFrames
public import P.CoordinateModels.S.SevenSlotWittConstraintDimensions
public import P.CoordinateModels.A.AffinePartnerRelativeDimension
public import P.CoordinateModels.P.ProductsOfWittTranslationUnits
public import P.CoordinateModels.S.SevenSlotFrameReindexing

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace AuxiliaryTheory.CoordinateModels
open AuxiliaryEstimate

private theorem everyAtom_map {α β : Type} {q : β → Prop} {f : α → β} {x : LatticeExpression α} (h : x.everyAtom fun a => q (f a)) :
    (x.map f).everyAtom q := LatticeExpression.everyAtom.compose_sum (q := fun a => q (f a)) (q' := q) (g :=
        fun a => .atom (f a)) (fun _ ha => ha) h

private theorem withinBounds_map {V V' : Type} (f : V → V') {a : Constraint V} (h : a.withinBounds) : (a.map f).withinBounds := by
  cases a <;> exact h

private theorem exists_cubic_dominant {ρ a : ℝ} : ∃ σ₁ : ℝ, ∀ σ, σ₁ ≤ σ → ρ * σ + a * σ + 3 ≤ σ ^ 3 ∧ 2 < σ ^ 3 := by
  refine ⟨max 2 (|ρ + a| + 2), fun σ h => ?_⟩
  have h₂ : 2 ≤ σ := (le_max_left _ _).trans h
  have h₃ : ρ + a + 2 ≤ σ := by linarith [le_abs_self (ρ + a), (le_max_right _ _).trans h]
  have h₄ : σ ^ 2 ≤ σ ^ 3 := by nlinarith
  constructor <;> nlinarith

section Prime
variable {p : ℕ} [Fact p.Prime] [NeZero p] {W : PrimeCoordinates.ResidueClosureModel p} {n : ℕ} {ζ :
    EffectiveMixedShimuraModelForm.PrimePowerCombination W n} {σ : ℝ}
  {E : IsPlaneNorm n → PrimeCoordinates.SampleDomain → ZMod (p ^ n)} (d : GaussianFiltrationData ζ (σ ^ 2)
      (coordLevel (CoordinateModels.WittPolynomials.sevenSlotDepth n)) (reindexSevenSlotFrame E)) {P : Orthogonal2}

private theorem exists_depth_and_approximation (ok : P.withinBounds (coordLevel
    (CoordinateModels.WittPolynomials.sevenSlotDepth n)) (σ ^ 2)) (hCut3 : P.R + P.Δ + 3 ≤ p) (hp : p ≠ 2) :
    ∃ (D : ℕ) (m : AsympMonotone d.interp P D), Nonempty (WittLiftWithBasis p (dep :=
        CoordinateModels.WittPolynomials.sevenSlotDepth n) m.a.T D P.N) := by
  obtain ⟨c, hc⟩ := d.exists_eventual_translation_data hp
  obtain ⟨D, hD, hD'⟩ := (hc.and (eventually_nonempty_geometric_lift d.interp ok c)).exists
  obtain ⟨m⟩ := hD' hD
  have hΔ : 0 < P.Δ := (mul_pos_iff_of_pos_left ok.ε_pos).1 (lt_of_lt_of_le (by norm_num) ok.hundred_le_lam)
  have hN : 0 < P.N := (mul_pos_iff_of_pos_left ok.ε_pos).1 (ok.delta_eq_eps_mul_N ▸ hΔ)
  exact ⟨D, m, nonempty_witt_lift_of_degree_cutoff (dep := CoordinateModels.WittPolynomials.sevenSlotDepth n) m.a.rep
      (fun I β => m.cut2 hCut3 I β) (by linarith [ok.five_mul_N_le_R])⟩

variable (ok : P.withinBounds (coordLevel (CoordinateModels.WittPolynomials.sevenSlotDepth n)) (σ ^ 2)) (hCut3 :
    P.R + P.Δ + 3 ≤ p) {D : ℕ} {m : AsympMonotone d.interp P D}
  (h : WittLiftWithBasis p (dep := CoordinateModels.WittPolynomials.sevenSlotDepth n) m.a.T D P.N)
abbrev AuxiliaryEstimate.toWeightedSystem : AffineWeightedSystem (CoordinateModels.WittPolynomials.sevenSlotDepth n) :=
    ⟨p, W.M, σ ^ 2, d.interp, P, ok, D, m, hCut3, h⟩

private theorem pair2 (hn : 0 < n) {s : InfiniteDepthScaling} (hA : P.A = s.A * σ) (hN : P.N = s.N * σ) (hΔ : P.Δ = s.ε * P.N)
    (a : Constraint (CoordinateFamily (ZMod (p ^ n)))) (ha : a.withinBounds) :
    (toWeightedSystem d ok hCut3 h).Pair ((s.S n a).eval (stageSubspace ζ E σ)) (constraintSpace p
        (PrimeCoordinates.PrimeFieldClosure p) n P.N a) := by
  cases a with
  | t z T θ => exact .inl ⟨fun l => ((z l).val : ℤ), T, θ * P.N, sevenSlot_coords_nonempty hn ha.1,
      eval_shift_constraint d hA hN hΔ z T θ, rfl⟩
  | c ω γ =>
    obtain ⟨l, hl⟩ := ha.2.1
    obtain ⟨β, rfl⟩ := exists_coord_index_of_slot hn l
    exact .inr ⟨ω, γ * P.N, ha.1, ⟨β, hl⟩, eval_weight_constraint d hA hN hΔ ω γ, rfl⟩
end Prime

theorem heights_statement_holds : ApproximatesDistance frameSpreadPredicate normalizedConstraintDimension := by
  intro n V 𝒲 η hn hFamily hη
  obtain ⟨C, ε₀, hC, hε₀, H⟩ := uniform_rel_eval_approx (WittPolynomials.sevenSlotDepth n)
  set k : ℝ := (𝒲.map fun q => ((atomCount q.1 : ℝ) + atomCount q.2)).sum with hk
  have hk₀ : ∀ x ∈ 𝒲.map fun q => ((atomCount q.1 : ℝ) + atomCount q.2), 0 ≤ x := by
    intro x hx
    obtain ⟨q, -, rfl⟩ := List.mem_map.1 hx
    positivity
  have hAtomCountSumLeK : ∀ q ∈ 𝒲, ((atomCount q.1 : ℝ) + atomCount q.2) ≤ k := fun q hq =>
    List.single_le_sum hk₀ _ (List.mem_map_of_mem hq)
  have hk₁ : 0 ≤ k := List.sum_nonneg hk₀
  set b : ℝ := (Fintype.card (WittPolynomials.CoordIndex (WittPolynomials.sevenSlotDepth n)) : ℝ) with hb
  have hb₀ : 0 ≤ b := Nat.cast_nonneg _
  set ε := min ε₀ (min (1 / (100 * (b + 1))) (η / (C * k + 1))) with hε
  have εpos : 0 < ε := by positivity
  have hScaledEpsLeOne : 100 * (b + 1) * ε ≤ 1 := by
    have : ε ≤ 1 / (100 * (b + 1)) := (min_le_right _ _).trans (min_le_left _ _)
    rwa [le_div_iff₀ (by positivity), mul_comm] at this
  have hCKEpsLeEta : C * k * ε ≤ η := by
    have : ε ≤ η / (C * k + 1) := (min_le_right _ _).trans (min_le_right _ _)
    rw [le_div_iff₀ (by positivity)] at this
    nlinarith
  obtain ⟨A, ρ, v₀, σ₀, hA, hParamAux, par⟩ := exists_scaled_parameters (coordLevel
      (WittPolynomials.sevenSlotDepth n)) εpos hScaledEpsLeOne
  obtain ⟨σ₁, hSigmaThreshold⟩ := exists_cubic_dominant (ρ := ρ) (a := ε * (ε / A))
  refine ⟨⟨A, ε, hA, εpos⟩, v₀ / 2, max σ₀ σ₁, by positivity, ?_⟩
  intro p _ _ W ζ σ E y ex hUniformMultiplier hσ hp val hValAux
  obtain ⟨P, hParamBase, hNEq, hParamScale, hEpsEq, ok, hVolume⟩ := par σ ((le_max_left _ _).trans hσ)
  obtain ⟨cut, two⟩ := hSigmaThreshold σ ((le_max_right _ _).trans hσ)
  have hDeltaEq : P.Δ = ε * P.N := hEpsEq ▸ ok.delta_eq_eps_mul_N
  have hCut3 : P.R + P.Δ + 3 ≤ p := by
    rw [hParamScale, hDeltaEq, hNEq, ← mul_assoc ε]
    exact cut.trans hp
  have hp2 : p ≠ 2 := by
    rintro rfl
    exact absurd (two.trans_le hp) (by norm_num)
  obtain ⟨blocks2⟩ := IsAdmissibleZeta.blocks ex (coordLevel (CoordinateModels.WittPolynomials.sevenSlotDepth n))
      (reindexSevenSlotFrame E) (sevenSlot_level_lt hn) (nondegenerate_reindexSevenSlotFrame hUniformMultiplier)
  let d : GaussianFiltrationData ζ (σ ^ 2) (coordLevel (CoordinateModels.WittPolynomials.sevenSlotDepth n))
      (reindexSevenSlotFrame E) := ⟨ex, sevenSlot_level_lt hn,
      nondegenerate_reindexSevenSlotFrame hUniformMultiplier, blocks2⟩
  obtain ⟨D, m, ⟨h⟩⟩ := exists_depth_and_approximation d ok hCut3 hp2
  let S := toWeightedSystem d ok hCut3 h
  have relativeMass : hValAux = S.X.relativeMass S.P := congrArg₂ ValuedLattice.rel (eval_M_eq_geometric_M d hParamBase)
      (eval_lower_eq_geometric_lower d hParamBase hNEq hDeltaEq)
  have pair := pair2 d ok hCut3 h hn (s := ⟨A, ε, hA, εpos⟩) hParamBase hNEq hDeltaEq
  refine ⟨?_, fun q hq => ?_⟩
  · have hAbsLower := (abs_le.1 S.relativeMass_simplex_error).1
    have small : 10 * b * P.ε ≤ 1 / 2 := by rw [hEpsEq]; nlinarith
    have pos : 0 ≤ P.r * volume.real (simplex (CoordinateModels.WittPolynomials.CoordIndex
        (CoordinateModels.WittPolynomials.sevenSlotDepth n)) P.N) := hParamAux.le.trans hVolume
    rw [relativeMass]
    change -(10 * b * P.ε * (P.r * volume.real (simplex _ P.N))) ≤ S.X.relativeMass S.P - P.r * volume.real (simplex _ P.N) at hAbsLower
    nlinarith
  · have key := H S (hEpsEq.le.trans (min_le_left _ _)) _ (fun a => (InfiniteDepthScaling.S ⟨A, ε, hA,
      εpos⟩ n a).eval (stageSubspace ζ E σ))
      (constraintSpace p (PrimeCoordinates.PrimeFieldClosure p) n P.N) (q.1.map (Constraint.map y)) (q.2.map (Constraint.map y))
      (everyAtom_map ((hFamily q hq).1.mono fun a ha => pair _ (withinBounds_map y ha)))
      (everyAtom_map ((hFamily q hq).2.mono fun a ha => pair _ (withinBounds_map y ha)))
    have hScaledNEq : InfiniteDepthScaling.N ⟨A, ε, hA, εpos⟩ * σ = P.N := hNEq.symm
    simp only [val, LatticeExpression.eval_compose]
    rw [hScaledNEq, relativeMass]
    refine key.trans (mul_le_mul_of_nonneg_right ?_ S.relativeMass_pos.le)
    rw [atomCount_map, atomCount_map]
    change C * _ * P.ε ≤ η
    rw [hEpsEq]
    exact (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (hAtomCountSumLeK q hq) hC) εpos.le).trans hCKEpsLeEta

end AuxiliaryTheory.CoordinateModels
