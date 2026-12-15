/- Reading edition
Given an admissible coefficient sequence over an infinite field of characteristic p,
constructs a family of projections onto truncated duals satisfying the projection
predicate relative to the associated product polynomial.
-/

module
public import P.CoordinateModels.W.WittCharacterBranchFactorization
public import P.CoordinateModels.W.WeightedMonomialCountsAndDualDimensions
import P.CoordinateModels.P.ProjectionOntoTruncatedDual

@[expose] public section

noncomputable section
namespace AuxiliaryTheory.CoordinateModels.WittPolynomials
open MvPolynomial

variable {p : ℕ} [Fact p.Prime] {ι : Type} [Fintype ι] [DecidableEq ι] {dep : ι → ℕ}

open TruncatedDuality in
theorem exists_dual_projection {c : ℕ → ℕ} (hc : IsWittCharacterSequence p c) (K : Type) [Field K] [CharP K p] [Infinite K] :
    ∃ π, WittDualityData p dep K π (integerCharacterPolynomial p dep c K) := by
  classical
  choose π₀ hMapEq12 hLim3 using fun (N : ℝ) (hN : N ≤ p) => exists_truncation_map_annihilator (dep := dep) (K := K) hc hN
  have hMapProjection : ∀ N hN τ γ, (dualWeightGE p dep K τ γ).map (π₀ N hN) = truncatedAnnihilator p dep K N
      (weightBelow p dep K τ γ) := fun N hN τ γ => by
    simpa only [dualWeightGE, weightBelow, reversedWeight_eq_slotVectorWeight, indexWeight_eq_slotVectorWeight,
        not_le] using hMapEq12 N hN fun w => γ ≤ slotVectorWeight p dep τ w
  have hle : ∀ N hN τ γ, (dualWeightLE p dep K τ γ).map (π₀ N hN) = truncatedAnnihilator p dep K N
      (weightAbove p dep K τ γ) := fun N hN τ γ => by
    simpa only [dualWeightLE, weightAbove, reversedWeight_eq_slotVectorWeight, indexWeight_eq_slotVectorWeight,
        not_le] using hMapEq12 N hN fun w => slotVectorWeight p dep τ w ≤ γ
  have hlt : ∀ N hN, (dualWeightLT p dep K 1 N).map (π₀ N hN) = ⊤ := fun N hN => by
    rw [← annihilator_weightAtLeast_eq_top]
    simpa only [dualWeightLT, weightAtLeast, reversedWeight_eq_slotVectorWeight, indexWeight_eq_slotVectorWeight,
        not_lt] using hMapEq12 N hN fun w => slotVectorWeight p dep 1 w < N
  refine ⟨fun N => if hN : N ≤ p then π₀ N hN else 0, fun N hN => ?_, fun N hN => ?_, constantCoeff_productPoly hc.zero,
    fun N hN z T θ => ?_, fun N hN τ _ γ => ?_⟩ <;> simp only [dite_eq_left hN]
  · rw [← LinearMap.range_eq_top, eq_top_iff, ← hlt N hN]
    exact LinearMap.map_le_range
  · exact ker_eq_of_map_top_map_bot _ (hlt N hN) ((hMapProjection N hN 1 N).trans annihilator_weightBelow_eq_bot)
  · exact hLim3 N hN z _ _ (hle N hN _ θ)
  · exact hMapProjection N hN τ γ

end AuxiliaryTheory.CoordinateModels.WittPolynomials
