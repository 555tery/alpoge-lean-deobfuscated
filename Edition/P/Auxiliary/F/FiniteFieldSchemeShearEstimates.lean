/- Reading edition
Proves a bound for tensored finite-field schemes and produces a uniform constant
controlling shear errors in terms of η, squared scale sums, and an error decaying like
1/p.
-/

module

public import P.Auxiliary.G.GluedFiltrationAndEntropyBounds
public import P.Auxiliary.T.ThreePointNormAndFourVertexInequality
import P.Auxiliary.D.DecomposedPairGramEstimates

@[expose] public section

open Filter Topology Asymptotics MeasureTheory
open scoped NNReal BigOperators
noncomputable section

namespace AuxiliaryTheory.EffectiveMixedShimuraModelForm
open MetricCone

variable {p : ℕ} [Fact p.Prime] [NeZero p] {W : PrimeCoordinates.ResidueClosureModel p} {n : ℕ} {η : ℝ} {Λ : Finset ℝ}
theorem schemeTensor_bound (𝒥 : PrimeCoordinates.CombinationSystem W n η Λ) (l : ℝ≥0) (hη : 0 < η ∧
    η < 1 / 4) (hl : ∀ x ∈ Λ, 0 < x ∧ PrimeCoordinates.upperWindow η x ≤ l) :
    PrimePowerCombinationLaws (schemeTensor 𝒥) (∑ x ∈ Λ, PrimeCoordinates.lo η x ^ 2 * PrimeCoordinates.dyadicScale η)
        (∑ x ∈ Λ, PrimeCoordinates.lo η x * PrimeCoordinates.dyadicScale η) l :=
  ElementaryShear.scheme_tensor_admissible 𝒥 l hη hl
omit [Fact p.Prime] [NeZero p] in
theorem exists_shear_error_bound {σ : Type} [Fintype σ] [DecidableEq σ] {α γ : σ} (hNonzero : α ≠ γ) (a : σ × Fin n → ℝ≥0)
    (ha : InterlacingTails (fun j => a (α, j)) fun j => a (γ, j)) (k : ℕ) : ∃ c : ℝ,
    ∀ (p : ℕ) [Fact p.Prime] [NeZero p] (W : PrimeCoordinates.ResidueClosureModel p) (η : ℝ) (Λ : Finset ℝ) (𝒥 :
        PrimeCoordinates.CombinationSystem W n η Λ) (l : ℝ),
      𝒥.SatisfiesFiberIdentity → 0 < η → η < 1 / 4 → (∀ x ∈ Λ, 0 < x ∧ PrimeCoordinates.upperWindow η x ≤ l) → 2 * k + 8 ≤ p →
      CoordinateUpdateGramBound (schemeTensor 𝒥) (∑ x ∈ Λ, PrimeCoordinates.lo η x ^ 2 * PrimeCoordinates.dyadicScale η) α γ a k
        (η * (n * ∑ x ∈ Λ, PrimeCoordinates.lo η x ^ 2 * PrimeCoordinates.dyadicScale η) + c * (Λ.card + 1) ^ 2 * l ^ 2 / p) := by
  obtain ⟨b, c, hc, hb, hbc, parts⟩ := ElementaryShear.exists_pair_decomposition_of_interlace hNonzero ha
  refine ⟨2 * n * k * (2 + 2 * n + n * ∑ q, a q), fun p _ _ W η Λ 𝒥 l hK hη hLam hl hp E N β χ s hE hN hβ hs => ?_⟩
  have dep : ∀ (l : Λ) m, level2 (fun j => ElementaryShear.patchState η Λ a (α, l, j)) (m + 1) ≤
      level2 (fun j => ElementaryShear.patchState η Λ a (γ, l, j)) m := fun l m => by
    rw [ElementaryShear.tail_sum_patch_weights, ElementaryShear.tail_sum_patch_weights]
    exact mul_le_mul_left (ha m).2.2 _
  have label : ∀ v, schemeTensor 𝒥 (Function.update E α fun ω => E α ω + N v * E γ ω) a =
      𝒥.comb (ElementaryShear.joinedRays E α γ (reduceModPrime (N v))) (ElementaryShear.patchState η Λ a) := fun v => by
    obtain ⟨χ', h⟩ := ElementaryShear.exists_digit_decomp_one (N v)
    simpa only [one_mul, ElementaryShear.tensor_eq_comb_patch] using ElementaryShear.comb_update_eq_shear_of_shifted_tail_le
        hE hNonzero 𝒥 isUnit_one h dep
  obtain ⟨χ', hχ⟩ := ElementaryShear.nonempty_lift_int hs
  simp only [label]
  rw [ElementaryShear.tensor_eq_comb_patch, ElementaryShear.tensor_eq_comb_patch,
      ElementaryShear.comb_update_eq_shear_of_shifted_tail_le hE hNonzero 𝒥 hβ hχ dep,
      ElementaryShear.norm_sq_comb_eq_triple_form 𝒥 hE, hbc,
    ElementaryShear.combine_fin_eq_point_combine hN fun t => 𝒥.comb (ElementaryShear.joinedRays E α γ t)
        (ElementaryShear.patchState η Λ a)]
  have card : (Finset.univ.map ⟨_, hN⟩).card = k := by simp
  have main := ElementaryShear.decomposed_pair_estimate 𝒥 hE hNonzero hK hη hLam hl (b := ElementaryShear.patchState η Λ b)
    (fun l m => by simp only [ElementaryShear.importedHeightGapProof, ElementaryShear.tail_sum_patch_weights,
        hb, sub_self]) hc (parts η Λ) (card.symm ▸ hp) s
  have size := (ElementaryShear.norm_point_combine_le (Finset.univ.map ⟨_, hN⟩) _ s).trans (Finset.sum_le_card_nsmul _ _ _ fun t _ =>
    ElementaryShear.norm_comb_patch_le 𝒥 (ElementaryShear.nondegenerate_shear hE hNonzero t) hη hLam hl a)
  rw [card] at main size
  refine le_trans ?_ main
  have hκ : 0 ≤ ∑ x ∈ Λ, PrimeCoordinates.lo η x ^ 2 * PrimeCoordinates.dyadicScale η :=
    Finset.sum_nonneg fun x _ => mul_nonneg (sq_nonneg _) (ElementaryShear.log_nonneg2 hη hLam)
  have hsum : (∑ j, c j : ℝ) ≤ n := by
    simpa using Finset.sum_le_card_nsmul Finset.univ (fun j => (c j : ℝ)) 1 fun j _ => hc j
  have err := ElementaryShear.combined_error_le_geometric (n := n) (k := k) (S := ∑ q, a q) (p := p) (by positivity)
    (ElementaryShear.card_mul_bound_nonneg hη hLam hl) (size.trans_eq (nsmul_eq_mul _ _))
  push_cast
  nlinarith [mul_le_mul_of_nonneg_right hsum (mul_nonneg hη.le hκ)]

end AuxiliaryTheory.EffectiveMixedShimuraModelForm
