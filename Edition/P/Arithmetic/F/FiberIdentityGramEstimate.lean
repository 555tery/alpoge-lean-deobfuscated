/- Reading edition
Establishes a finite field fiber identity Gram estimate for distinct indices under the
stated weight, parameter, and sampling hypotheses.
-/

import P.Arithmetic.P.PrimeSelectionInPowerIntervalsPart2
import P.Auxiliary.D.DecomposedPairGramEstimates

open Filter Topology
open scoped NNReal BigOperators
noncomputable section
namespace ArithmeticCore.E.Setup2
open AuxiliaryTheory AuxiliaryTheory.EffectiveMixedShimuraModelForm
    AuxiliaryTheory.EffectiveMixedShimuraModelForm.ScaleAssembly MetricCone

theorem fiber_identity_gram_estimate : fiberIdentityGramEstimate := by
  intro n σ _ _ α γ hNonzero a ha k p _ _ W η Λ 𝒥 l hK hη hJSpec hl hp E N β χ s hE hN hβ hs
  obtain ⟨b, c, hc, hb, hbc, parts⟩ := ElementaryShear.exists_pair_decomposition_of_interlace hNonzero ha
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
  have main := ElementaryShear.decomposed_pair_estimate 𝒥 hE hNonzero hK hη hJSpec hl (b := ElementaryShear.patchState η Λ b)
    (fun l m => by simp only [ElementaryShear.importedHeightGapProof, ElementaryShear.tail_sum_patch_weights,
        hb, sub_self]) hc (parts η Λ)
        (card.symm ▸ hp) s
  have size := (ElementaryShear.norm_point_combine_le (Finset.univ.map ⟨_, hN⟩) _ s).trans
      (Finset.sum_le_card_nsmul _ _ _ fun t _ =>
    ElementaryShear.norm_comb_patch_le 𝒥 (ElementaryShear.nondegenerate_shear hE hNonzero t) hη hJSpec hl a)
  rw [card] at main size
  refine le_trans ?_ main
  have hκ : 0 ≤ ∑ x ∈ Λ, PrimeCoordinates.lo η x ^ 2 * PrimeCoordinates.dyadicScale η :=
    Finset.sum_nonneg fun x _ => mul_nonneg (sq_nonneg _) (ElementaryShear.log_nonneg2 hη hJSpec)
  have hsum : (∑ j, c j : ℝ) ≤ n := by
    simpa using Finset.sum_le_card_nsmul Finset.univ (fun j => (c j : ℝ)) 1 fun j _ => hc j
  have err := ElementaryShear.combined_error_le_geometric (n := n) (k := k) (S := ∑ q, a q) (p := p) (by positivity)
    (ElementaryShear.card_mul_bound_nonneg hη hJSpec hl) (size.trans_eq (nsmul_eq_mul _ _))
  push_cast
  nlinarith [mul_le_mul_of_nonneg_right hsum (mul_nonneg hη.le hκ)]

end ArithmeticCore.E.Setup2
