/- Reading edition
Shows that replicating each index r times divides the potential by r up to doubling, and
packages this as a transfer with zero steps and potential factor 2.
-/

module

public import P.Auxiliary.T.TransferStepComposition

@[expose] public section

namespace AuxiliaryTheory.SignedSumProduct.DecodeBudget
open Finset FiniteConstructions Classical
open TensorRestrictions (BinaryVector)
open W (F)
open Fintype (card)
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section

variable {hyp : GradedFunctionFamily → GadgetParams → ℕ → Prop}

private lemma potential_replicate_le {x d r c t : ℕ} {Ψ Φ realBound : ℝ} (hr : 0 < r) (hx : x ≤ realBound) (hΦ : x * d * Ψ ≤ Φ)
    (ht : d * r * c ≤ t) : x * (d * r : ℕ) * ((1 + 1) * (Ψ / r) + c * x) ≤ 2 * Φ + t * realBound ^ 2 := by
  have hr' : (r : ℝ) ≠ 0 := by positivity
  have ht' : (d * r * c : ℝ) ≤ t := by exact_mod_cast ht
  calc x * (d * r : ℕ) * ((1 + 1) * (Ψ / r) + c * x) = 2 * (x * d * Ψ) + d * r * c * x ^ 2 := by
        push_cast; field_simp; ring
    _ ≤ 2 * Φ + t * realBound ^ 2 := by gcongr

lemma replicate_state (D : Type) [Fintype D] {r : ℕ} (hr : 0 < r) (c : ℕ) : ∃ c', ∀ (𝒜 : ExpansionContext) (X : Type) [Fintype X]
    (π : D → Equiv.Perm X) (nR N K B : ℕ) (Ψ : ℝ), HasBoundedEqualityExpansion 𝒜 c nR N
        (normalize_permutation_endpoints π) K Ψ → c' * (K + 1) < 𝒜.z →
    card X * card D * Ψ ≤ B ^ 2 → HasBoundedEqualityExpansion 𝒜 c' nR (N + 6 * B) (normalize_permutation_endpoints fun k :
        Σ _ : D, Fin r => π k.1) (c' * (K + 1))
      ((1 + 1) * (Ψ / r) + c' * card X) := by
  obtain ⟨c', hn⟩ := norm D Unit (fun _ => r) (fun _ => hr) c one_pos
  refine ⟨c', fun 𝒜 X _ π nR N K B Ψ h hK hB => ?_⟩
  obtain ⟨R, Λ, _, _, cl, n, hN, V, hV, ref, state, of_power_of_two_bounds, load, sq⟩ := h
  refine (hn 𝒜 X X R Λ (normalize_permutation_endpoints π) (fun k _ o ω => (n k o ω, (false, true),
      cl k)) K N B (Ψ / r) hN V ref (conditional_perm_injective _)
    (fun k _ o => (of_power_of_two_bounds k o).map (·, (false, true), cl k)) (state.congr (by simp)) (fun k _ => load k) hK
    (fun ω hω => ?_) fun ω hω => ?_).mono le_rfl hV le_rfl le_rfl le_rfl
  · simpa using coeffAbsSum2 (sq ω hω) hB
  · simp only [← sum_div]
    gcongr
    simpa [Control.effectiveLength] using sq ω hω

lemma exists_replicate_transfer (D : Type) [Fintype D] {r : ℕ} (hr : 0 < r) (c : ℕ) :
    ∃ t, transferStep hyp D (Σ _ : D, Fin r) 0 2 1 c t 0 := by
  obtain ⟨c', hn⟩ := replicate_state D hr c
  obtain ⟨t, h1, hSixLe, hd⟩ : ∃ t, c' ≤ t ∧ 6 ≤ t ∧ card D * r * c' ≤ t :=
    ⟨c' + 6 + card D * r * c', by omega, by omega, by omega⟩
  refine ⟨t, fun 𝒜 nR N K hK2 s B realBound Φ _ _ _ sd hΦ H => ?_⟩
  obtain ⟨X, _, _, π, Ψ, hSym, ⟨Y, _, e, hSymCompat, comm⟩, state, hLoad⟩ := H
  refine ⟨X, _, ‹_›, fun k => π k.1, _, by rwa [one_mul],
    ⟨Y, _, e, hSymCompat.trans (Nat.le_mul_of_pos_left _ (by omega)), fun k => comm _⟩,
    (hn 𝒜 X π nR N K B Ψ state (sd.load_of_le h1) (hLoad.trans hΦ)).mono h1 (Nat.le_add_right _ _) (by gcongr)
      (by gcongr) le_rfl, ?_⟩
  have hCard : card (Σ _ : D, Fin r) = card D * r := by simp
  rw [hCard]
  exact potential_replicate_le hr hSym hLoad hd

end
end AuxiliaryTheory.SignedSumProduct.DecodeBudget
