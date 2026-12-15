/- Reading edition
Defines the replicated index set and proves a square step with new potential parameter (1
+ δ)Ψ/640 + c′ card(X) + c′zσ₁ under explicit size and state hypotheses.
-/

module

public import P.Auxiliary.E.EqualityLoadNormalizationUnderLifts
import P.Auxiliary.S.SegmentPairingCostAssembly

@[expose] public section

namespace AuxiliaryTheory.SignedSumProduct.DecodeBudget
open Finset FiniteConstructions Classical
open TensorRestrictions (BinaryVector)
open W (F)
open Comp (DependsOnOneCoord binaryEncode binaryDecode binaryEncode_binaryDecode binaryEncode_lt_two_pow binaryEncode_injective binaryEncode_eq_sum)
open Fintype (card)
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section

abbrev replicatedSquareIndex (D depth4 : Type) :=
  Σ q : ResidualIndex D depth4 ⊕ TaggedIndex D depth4, Fin (q.elim (fun _ => 640) fun _ => 1279)

open AuxiliaryTheory.SignedSumProduct.DecodeBudget.SquareStep in
theorem star (D depth4 : Type) [Fintype D] [Fintype depth4] (c : ℕ) {δ : ℝ} (hδ : 0 < δ) :
    ∃ c', ∀ (𝒜 : ExpansionContext) (X : Type) [Fintype X] (π : D → Equiv.Perm X) nR N K (B : ℕ) (Ψ : ℝ), 𝒜.withinBounds → 𝒜.k < 𝒜.km →
    HasEqualityFactorization 𝒜.𝓕 𝒜.p (𝒜.P.i₀ + 𝒜.k) →
    HasBoundedEqualityExpansion 𝒜 c nR N (fun (k : D × ExtendedLabel D depth4 × ExtendedLabel D depth4) b o => (normalize_permutation_endpoints π k.1 b o, cond b k.2.2 k.2.1)) K Ψ →
    c' * (K + 1) < 𝒜.z → card X * card (D × ExtendedLabel D depth4 × ExtendedLabel D depth4) * Ψ ≤ B ^ 2 → nR ≤ 𝒜.nb →
    c' * card X * 𝒜.Γ.budget c' ≤ 𝒜.nb →
    HasBoundedEqualityExpansion (𝒜.next 1) c' (nR + c' * card X * 𝒜.z) (N + c' * (B + card X)) (fun (k : replicatedSquareIndex D depth4) b => endpointPermutation π k.1 b)
      (c' * (K + 1)) ((1 + δ) * (Ψ / 640) + c' * card X + c' * (𝒜.z * 𝒜.σ₁)) := by
  obtain ⟨ε, hε, hεδ⟩ : ∃ ε : ℝ, 0 < ε ∧ (1 + ε) ^ 2 = 1 + δ :=
    ⟨√(1 + δ) - 1, sub_pos.2 (Real.lt_sqrt_of_sq_lt (by linarith)), by
      rw [add_sub_cancel, Real.sq_sqrt (by linarith)]⟩
  obtain ⟨t, ht⟩ := exists_nat_ge (1 + δ + 2 * ((1 + ε) * (1 + ε⁻¹)))
  obtain ⟨c₁, hc₁⟩ : ∃ c₁, c₁ = card (TaggedIndex D depth4) * (14 * c + 1400 + 2) + (14 * c + 1400) := ⟨_, rfl⟩
  obtain ⟨c₂, hn⟩ := norm (ResidualIndex D depth4 ⊕ TaggedIndex D depth4) (Fin 5) convolveMatrix (by rintro (_ | _) <;> simp)
    (card (ResidualIndex D depth4) * (c₁ + 2) + card (ExtendedLabel D depth4 × ExtendedLabel D depth4) + card (TaggedIndex D depth4 × Fin 4) + 22 * c₁ + 7000) hε
  obtain ⟨c', hc'⟩ : ∃ c', c' = 2 * c₂ + 40 + (t + 4) * card (TaggedIndex D depth4) + t + card (ExtendedLabel D depth4) + c := ⟨_, rfl⟩
  refine ⟨c', fun 𝒜 X _ π nR N K B Ψ ok hk ⟨A, ⟨ψ, hψ, hsplit⟩, hA⟩
    ⟨R, Λ, _, _, cl, n, component2, V, hR, hReflect, hst, hDep4, hK, hΨ⟩ hz hB hnb hAtomCount2 => ?_⟩
  have hG : 4 * card (TaggedIndex D depth4) ≤ (t + 4) * card (TaggedIndex D depth4) := Nat.mul_le_mul_right _ (by omega)
  have hCombinedConstLe : c₂ * (2 * K + 1) + 40 * (K + 1) ≤ c' * (K + 1) :=
    le_trans (by nlinarith) (Nat.mul_le_mul_right (K + 1) (by omega : 2 * c₂ + 40 ≤ c'))
  obtain ⟨V', hFrame5, s₁⟩ := exists_common_frame_coordinates ok hk hψ hReflect (fun k o ω => (hK k o ω).trans (by omega)) (hR.trans hnb)
    (le_trans (by
      rw [Fintype.card_prod, mul_comm (card X)]
      exact Nat.mul_le_mul (Nat.mul_le_mul_right _ (by omega)) (budget_mono (by omega))) hAtomCount2)
    (le_trans (by
      rw [Fintype.card_prod, Fintype.card_prod _ X]
      exact Nat.mul_le_mul (Nat.mul_le_mul_right _ (by omega)) (le_trans (Condition.fin.mono (by omega)) pow_le_budget)) hAtomCount2) hst
  obtain ⟨n', hn'⟩ : ∃ n' : squareCoords D depth4 → X → (R ⊕ ((TaggedIndex D depth4 × X) × Fin 𝒜.z) × (Bool ⊕ Unit) → F) → ℕ,
    n' = fun k o ω => n k o fun r => ω (.inl r) := ⟨_, rfl⟩
  rw [← hn'] at s₁
  have hComp7 : ∀ k o, IsCheapDecodable 𝒜.Γ c (n' k o) := fun k o => hn' ▸ (hDep4 k o).comp _
  have hK' : ∀ k o ω, n' k o ω ≤ K := fun k o ω => hn' ▸ hK ..
  have hSumSquaresLe : ∀ ω, Good 𝒜.σ₁ (extendedStep component2 (𝒜.P.i₀ + 𝒜.k)) ω → ∑ k, ∑ o, (n' k o ω : ℝ) ^ 2 ≤ Ψ :=
    fun ω hω => hn' ▸ hΨ _ (growth_restrict_inl hω)
  have hμ := fun o => hc₁ ▸ segment_profile_cheap_decodable (fun u b => Sum.inr (u, b)) o hComp7
  have hRowBound : ∀ ω o g row, (segmentProfile n' (fun u b => Sum.inr (u, b)) o ω g).2 row ≤
      8 * quarterMin (segmentProfile n' (fun u b => Sum.inr (u, b)) o ω g).1 := fun ω o g row =>
    count_active_slot_le (c := quarterMin (pairCounts (n' · · ω) o g)) (by have := quarter_le_counts (n := (n' · · ω)) o g; have := hK' (falseTaggedIndex g) o ω; omega)
  have s₂ := SquareStep.segment_consistency_expansion (𝒜 := 𝒜.next 1) hA hsplit hμ hK' (by dsimp only; omega) (fun ω hω => coeffAbsSum2 (hSumSquaresLe ω hω) hB) s₁
  have s₃ := expand_linking_constraints (𝒜 := 𝒜.next 1) (fun o => (hμ o).map opt) (fun _ _ _ => rfl) s₂
  refine (hn (𝒜.next 1) X X _ _ (fun q b => endpointPermutation π q b) _ (2 * K) _ (3 * B) _ _ V' hFrame5
    (fun q b => (endpointPermutation π q b).injective)
    (fun q p o => (link_data_cheap_decodable (fun k o => (hComp7 k o).mono (by omega)) hμ (fun o => (hμ o).map opt) q p o).mono (by omega))
    (s₃.mono (by omega) le_rfl) (fun q p o ω => rowCount_le (fun _ _ => rfl) (hRowBound ω) (hK' · · ω) q p o)
    (by dsimp only; omega)
    (fun ω hω => (sum_rowCount_le (fun _ _ => rfl) (hRowBound ω)).trans (Nat.mul_le_mul_left 3 (coeffAbsSum2 (hSumSquaresLe ω hω) hB)))
    fun ω hω => link_length_square_sum_le (𝒜 := 𝒜.next 1) hε (fun k o => (hK' k o ω).trans (by dsimp only; omega)) (growth_inr_count_le hω)
      (hSumSquaresLe ω hω)).mono (by omega) ?_ ?_ (by omega) ?_
  · have : card (TaggedIndex D depth4) * 3 ≤ c' := by omega
    rw [Fintype.card_sum, Fintype.card_prod,        Fintype.card_prod, Fintype.card_prod _ X, Fintype.card_fin,
      show card (Bool ⊕ Unit) = 3 by simp]
    nlinarith [Nat.mul_le_mul_right (card           X * 𝒜.z) this]
  · nlinarith [Nat.mul_le_mul_right B (by omega : 31 ≤ c'),
      Nat.mul_le_mul_right (card X) (by omega : 4 * card (TaggedIndex D depth4) ≤ c')]
  · have pos : 0 ≤ (1 + ε) * (1 + ε⁻¹) := by positivity
    have h1 : ((1 + δ) * card (TaggedIndex D depth4) + c₂ : ℝ) ≤ c' := by
      have : t * card (TaggedIndex D depth4) + c₂ ≤ c' := by rw [add_mul] at hc'; omega
      refine le_trans ?_ (Nat.cast_le.2 this); push_cast; gcongr; linarith
    have h2 : (2 * ((1 + ε) * (1 + ε⁻¹)) : ℝ) ≤ c' :=
      le_trans (by linarith) (Nat.cast_le.2 (by omega : t ≤ c'))
    have h3 := mul_le_mul_of_nonneg_right h1 (card X).cast_nonneg
    have h4 := mul_le_mul_of_nonneg_right h2 (by positivity : (0 : ℝ) ≤ 𝒜.z * 𝒜.σ₁)
    rw [← hεδ] at h3 ⊢
    dsimp only
    linarith

end
end AuxiliaryTheory.SignedSumProduct.DecodeBudget
