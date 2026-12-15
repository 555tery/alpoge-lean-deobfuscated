/- Reading edition
Uses permutations preserving nonsingular intermediate matrices to construct a bounded
rooted tree of tuples joined by single coordinate replacements.
-/

module
public import P.Vojta.E.EffectiveFieldReductionStatements
public import P.Vojta.L.LogarithmicFrameExchangeTree

@[expose] public section

namespace ArithmeticCore.V.Vojta.Field
open ArithmeticCore.V.Derivations2
open Fintype (card)

private theorem card_exchange_tree_nodes_le (B : Type) [Fintype B] (s : ℕ) :
    card (Option (B × Fin s)) ≤ 1 + (s + 1) * card B := by
  rw [Fintype.card_option, Fintype.card_prod, Fintype.card_fin]
  nlinarith [Nat.zero_le (card B)]

private theorem exchange_coordinate_eq_base_or_input (X : DerivationFrame) {B : Type} (ξ : B → Fin X.s → X.K)
    (π : B → Equiv.Perm (Fin X.s)) (o : Option (B × Fin X.s)) (i : Fin X.s) :
    exchangeTreeFrame X ξ π o i = X.T i ∨ ∃ b j, exchangeTreeFrame X ξ π o i = ξ b j := by
  rcases o with _ | ⟨b, k⟩
  · exact Or.inl rfl
  · change replaceBasisPrefix X (ξ b ∘ π b) ((k : ℕ) + 1) i = X.T i ∨
      ∃ b' j, replaceBasisPrefix X (ξ b ∘ π b) ((k : ℕ) + 1) i = ξ b' j
    unfold replaceBasisPrefix
    split_ifs
    · exact Or.inr ⟨b, π b i, rfl⟩
    · exact Or.inl rfl

private theorem exchange_parent_rank_and_coordinates (X : DerivationFrame) (hs : 0 < X.s) {B : Type}
    (ξ : B → Fin X.s → X.K) (π : B → Equiv.Perm (Fin X.s)) (b : B) (k : Fin X.s) :
    exchangeTreeDepth (exchangeTreeParent (some (b, k))) < exchangeTreeDepth (some (b, k)) ∧
      ∀ i ≠ exchangeTreeIndex hs (some (b, k)),
        exchangeTreeFrame X ξ π (exchangeTreeParent (some (b, k))) i = exchangeTreeFrame X ξ π (some (b, k)) i := by
  have hNonzero : ∀ i : Fin X.s, i ≠ k → ((i : ℕ) < k + 1 ↔ (i : ℕ) < k) := fun i hi => by
    have : (i : ℕ) ≠ k := fun h => hi (Fin.ext h)
    omega
  by_cases hk : (k : ℕ) = 0
  · rw [exchangeTreeParent, ite_eq_left hk]
    refine ⟨Nat.succ_pos _, fun i hi => ?_⟩
    change X.T i = if (i : ℕ) < (k : ℕ) + 1 then (ξ b ∘ π b) i else X.T i
    exact (ite_eq_right (by rw [hNonzero i hi]; omega)).symm
  · rw [exchangeTreeParent, ite_eq_right hk]
    refine ⟨by simp only [exchangeTreeDepth]; omega, fun i hi => ?_⟩
    change (if (i : ℕ) < (k : ℕ) - 1 + 1 then (ξ b ∘ π b) i else X.T i) =
      if (i : ℕ) < (k : ℕ) + 1 then (ξ b ∘ π b) i else X.T i
    simp only [Nat.sub_add_cancel (Nat.pos_of_ne_zero hk), hNonzero i hi]

theorem exchange_tree_of_column_exchange : ExchangeTreeOfColumnExchange := by
  intro auxiliary X hs B _ ξ hξ
  have hT : logJacobianDet X.D X.T ≠ 0 := fun h => by
    simpa [h] using logDerivDet_basis_mul_prod_eq_one X
  choose π hπ using fun b => auxiliary X.K X.s (Matrix.of fun a j => X.D a (ξ b j) / ξ b j)
    (Matrix.of fun a j => X.D a (X.T j) / X.T j) (hξ b) hT
  have hη : ∀ o, logJacobianDet X.D (exchangeTreeFrame X ξ π o) ≠ 0 := by
    rintro (_ | ⟨b, k⟩)
    · exact hT
    · change logJacobianDet X.D (replaceBasisPrefix X (ξ b ∘ π b) ((k : ℕ) + 1)) ≠ 0
      rw [logDerivDet_replaceBasisPrefix]
      exact hπ b _
  refine ⟨Option (B × Fin X.s), inferInstance, exchangeTreeFrame X ξ π, none, exchangeTreeParent, exchangeTreeDepth,
    exchangeTreeIndex hs, card_exchange_tree_nodes_le B X.s, exchange_coordinate_eq_base_or_input X ξ π, rfl, logDerivDet_basis_mul_prod_eq_one X,
    fun o => ⟨hη o, coordinate_ne_zero_of_log_jacobian_det (hη o), ?_⟩, rfl, ?_, fun b => ?_⟩
  · rcases o with _ | ⟨b, k⟩
    · exact Nat.zero_le _
    · exact k.isLt
  · rintro (_ | ⟨b, k⟩) hNonzero
    · exact absurd rfl hNonzero
    · exact exchange_parent_rank_and_coordinates X hs ξ π b k
  · refine ⟨some (b, ⟨X.s - 1, Nat.sub_lt hs Nat.one_pos⟩), π b, funext fun i => ?_⟩
    change (if (i : ℕ) < X.s - 1 + 1 then (ξ b ∘ π b) i else X.T i) = (ξ b ∘ π b) i
    exact ite_eq_left (by omega)

end ArithmeticCore.V.Vojta.Field
