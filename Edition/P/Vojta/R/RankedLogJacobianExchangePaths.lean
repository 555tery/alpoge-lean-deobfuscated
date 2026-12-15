/- Reading edition
Builds paths from the transcendence basis to permuted input tuples, controlling node
count, parent ranks and nonvanishing logarithmic Jacobians.
-/

module
public import P.Vojta.E.EffectiveFieldReductionStatements
public import P.Vojta.L.LogarithmicFrameExchangeTree

@[expose] public section

noncomputable section
namespace ArithmeticCore.V.Vojta.Field
open ArithmeticCore.V.Derivations2
open Fintype (card)

private theorem card_option_prod_fin_le (B : Type) [Fintype B] (s : ℕ) :
    card (Option (B × Fin s)) ≤ 1 + (s + 1) * card B := by
  rw [Fintype.card_option, Fintype.card_prod, Fintype.card_fin]
  nlinarith [Nat.zero_le (card B)]

private theorem exchange_coordinate_eq_base_or_input (X : DerivationFrame) {B : Type} (ξ : B → Fin X.s → X.K) (π : B → Equiv.Perm (Fin X.s))
    (o : Option (B × Fin X.s)) (i : Fin X.s) :
    exchangeTreeFrame X ξ π o i = X.T i ∨ ∃ b j, exchangeTreeFrame X ξ π o i = ξ b j := by
  rcases o with _ | ⟨b, k⟩
  · exact Or.inl rfl
  · simp only [exchangeTreeFrame, replaceBasisPrefix, Function.comp_apply]
    split_ifs
    · exact Or.inr ⟨b, π b i, rfl⟩
    · exact Or.inl rfl

private theorem exchangeTreeParent_depth_lt_and_frame_eq (X : DerivationFrame) {B : Type} (ξ : B → Fin X.s → X.K) (π : B → Equiv.Perm (Fin X.s))
    (hs : 0 < X.s) (o : Option (B × Fin X.s)) (hNonzero : o ≠ none) :
    exchangeTreeDepth (exchangeTreeParent o) < exchangeTreeDepth o ∧
      ∀ i ≠ exchangeTreeIndex hs o, exchangeTreeFrame X ξ π (exchangeTreeParent o) i = exchangeTreeFrame X ξ π o i := by
  rcases o with _ | ⟨b, k⟩
  · exact absurd rfl hNonzero
  · by_cases hk : (k : ℕ) = 0
    · have hp : exchangeTreeParent (some (b, k)) = none := ite_eq_left hk
      rw [hp]
      refine ⟨Nat.succ_pos _, fun i hi => ?_⟩
      have hik : (i : ℕ) ≠ k := fun h => hi (Fin.ext h)
      have hlt : ¬ (i : ℕ) < (k : ℕ) + 1 := by omega
      show X.T i = if (i : ℕ) < (k : ℕ) + 1 then (ξ b ∘ π b) i else X.T i
      rw [ite_eq_right hlt]
    · have hp : exchangeTreeParent (some (b, k)) =
          some (b, ⟨k - 1, lt_of_le_of_lt (Nat.sub_le _ _) k.isLt⟩) := ite_eq_right hk
      rw [hp]
      refine ⟨?_, fun i hi => ?_⟩
      · show (k : ℕ) - 1 + 1 < (k : ℕ) + 1
        omega
      · have hik : (i : ℕ) ≠ k := fun h => hi (Fin.ext h)
        have hiff : ((i : ℕ) < (k : ℕ) - 1 + 1 ↔ (i : ℕ) < (k : ℕ) + 1) := by omega
        show (if (i : ℕ) < (k : ℕ) - 1 + 1 then (ξ b ∘ π b) i else X.T i) =
          if (i : ℕ) < (k : ℕ) + 1 then (ξ b ∘ π b) i else X.T i
        by_cases h : (i : ℕ) < (k : ℕ) + 1
        · rw [ite_eq_left (hiff.mpr h), ite_eq_left h]
        · rw [ite_eq_right (fun h' => h (hiff.mp h')), ite_eq_right h]

theorem exchange_tree_of_column_exchange : ExchangeTreeOfColumnExchange := by
  intro auxiliary X hs B _ ξ hξ
  have hT : logJacobianDet X.D X.T ≠ 0 := by
    intro h
    have h1 := logDerivDet_basis_mul_prod_eq_one X
    rw [h, zero_mul] at h1
    exact zero_ne_one h1
  choose π hπ using fun b => auxiliary X.K X.s (Matrix.of fun a j => X.D a (ξ b j) / ξ b j)
    (Matrix.of fun a j => X.D a (X.T j) / X.T j) (hξ b) hT
  have hη : ∀ o, logJacobianDet X.D (exchangeTreeFrame X ξ π o) ≠ 0 := by
    rintro (_ | ⟨b, k⟩)
    · exact hT
    · show logJacobianDet X.D (replaceBasisPrefix X (ξ b ∘ π b) ((k : ℕ) + 1)) ≠ 0
      rw [logDerivDet_replaceBasisPrefix]
      exact hπ b _
  refine ⟨Option (B × Fin X.s), inferInstance, exchangeTreeFrame X ξ π, none, exchangeTreeParent, exchangeTreeDepth, exchangeTreeIndex hs,
    card_option_prod_fin_le B X.s, exchange_coordinate_eq_base_or_input X ξ π, rfl, logDerivDet_basis_mul_prod_eq_one X,
    fun o => ⟨hη o, coordinate_ne_zero_of_log_jacobian_det (hη o), ?_⟩, rfl, exchangeTreeParent_depth_lt_and_frame_eq X ξ π hs, fun b => ?_⟩
  · rcases o with _ | ⟨b, k⟩
    · exact Nat.zero_le _
    · exact Nat.succ_le_of_lt k.isLt
  · refine ⟨some (b, ⟨X.s - 1, Nat.sub_lt hs Nat.one_pos⟩), π b, funext fun i => ?_⟩
    have hi : (i : ℕ) < X.s - 1 + 1 := by
      have := i.isLt
      omega
    show (if (i : ℕ) < X.s - 1 + 1 then (ξ b ∘ π b) i else X.T i) = (ξ b ∘ π b) i
    rw [ite_eq_left hi]

end ArithmeticCore.V.Vojta.Field
