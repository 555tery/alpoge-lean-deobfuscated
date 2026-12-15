/- Reading edition
Expands fixed multiplicity tensors as sums of products indexed by ternary words, bounds
their ℓ¹ norms, and splits them using unique initial zero sets of prescribed size.
-/

module

public import P.Auxiliary.G.GridTensorContractionsAndDiagonalCostsPart2

@[expose] public section

open Finset

namespace AuxiliaryTheory

namespace TensorWordExpansion.MonicPolynomialData
variable {k : ℕ} {Q : Type} (L : Fin 3 → (CellSide → Q) → ℚ)

def wordProduct (w : Fin k → Fin 3) (z : CellSide → Fin k → Q) : ℚ := ∏ i, L (w i) fun l => z l i

theorem tensor_sum_eq_sum_words (τ : Fin 3 → ℕ) :
    fixedMultiplicityTensor L k τ = ∑ w : Fin k → Fin 3, if ∀ c, #{i | w i = c} = τ c then wordProduct L w else 0 := by
  ext z
  simp only [fixedMultiplicityTensor, wordProduct, Finset.sum_apply, ite_apply, Pi.zero_apply]

theorem tensor_power_eq_sum_words [DecidableEq Q] (h : L 0 + L 1 + L 2 = oppositeSideDelta Q) :
    oppositeSideDelta (Fin k → Q) = ∑ w : Fin k → Fin 3, wordProduct L w := by
  ext z
  have h' y : L 0 y + L 1 y + L 2 y = oppositeSideDelta Q y := by simpa using congrFun h y
  simp only [Finset.sum_apply, wordProduct]
  rw [← Fintype.prod_sum fun i c => L c fun l => z l i]
  simp only [Fin.sum_univ_three, h', oppositeSideDelta, Fintype.prod_boole, funext_iff]
  congr 1
  exact propext forall_comm

theorem sum_abs_word_eq_prod [Fintype Q] (w : Fin k → Fin 3) :
    ∑ z, |(wordProduct L w z : ℝ)| = ∏ i, ∑ z, |(L (w i) z : ℝ)| := by
  rw [Fintype.prod_sum]
  exact Fintype.sum_equiv (Equiv.piComm _) _ _ fun z => by simp [wordProduct, Equiv.piComm, abs_prod]

def IsInitialZeroSet (w : Fin k → Fin 3) (M : Finset (Fin k)) : Prop :=
  (∀ i ∈ M, w i = 0) ∧ ∀ i ∉ M, w i = 0 → ∀ i' ∈ M, i' < i

theorem exists_initial_zero_set (w : Fin k → Fin 3) {μ : ℕ} (hμ : μ ≤ #{i | w i = 0}) :
    ∃ M, #M = μ ∧ IsInitialZeroSet w M := by
  induction μ with
  | zero => exact ⟨∅, rfl, by simp [IsInitialZeroSet]⟩
  | succ μ ih =>
    obtain ⟨M, hM, h0, h1⟩ := ih (by omega)
    obtain ⟨m, hm, hMMinimal⟩ := exists_min_image (({i | w i = 0} : Finset (Fin k)) \ M) id
      (sdiff_nonempty.2 fun hs => by have := card_le_card hs; omega)
    simp only [mem_sdiff, mem_filter_univ] at hm
    refine ⟨insert m M, by rw [card_insert_of_notMem hm.2, hM], ?_, fun i hi hw i' hi' => ?_⟩
    · exact fun i hi => (mem_insert.1 hi).elim (· ▸ hm.1) (h0 i)
    · rw [mem_insert, not_or] at hi
      obtain rfl | hi' := mem_insert.1 hi'
      · exact lt_of_le_of_ne (hMMinimal i (by simp [hw, hi.2])) (Ne.symm hi.1)
      · exact h1 i hi.2 hw i' hi'

theorem IsInitialZeroSet.eq_of_card_eq {w : Fin k → Fin 3} {M M' : Finset (Fin k)} (h : IsInitialZeroSet w M)
    (h' : IsInitialZeroSet w M') (hc : #M = #M') : M = M' := by
  by_contra hNonzero
  obtain ⟨a, ha, ha'⟩ := not_subset.1 fun hs => hNonzero (eq_of_subset_of_card_le hs hc.ge)
  obtain ⟨b, hb, hb'⟩ := not_subset.1 fun hs => hNonzero (eq_of_subset_of_card_le hs hc.le).symm
  exact lt_asymm (h'.2 a ha' (h.1 a ha) b hb) (h.2 b hb' (h'.1 b hb) a ha)

theorem tensor_sum_eq_sum_initial_zero_sets (τ : Fin 3 → ℕ) {μ : ℕ} (hμ : μ ≤ τ 0) (z) :
    fixedMultiplicityTensor L k τ z = ∑ M ∈ powersetCard μ univ, (∏ i ∈ M, L 0 fun l => z l i) * combined_hypotheses L k τ M z := by
  simp only [fixedMultiplicityTensor, combined_hypotheses, mul_sum]
  rw [sum_comm]
  refine sum_congr rfl fun ω _ => ?_
  split_ifs with hω
  · obtain ⟨M, hM, hF⟩ := exists_initial_zero_set ω (μ := μ) (by rw [hω 0]; exact hμ)
    rw [sum_eq_single_of_mem M (mem_powersetCard.2 ⟨subset_univ _, hM⟩), if_pos ⟨hω, hF⟩,
      ← prod_mul_prod_compl M (fun i => L (ω i) fun l => z l i)]
    · exact congrArg (· * _) (prod_congr rfl fun i hi => by rw [hF.1 i hi])
    · intro M' hM' hNonzero
      rw [if_neg fun hc => hNonzero (IsInitialZeroSet.eq_of_card_eq hc.2 hF (by rw [(mem_powersetCard.1 hM').2, hM])),
        mul_zero]
  · exact (sum_eq_zero fun M _ => by rw [if_neg fun hc => hω hc.1, mul_zero]).symm

theorem remaining_factor_congr (τ : Fin 3 → ℕ) (M : Finset (Fin k)) {z z' : CellSide → Fin k → Q}
    (h : ∀ l, ∀ i ∉ M, z l i = z' l i) : combined_hypotheses L k τ M z = combined_hypotheses L k τ M z' := by
  refine sum_congr rfl fun ω _ => if_congr Iff.rfl ?_ rfl
  exact prod_congr rfl fun i hi => congrArg _ (funext fun l => h l i (mem_compl.1 hi))

end TensorWordExpansion.MonicPolynomialData

end AuxiliaryTheory
