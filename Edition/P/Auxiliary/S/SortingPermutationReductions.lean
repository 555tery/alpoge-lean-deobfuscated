/- Reading edition
Defines stable sorting permutations by a key, reindexes pair data along embeddings, and
asserts a graph reduction realizing a sorting permutation with size about N times key
length.
-/

module

public import P.Auxiliary.S.SumProductReductionCalculus
public import P.Auxiliary.S.SignedReductionsAndSortingChecks
public import Mathlib.Data.Fintype.Sort

@[expose] public section

namespace AuxiliaryTheory.SignedSumProduct.ReductionCalculus
open Finset FiniteConstructions Classical
open TensorRestrictions (BinaryVector)
open W (F)
open Comp (DependsOnOneCoord binaryEncode binaryDecode binaryEncode_binaryDecode binaryEncode_lt_two_pow
    binaryEncode_injective binaryEncode_eq_sum)
open Fintype (card)
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
attribute [local instance] Val.empty2

variable {I J J' CodeBit Kv ValueSlot : Type}

def HasLocalProductExpansion [LinearOrder I] (f : I → ℕ) (σ : I → I) : Prop :=
  ∀ p q, p < q → f (σ p) < f (σ q) ∨ f (σ p) = f (σ q) ∧ σ p < σ q

def permuteRows (σ : (I × Kv → F) → Equiv.Perm I) (x : I × Kv → F) (p : I × Kv) : F := x (σ x p.1, p.2)

def tensorPow_regroup (e : J → J') (f : ValueSlot → Kv) (y : J × ((Bool ⊕ CodeBit) ⊕ Kv) →
    F) (p : J' × ((Bool ⊕ CodeBit) ⊕ ValueSlot)) : F :=
  if o : ∃ j, e j = p.1 then y (o.choose, p.2.map id f) else 0

lemma dependsOnOneCoord_reindexed [Nonempty J] (e : J → J') (f : ValueSlot →
    Kv) (p : J' × ((Bool ⊕ CodeBit) ⊕ ValueSlot)) : DependsOnOneCoord (tensorPow_regroup e f · p) :=
  DependsOnOneCoord.dite2 (fun _ => .coord3 _) fun _ => .const _

lemma reindexed_apply {e : J → J'} (he : e.Injective) (f : ValueSlot → Kv) (y : J × ((Bool ⊕ CodeBit) ⊕ Kv) → F) (j k) :
    tensorPow_regroup e f y (e j, k) = y (j, k.map id f) := by
  have o : ∃ i, e i = e j := ⟨j, rfl⟩
  rw [tensorPow_regroup, dite_eq_left o, he o.choose_spec]

lemma pair_consistency_indicator_reindex {e : J → J'} (he : e.Injective) {f : ValueSlot →
    Kv} (hf : f.Surjective) (y : J × ((Bool ⊕ CodeBit) ⊕ Kv) → F) :
    pairConsistencyIndicator y = pairConsistencyIndicator (tensorPow_regroup e f y) := by
  have h1 : pairConsistencyIndicator y = pairConsistencyIndicator fun p : J × ((Bool ⊕ CodeBit) ⊕ ValueSlot) =>
      y (p.1, p.2.map id f) := by
    simp only [pairConsistencyIndicator, hf.forall, Sum.map_inl, Sum.map_inr, id]
  rw [h1, pair_indicator_eq_prod_of_embedding (K := Unit) (fun _ (p : J × ((Bool ⊕ CodeBit) ⊕ ValueSlot)) =>
      y (p.1, p.2.map id f)) (tensorPow_regroup e f y) fun _ => e]
  · simp
  · intro j hj
    by_cases o : ∃ i, e i = j
    · obtain ⟨i, rfl⟩ := o
      exact ⟨(), i, (reindexed_apply he ..).symm.trans hj, rfl⟩
    · simp [tensorPow_regroup, o] at hj
  · intro _ i _
    simp only [reindexed_apply he]
    exact ⟨fun _ => trivial, fun _ => trivial, fun _ _ _ => trivial, fun j _ => ⟨fun o => he o, trivial⟩⟩

variable [Fintype I] [LinearOrder I] [Fintype Kv] {h n N τ v : ℕ}

lemma sortGraph_reduction [Nonempty Kv] (keySeq : Fin h → Kv) (hn : n + 1 ≤ N) (hN : N ≤ 2 ^ τ) (hWitness : card Kv ≤ v) :
    Reduces (N * (5 * (h + τ) + 3)) (N * τ) (sortedRowsIndicator (n := n + 1) keySeq) (pairConsistencyIndicator (J :=
        Fin (2 * N)) (CodeBit := Fin τ) (Kv := Fin v)) := by
  obtain ⟨L, r, h1, h2, h3, h4⟩ := exists_signed_sort_reduction keySeq (hn.trans hN)
  obtain ⟨e⟩ := Function.Embedding.nonempty_of_card_le (α := Bool × Fin (n + 1)) (β := Fin (2 * N))
    (by simp; omega)
  obtain ⟨e'⟩ := Function.Embedding.nonempty_of_card_le (α := Kv) (β := Fin v) (by simpa using hWitness)
  refine Reduces.target ⟨_, inferInstance, L, r, ?_, of_size_le h2 ?_, h3, h1, h4⟩ _ (dependsOnOneCoord_reindexed e _)
    (pair_consistency_indicator_reindex e.injective (Function.invFun_surjective e'.injective))
  · simpa using Nat.mul_le_mul_right τ hn
  · exact Nat.mul_le_mul_right _ (by omega)

lemma exists_sorting_permutation [Nonempty I] [Nonempty Kv] (keySeq : Fin h → Kv) (hI : card I ≤ N) (hN :
    N ≤ 2 ^ τ) (hWitness : card Kv ≤ v) :
    ∃ σ : (I × Kv → F) → Equiv.Perm I, (∀ x, HasLocalProductExpansion (fun p => binaryEncode fun b => x (p, keySeq b)) (σ x)) ∧
      GraphReduces (N * (5 * (h + τ) + 3)) (N * τ) (permuteRows σ) (pairConsistencyIndicator (J :=
          Fin (2 * N)) (CodeBit := Fin τ) (Kv := Fin v)) := by
  obtain ⟨n, e⟩ := Nat.exists_eq_succ_of_ne_zero (Fintype.card_ne_zero (α := I))
  let o := monoEquivOfFin I e
  refine ⟨fun x => o.toEquiv.permCongr (Tuple.sort fun q => binaryEncode fun b => x (o q, keySeq b)), fun x p q l => ?_, ?_⟩
  · obtain ⟨a, b⟩ := Tuple.eq_sort_iff.1 (rfl : Tuple.sort (fun q => binaryEncode fun b => x (o q, keySeq b)) = _)
    have l := o.symm.strictMono l
    exact (a l.le).lt_or_eq.imp id fun c => ⟨c, o.strictMono (b _ _ l c)⟩
  · refine ((sortGraph_reduction keySeq (e.symm.trans_le hI) hN hWitness).comp (fun (x : I × Kv ⊕ I × Kv → F) y =>
      x (cond y.1 Sum.inr Sum.inl (o y.2.1, y.2.2))) fun _ => .coord3 _).congr fun x => bool_indicator_congr ?_
    rw [funext_iff, Prod.forall, o.surjective.forall]
    simp [permuteRows]

end
end AuxiliaryTheory.SignedSumProduct.ReductionCalculus
