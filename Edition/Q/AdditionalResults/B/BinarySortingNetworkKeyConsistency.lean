/- Reading edition
Builds a sorting network on binary vectors and proves that at most (u + 1)² comparison
layers suffice to detect inconsistent values sharing a monotone key.
-/

module
public import Q.AdditionalResults.C.ComparatorLayersAndKeyConsistency
public import Mathlib.Algebra.CharP.Two

@[expose] public section

namespace TensorRestrictions.sortedRowsIndicator
open FiniteConstructions
set_option linter.unusedSectionVars false

abbrev LayerList (u : ℕ) := List (BinaryVector u × Fin u)
def consBit {u} (b : ZMod 2) (p : BinaryVector u) : BinaryVector (u + 1) := Fin.cons b p
def lift {u} (L : LayerList u) : LayerList (u + 1) := L.map fun l => (consBit 0 l.1, l.2.succ)
def extend5 : ∀ u, LayerList u
  | 0 => []
  | u + 1 => (consBit 1 0, 0) :: lift (extend5 u)
def exists_binary_sort_permutation : ∀ u, LayerList u
  | 0 => []
  | u + 1 => lift (exists_binary_sort_permutation u) ++ (consBit 1 1, 0) :: lift (extend5 u)
def keyCheckLayers : ∀ u, LayerList u
  | 0 => []
  | u + 1 => (consBit 1 1, 0) :: lift (keyCheckLayers u)
def val : ∀ {u}, BinaryVector u → ℕ
  | 0, _ => 0
  | u + 1, p => (p 0).val * 2 ^ u + val (Fin.tail p)

variable {u : ℕ} {α β : Type} [LinearOrder α] [LinearOrder β] {key : α → β}
lemma cons_add_cons (a b) (p q : BinaryVector u) : consBit a p + consBit b q = consBit (a + b) (p + q) := by
  ext i; cases i using Fin.cases <;> rfl
lemma binary_cons_cases {P : BinaryVector (u + 1) → Prop} (h0 : ∀ p, P (consBit 0 p)) (h1 : ∀ p, P (consBit 1 p)) (p) : P p := by
  have : ∀ a : ZMod 2, a = 0 ∨ a = 1 := by decide
  rw [← Fin.cons_self_tail p]
  rcases this (p 0) with e | e <;> rw [e]; exacts [h0 _, h1 _]
lemma val_cons_zero (p : BinaryVector u) : val (consBit 0 p) = val p := by simp [val, consBit]
lemma val_cons_one (p : BinaryVector u) : val (consBit 1 p) = 2 ^ u + val p := by simp [val, consBit, ZMod.val_one]
lemma zmod_two_one_add_one : (1 + 1 : ZMod 2) = 0 := by decide
lemma val_one2 (p : BinaryVector u) : val (p + 1) + val p + 1 = 2 ^ u := by
  induction u with
  | zero => rfl
  | succ u ih =>
    have e : (1 : BinaryVector (u + 1)) = consBit 1 1 := by ext i; cases i using Fin.cases <;> rfl
    induction p using binary_cons_cases <;> simp only [e, cons_add_cons, zmod_two_one_add_one, zero_add,
        val_cons_zero, val_cons_one, pow_succ] <;>
      grind
lemma val_zero2 : val (0 : BinaryVector u) = 0 := by
  induction u with
  | zero => rfl
  | succ u ih => simp only [val, Pi.zero_apply, ZMod.val_zero, zero_mul, zero_add]; exact ih

noncomputable def applyLayers : LayerList u → (BinaryVector u → α) → BinaryVector u → α
  | [], it => it
  | l :: L, it => applyLayers L (compareLayer l it)
lemma run_append (L L' : LayerList u) (it : BinaryVector u → α) : applyLayers (L ++ L') it = applyLayers L' (applyLayers L it) := by
  induction L generalizing it <;> simp [applyLayers, *]
lemma key_consistent_append_tail (L L' : LayerList u) (it : BinaryVector u → α) (h : SlotIndex2 key (L ++ L') it) :
    SlotIndex2 key L' (applyLayers L it) := by
  induction L generalizing it with
  | nil => exact h
  | cons l L ih => exact ih _ h.2
lemma lift_layer_apply_cons (l : BinaryVector u × Fin u) (it : BinaryVector (u + 1) → α) (b) :
    (fun p => compareLayer (consBit 0 l.1, l.2.succ) it (consBit b p)) = compareLayer l fun p => it (consBit b p) := by
  ext p; simp only [compareLayer, cons_add_cons, add_zero]; rfl
lemma run_lift_cons (L : LayerList u) (it : BinaryVector (u + 1) → α) (b p) :
    applyLayers (lift L) it (consBit b p) = applyLayers L (fun p => it (consBit b p)) p := by
  induction L generalizing it with
  | nil => rfl
  | cons l L ih => rw [applyLayers, ← lift_layer_apply_cons]; exact ih _
lemma key_consistent_of_lift (L : LayerList u) (it : BinaryVector (u + 1) → α) (b) (h : SlotIndex2 key (lift L) it) :
    SlotIndex2 key L fun p => it (consBit b p) := by
  induction L generalizing it with
  | nil => trivial
  | cons l L ih =>
    exact ⟨fun p => by simpa only [cons_add_cons, add_zero] using h.1 (consBit b p), lift_layer_apply_cons l it b ▸ ih _ h.2⟩
lemma cross_layer_cons_zero (x p : BinaryVector u) (it : BinaryVector (u + 1) → α) :
    compareLayer (consBit 1 x, 0) it (consBit 0 p) = min (it (consBit 0 p)) (it (consBit 1 (p + x))) := by
  simp only [compareLayer, cons_add_cons, zero_add]; exact if_pos rfl
lemma compare_layer_cons_one_eq_max (x p : BinaryVector u) (it : BinaryVector (u + 1) → α) :
    compareLayer (consBit 1 x, 0) it (consBit 1 p) = max (it (consBit 1 p)) (it (consBit 0 (p + x))) := by
  simp only [compareLayer, cons_add_cons, zmod_two_one_add_one]; exact if_neg (one_ne_zero (α := ZMod 2))

lemma layer_output_eq_input (l) (it : BinaryVector u → α) (p) : ∃ q, compareLayer l it p = it q := by
  unfold compareLayer; split_ifs
  exacts [(min_choice ..).elim (⟨_, ·⟩) (⟨_, ·⟩), (max_choice ..).elim (⟨_, ·⟩) (⟨_, ·⟩)]
lemma run_output_eq_input (L : LayerList u) (it : BinaryVector u → α) (p) : ∃ q, applyLayers L it p = it q := by
  induction L generalizing it with
  | nil => exact ⟨p, rfl⟩
  | cons l L ih => obtain ⟨q, e⟩ := ih (compareLayer l it); exact (layer_output_eq_input l it q).imp fun _ => e.trans
lemma input_eq_run_output (L : LayerList u) (hL : ∀ l ∈ L, l.1 l.2 = 1) (it : BinaryVector u → α) (p) :
    ∃ q, it p = applyLayers L it q := by
  induction L generalizing it p with
  | nil => exact ⟨p, rfl⟩
  | cons l L ih =>
    obtain ⟨q, e⟩ : ∃ q, it p = compareLayer l it q := by
      have e : p + l.1 + l.1 = p := by ext; simp [add_assoc, CharTwo.add_self_eq_zero]
      have : ∀ a : ZMod 2, a + 1 = 0 ↔ ¬ a = 0 := by decide
      by_contra hc
      have h1 := not_exists.1 hc p; have h2 := not_exists.1 hc (p + l.1)
      simp only [compareLayer, e, Pi.add_apply, hL l (by simp), this] at h1 h2
      grind
    exact e ▸ ih (fun l h => hL l (by simp [h])) _ q

def SortedByValue (it : BinaryVector u → α) : Prop := ∀ p q, val p ≤ val q → it p ≤ it q
def BinaryIndex (it : BinaryVector u → α) : Prop := ∀ t, ∃ a b, (∀ p, t ≤ it p ↔ a ≤ val p ∧ val p < b) ∨
  ∀ p, t ≤ it p ↔ ¬ (a ≤ val p ∧ val p < b)

lemma join2 {L : LayerList u} (ih : ∀ it : BinaryVector u → α, BinaryIndex it → SortedByValue (applyLayers L it))
    (it : BinaryVector (u + 1) → α)
    (h0 : BinaryIndex fun p => it (consBit 0 p)) (h1 : BinaryIndex fun p => it (consBit 1 p))
    (h : ∀ t p q, t ≤ it (consBit 0 p) → t ≤ it (consBit 1 q)) : SortedByValue (applyLayers (lift L) it) := by
  intro p q
  induction p using binary_cons_cases with
  | h0 p =>
    induction q using binary_cons_cases with
    | h0 q => simpa only [val_cons_zero, run_lift_cons] using ih _ h0 p q
    | h1 q =>
      obtain ⟨_, e⟩ := run_output_eq_input L (fun p => it (consBit 0 p)) p
      obtain ⟨_, e'⟩ := run_output_eq_input L (fun p => it (consBit 1 p)) q
      rw [run_lift_cons, run_lift_cons, e, e']; exact fun _ => h _ _ _ le_rfl
  | h1 p =>
    induction q using binary_cons_cases with
    | h0 q => rw [val_cons_zero, val_cons_one]; have := val_one2 q; omega
    | h1 q => simpa only [val_cons_one, run_lift_cons, add_le_add_iff_left] using ih _ h1 p q

lemma merge_sorts_bitonic (u) : ∀ it : BinaryVector u → α, BinaryIndex it → SortedByValue (applyLayers (extend5 u) it) := by
  induction u with
  | zero => exact fun it _ p q _ => by rw [Subsingleton.elim p q]
  | succ u ih =>
    intro it h
    have key : ∀ a b, ∃ a' b', (∀ v < 2 ^ u, (a ≤ v ∧ v < b ∨ a ≤ 2 ^ u + v ∧ 2 ^ u + v < b) ↔
        a' ≤ v ∧ v < b') ∨ ∀ v < 2 ^ u, (a ≤ v ∧ v < b ∨ a ≤ 2 ^ u + v ∧ 2 ^ u + v < b) ↔
        ¬ (a' ≤ v ∧ v < b') := fun a b => by
      by_cases 2 ^ u ≤ a
      · exact ⟨a - 2 ^ u, b - 2 ^ u, Or.inl (by omega)⟩
      by_cases b ≤ 2 ^ u
      · exact ⟨a, b, Or.inl (by omega)⟩
      · exact ⟨b - 2 ^ u, a, Or.inr (by omega)⟩
    have lt : ∀ p : BinaryVector u, val p < 2 ^ u := fun p => by have := val_one2 p; omega
    refine join2 ih _ (fun t => ?_) (fun t => ?_) fun t p q => ?_ <;>
      obtain ⟨a, b, H | H⟩ := h t <;>
      simp only [cross_layer_cons_zero, compare_layer_cons_one_eq_max, add_zero, le_min_iff, le_max_iff, H, val_cons_zero, val_cons_one]
    · exact ⟨a, b - 2 ^ u, Or.inl fun p => by have := lt p; omega⟩
    · obtain ⟨a', b', e⟩ := key a b
      exact ⟨a', b', e.symm.imp (fun e p => by have := e _ (lt p); omega)
        fun e p => by have := e _ (lt p); omega⟩
    · obtain ⟨a', b', e⟩ := key a b
      exact ⟨a', b', e.imp (fun e p => by have := e _ (lt p); omega)
        fun e p => by have := e _ (lt p); omega⟩
    · exact ⟨a, b - 2 ^ u, Or.inr fun p => by have := lt p; omega⟩
    all_goals have := lt p; have := lt q; omega

lemma SortedByValue.dyadicThreshold {it : BinaryVector u → α} (h : SortedByValue it) (t : α) : ∃ a, ∀ p, t ≤ it p ↔ a ≤ val p := by
  classical
  by_cases e : ∃ n p, val p = n ∧ t ≤ it p
  · obtain ⟨q, e1, e2⟩ := Nat.find_spec e
    exact ⟨_, fun p => ⟨fun h => Nat.find_min' e ⟨p, rfl, h⟩, fun H => e2.trans (h _ _ (e1 ▸ H))⟩⟩
  · exact ⟨2 ^ u, fun p => iff_of_false (fun h => e ⟨_, p, rfl, h⟩) (by have := val_one2 p; omega)⟩

lemma sorting_network_sorts (u) : ∀ it : BinaryVector u → α, SortedByValue (applyLayers (exists_binary_sort_permutation u) it) := by
  induction u with
  | zero => exact fun it p q _ => by rw [Subsingleton.elim p q]
  | succ u ih =>
    intro it
    rw [exists_binary_sort_permutation, run_append]
    refine join2 (merge_sorts_bitonic u) _ (fun t => ?_) (fun t => ?_) fun t p q => ?_ <;>
      obtain ⟨a, A⟩ := (ih fun p => it (consBit 0 p)).dyadicThreshold t <;>
      obtain ⟨b, B⟩ := (ih fun p => it (consBit 1 p)).dyadicThreshold t <;>
      simp only [cross_layer_cons_zero, compare_layer_cons_one_eq_max, le_min_iff, le_max_iff, run_lift_cons, A, B]
    · exact ⟨a, 2 ^ u - b, Or.inl fun p => by have := val_one2 p; omega⟩
    · exact ⟨2 ^ u - a, b, Or.inr fun p => by have := val_one2 p; omega⟩
    · have := val_one2 p; have := val_one2 q; omega

lemma equal_of_sorted_key_checks (hk : Monotone key) (u) : ∀ it : BinaryVector u → α, SortedByValue it →
    SlotIndex2 key (keyCheckLayers u) it →
    ∀ p q, key (it p) = key (it q) → it p = it q := by
  induction u with
  | zero => exact fun it _ _ p q _ => by rw [Subsingleton.elim p q]
  | succ u ih =>
    rintro it h ⟨h1, h2⟩
    have le : ∀ p q, it (consBit 0 p) ≤ it (consBit 1 q) := fun p q => h _ _ (by
      rw [val_cons_zero, val_cons_one]; have := val_one2 p; omega)
    rw [show compareLayer (consBit 1 1, 0) it = it from funext (binary_cons_cases (fun p => by rw [cross_layer_cons_zero,
        min_eq_left (le ..)])
      fun p => by rw [compare_layer_cons_one_eq_max, max_eq_left (le ..)])] at h2
    have hTailIh := ih _ (fun p q e => h _ _ (by rwa [val_cons_zero, val_cons_zero])) (key_consistent_of_lift _ _ 0 h2)
    have g1 := ih _ (fun p q e => h _ _ (by rw [val_cons_one, val_cons_one]; omega)) (key_consistent_of_lift _ _ 1 h2)
    have cr : ∀ p q, key (it (consBit 0 p)) = key (it (consBit 1 q)) → it (consBit 0 p) = it (consBit 1 q) :=
      fun p q e => by
        have a := hk (h (consBit 0 p) (consBit 0 (0 + 1)) (by
          rw [val_cons_zero, val_cons_zero]; have := val_one2 p; have := val_one2 (0 : BinaryVector u); rw [val_zero2] at this
          omega))
        have b := hk (le (0 + 1) 0)
        have c := hk (h (consBit 1 0) (consBit 1 q) (by rw [val_cons_one, val_cons_one, val_zero2]; omega))
        have d := h1 (consBit 1 0)
        simp only [cons_add_cons, zmod_two_one_add_one] at d
        exact (hTailIh _ _ (by order)).trans ((d (by order)).symm.trans (g1 _ _ (by order)))
    exact binary_cons_cases (fun p => binary_cons_cases (hTailIh p) (cr p)) fun p =>
      binary_cons_cases (fun q e => (cr q p e.symm).symm) (g1 p)

theorem exists_grouping_perm_with_size_bound : FiniteConstructions.KeyConsistencyNetwork := by
  intro u
  have lm : ∀ u, (extend5 u).length = u := fun u => by induction u <;> simp [extend5, lift, *]
  have hKeyLayersLength : ∀ u, (keyCheckLayers u).length = u := fun u => by induction u <;> simp [keyCheckLayers, lift, *]
  have hSortLengthLe : ∀ u, (exists_binary_sort_permutation u).length ≤ u ^ 2 := fun u => by
    induction u <;> simp [exists_binary_sort_permutation, lift, lm]; nlinarith
  have hLiftPreservesOne : ∀ {u} {L : LayerList u}, (∀ l ∈ L, l.1 l.2 = 1) → ∀ l ∈ lift L, l.1 l.2 = 1 := fun h l hl => by
    obtain ⟨l, h2, rfl⟩ := List.mem_map.1 hl; exact h l h2
  have hLayerEvalOne : ∀ u, ∀ l ∈ extend5 u, l.1 l.2 = 1 := fun u => by
    induction u with
    | zero => simp [extend5]
    | succ u ih => exact List.forall_mem_cons.2 ⟨rfl, hLiftPreservesOne ih⟩
  have hSortEvalOne : ∀ u, ∀ l ∈ exists_binary_sort_permutation u, l.1 l.2 = 1 := fun u => by
    induction u with
    | zero => simp [exists_binary_sort_permutation]
    | succ u ih => exact List.forall_mem_append.2 ⟨hLiftPreservesOne ih, List.forall_mem_cons.2 ⟨rfl,
        hLiftPreservesOne (hLayerEvalOne u)⟩⟩
  refine ⟨exists_binary_sort_permutation u ++ keyCheckLayers u, by rw [List.length_append, hKeyLayersLength]; nlinarith [hSortLengthLe u],
    fun α β _ _ key hk it => ⟨fun h p q => ?_, ?_⟩⟩
  · obtain ⟨p, e⟩ := input_eq_run_output _ (hSortEvalOne u) it p; obtain ⟨q, e'⟩ := input_eq_run_output _ (hSortEvalOne u) it q
    rw [e, e']; exact equal_of_sorted_key_checks hk u _ (sorting_network_sorts u it) (key_consistent_append_tail _ _ _ h) p q
  · induction exists_binary_sort_permutation u ++ keyCheckLayers u generalizing it with
    | nil => exact fun _ => trivial
    | cons l L ih =>
      refine fun h => ⟨fun p => h _ _, ih _ fun p q => ?_⟩
      obtain ⟨p, e⟩ := layer_output_eq_input l it p; obtain ⟨q, e'⟩ := layer_output_eq_input l it q
      rw [e, e']; exact h p q

end TensorRestrictions.sortedRowsIndicator
