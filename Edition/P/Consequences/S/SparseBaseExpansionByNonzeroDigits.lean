/- Reading edition
Expresses a natural number as a sum of distinct base powers with positive digits below the
base, using exactly its number of nonzero digits.
-/

module
public import P.Consequences.S.SparseDigitAbcConjectures

@[expose] public section

namespace ArithmeticResults

private theorem of_digits_eq_sum_nonzero_digits {g : ℕ} :
    ∀ L : List ℕ, (∀ x ∈ L, x < g) → ∃ (E : Finset ℕ) (d : ℕ → ℕ),
      E.card = (L.filter (· ≠ 0)).length ∧ (∀ i ∈ E, 0 < d i ∧ d i < g) ∧
      Nat.ofDigits g L = ∑ i ∈ E, d i * g ^ i
  | [], _ => ⟨∅, fun _ => 0, by simp, by simp, by simp⟩
  | a :: L, h => by
    obtain ⟨E, d, hcard, hd, hsum⟩ :=
      of_digits_eq_sum_nonzero_digits L fun x hx => h x (List.mem_cons_of_mem a hx)
    have ha : a < g := h a List.mem_cons_self
    let d' : ℕ → ℕ := fun i => if i = 0 then a else d (i - 1)
    let E' : Finset ℕ := E.map ⟨Nat.succ, Nat.succ_injective⟩
    have h0 : (0 : ℕ) ∉ E' := by simp [E']
    have hshift : ∑ i ∈ E', d' i * g ^ i = g * ∑ i ∈ E, d i * g ^ i := by
      simp only [E', Finset.sum_map, Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      simp only [Function.Embedding.coeFn_mk, d', Nat.succ_ne_zero, ite_false,
        Nat.succ_sub_one, pow_succ]
      ring
    have hbound : ∀ i ∈ E', 0 < d' i ∧ d' i < g := by
      intro j hj
      obtain ⟨i, hi, rfl⟩ := Finset.mem_map.1 hj
      simpa [d'] using hd i hi
    have hlen : E'.card = E.card := Finset.card_map _
    by_cases ha0 : a = 0
    · refine ⟨E', d', ?_, hbound, ?_⟩
      · rw [hlen, hcard]
        simp [ha0]
      · rw [hshift, Nat.ofDigits_cons, hsum, ha0, zero_add]
    · refine ⟨insert 0 E', d', ?_, ?_, ?_⟩
      · rw [Finset.card_insert_of_notMem h0, hlen, hcard]
        simp [ha0]
      · intro i hi
        rcases Finset.mem_insert.1 hi with rfl | hi
        · simp only [d', ite_true]
          exact ⟨Nat.pos_of_ne_zero ha0, ha⟩
        · exact hbound i hi
      · rw [Finset.sum_insert h0, hshift, Nat.ofDigits_cons, hsum]
        simp [d']

theorem exists_sparse_base_expansion : SparseDigitExpansion := by
  intro g hg N
  obtain ⟨E, d, hcard, hd, hsum⟩ := of_digits_eq_sum_nonzero_digits (Nat.digits g N)
    fun x hx => Nat.digits_lt_base (by omega) hx
  exact ⟨E, d, hcard, hd, by rw [← hsum, Nat.ofDigits_digits]⟩

end ArithmeticResults
