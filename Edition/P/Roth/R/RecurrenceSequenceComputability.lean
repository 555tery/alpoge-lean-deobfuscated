/- Reading edition
Establishes primitive recursiveness of integer arithmetic, list sums, and a sliding-window
list recurrence evaluator, proving equivalence with the specification sequence to conclude
computability of integer linear recurrence evaluation.
-/

module
public import P.Roth.S.SkolemProblemSpecifications

@[expose] public section

namespace ArithmeticCore.Roth2.Subspace2

open Encodable

private lemma encode_intEquivNatSumNat (z : ℤ) :
    encode (Equiv.intEquivNatSumNat z) = encode z := by
  cases z <;> rfl

private lemma primrec_intEquivNatSumNat : Primrec (Equiv.intEquivNatSumNat : ℤ → ℕ ⊕ ℕ) :=
  Primrec.encode_iff.1 (Primrec.encode.of_eq fun z => (encode_intEquivNatSumNat z).symm)

private lemma primrec_intEquivNatSumNat_symm :
    Primrec (Equiv.intEquivNatSumNat.symm : ℕ ⊕ ℕ → ℤ) :=
  Primrec.encode_iff.1 (Primrec.encode.of_eq fun s => by
    rw [← encode_intEquivNatSumNat, Equiv.apply_symm_apply])

private def intSplitPosNeg (z : ℤ) : ℕ × ℕ := (z.toNat, (-z).toNat)

private def natPairSubInt (p : ℕ × ℕ) : ℤ := (p.1 : ℤ) - p.2

private lemma primrec_intSplitPosNeg : Primrec intSplitPosNeg := by
  refine (Primrec.sumCasesOn primrec_intEquivNatSumNat
    (Primrec.pair Primrec.snd (Primrec.const 0)).to₂
    (Primrec.pair (Primrec.const 0) (Primrec.succ.comp Primrec.snd)).to₂).of_eq fun z => ?_
  cases z with
  | ofNat n => change (n, 0) = (n, (-(n : ℤ)).toNat); simp
  | negSucc n => rfl

private lemma primrec_natPairSubInt : Primrec natPairSubInt := by
  have hle : PrimrecPred fun p : ℕ × ℕ => p.2 ≤ p.1 :=
    Primrec.nat_le.comp Primrec.snd Primrec.fst
  refine (Primrec.ite hle
    (primrec_intEquivNatSumNat_symm.comp
      (Primrec.sumInl.comp (Primrec.nat_sub.comp Primrec.fst Primrec.snd)))
    (primrec_intEquivNatSumNat_symm.comp
      (Primrec.sumInr.comp (Primrec.nat_sub.comp
        (Primrec.nat_sub.comp Primrec.snd Primrec.fst) (Primrec.const 1))))).of_eq ?_
  rintro ⟨a, b⟩
  simp only [natPairSubInt]
  split_ifs with h
  · change ((a - b : ℕ) : ℤ) = _
    push_cast [h]
    ring
  · change Int.negSucc (b - a - 1) = _
    rw [Int.negSucc_eq]
    push_cast [show 1 ≤ b - a by omega, show a ≤ b by omega]
    ring

private lemma primrec2_int_add : Primrec₂ ((· + ·) : ℤ → ℤ → ℤ) := by
  have h1 := primrec_intSplitPosNeg.comp (Primrec.fst : Primrec fun p : ℤ × ℤ => p.1)
  have h2 := primrec_intSplitPosNeg.comp (Primrec.snd : Primrec fun p : ℤ × ℤ => p.2)
  refine (primrec_natPairSubInt.comp (Primrec.pair
    (Primrec.nat_add.comp (Primrec.fst.comp h1) (Primrec.fst.comp h2))
    (Primrec.nat_add.comp (Primrec.snd.comp h1) (Primrec.snd.comp h2)))).of_eq ?_
  rintro ⟨z, w⟩
  have hz := Int.toNat_sub_toNat_neg z
  have hw := Int.toNat_sub_toNat_neg w
  simp only [natPairSubInt, intSplitPosNeg]
  push_cast
  linear_combination hz + hw

private lemma primrec2_int_mul : Primrec₂ ((· * ·) : ℤ → ℤ → ℤ) := by
  have h1 := primrec_intSplitPosNeg.comp (Primrec.fst : Primrec fun p : ℤ × ℤ => p.1)
  have h2 := primrec_intSplitPosNeg.comp (Primrec.snd : Primrec fun p : ℤ × ℤ => p.2)
  refine (primrec_natPairSubInt.comp (Primrec.pair
    (Primrec.nat_add.comp (Primrec.nat_mul.comp (Primrec.fst.comp h1) (Primrec.fst.comp h2))
      (Primrec.nat_mul.comp (Primrec.snd.comp h1) (Primrec.snd.comp h2)))
    (Primrec.nat_add.comp (Primrec.nat_mul.comp (Primrec.fst.comp h1) (Primrec.snd.comp h2))
      (Primrec.nat_mul.comp (Primrec.snd.comp h1) (Primrec.fst.comp h2))))).of_eq ?_
  rintro ⟨z, w⟩
  have hz := Int.toNat_sub_toNat_neg z
  have hw := Int.toNat_sub_toNat_neg w
  simp only [natPairSubInt, intSplitPosNeg]
  push_cast
  linear_combination ((w.toNat : ℤ) - ((-w).toNat : ℤ)) * hz + z * hw

private lemma primrec_list_int_sum : Primrec (List.sum : List ℤ → ℤ) :=
  (Primrec.list_foldr Primrec.id (Primrec.const 0)
    (primrec2_int_add.comp (Primrec.fst.comp Primrec.snd) (Primrec.snd.comp Primrec.snd)).to₂).of_eq
    fun l => by induction l <;> simp_all

private def listRecNextTerm (c w : List ℤ) : ℤ :=
  ((List.range c.length).map fun j => c.getD j 0 * w.getD (c.length - 1 - j) 0).sum

private def listRecStep (c w : List ℤ) : List ℤ := w.tail ++ [listRecNextTerm c w]

private def listRecInit (c u0 : List ℤ) : List ℤ :=
  (List.range c.length).map fun i => u0.getD i 0

private def listRecEval (c u0 : List ℤ) (k : ℕ) : ℤ :=
  ((listRecStep c)^[k] (listRecInit c u0)).getD 0 0

private lemma listRecNextTerm_ofFn (c : List ℤ) (s : Fin c.length → ℤ) :
    listRecNextTerm c (List.ofFn s) = ∑ i : Fin c.length, c.get i * s (Fin.rev i) := by
  rw [← List.sum_ofFn, listRecNextTerm]
  congr 1
  apply List.ext_getElem (by simp)
  intro j h1 h2
  simp only [List.length_map, List.length_range] at h1
  simp [List.getD_eq_getElem?_getD, List.getElem?_ofFn, Fin.rev, h1,
    show c.length - 1 - j < c.length by omega, show c.length - (j + 1) = c.length - 1 - j by omega]

private lemma ofFn_recStep_eq_listRecStep (c : List ℤ) (hN : 0 < c.length) (s : Fin c.length → ℤ) :
    List.ofFn (reverseStateRecurrenceStep c.length (fun i => c.get i) s) = listRecStep c (List.ofFn s) := by
  simp only [listRecStep]
  apply List.ext_getElem (by simp; omega)
  intro j h1 h2
  simp only [List.length_ofFn] at h1
  rw [List.getElem_ofFn, reverseStateRecurrenceStep]
  split_ifs with h <;> dsimp only at h
  · rw [List.getElem_append_left (by simp; omega)]
    simp
  · rw [List.getElem_append_right (by simp; omega)]
    simp [listRecNextTerm_ofFn]

private lemma listRecStep_iterate_ofFn (c : List ℤ) (hN : 0 < c.length) (k : ℕ)
    (s : Fin c.length → ℤ) :
    (listRecStep c)^[k] (List.ofFn s) =
      List.ofFn ((reverseStateRecurrenceStep c.length (fun i => c.get i))^[k] s) := by
  induction k with
  | zero => rfl
  | succ k ih => rw [Function.iterate_succ_apply', Function.iterate_succ_apply', ih,
      ofFn_recStep_eq_listRecStep c hN]

private lemma listRecStep_nil_iterate (k : ℕ) :
    (listRecStep [])^[k] [] = [] ∨ (listRecStep [])^[k] [] = [0] := by
  induction k with
  | zero => exact Or.inl rfl
  | succ k ih =>
    right
    rw [Function.iterate_succ_apply']
    rcases ih with h | h <;> rw [h] <;> rfl

private lemma listRecEval_eq_recSeqList (c u0 : List ℤ) (k : ℕ) :
    listRecEval c u0 k = paddedSkolemSequence c u0 k := by
  rcases Nat.eq_zero_or_pos c.length with h | hN
  · obtain rfl := List.length_eq_zero_iff.1 h
    have : listRecInit [] u0 = [] := rfl
    rw [listRecEval, this, paddedSkolemSequence, reverseStateRecurrenceTerm]
    simp only [List.length_nil, Nat.lt_irrefl, ↓reduceDIte]
    rcases listRecStep_nil_iterate k with h' | h' <;> rw [h'] <;> rfl
  · have hPrefixEq : listRecInit c u0 = List.ofFn fun i : Fin c.length => u0.getD i 0 := by
      apply List.ext_getElem (by simp [listRecInit])
      intro j h1 h2
      simp [listRecInit]
    rw [listRecEval, hPrefixEq, listRecStep_iterate_ofFn c hN, paddedSkolemSequence, reverseStateRecurrenceTerm]
    simp [List.getD_eq_getElem?_getD, hN]

private lemma primrec2_listRecNextTerm : Primrec₂ listRecNextTerm := by
  have hN : Primrec fun p : List ℤ × List ℤ => p.1.length := Primrec.list_length.comp Primrec.fst
  have hPointwise : Primrec₂ fun (p : List ℤ × List ℤ) (j : ℕ) =>
      p.1.getD j 0 * p.2.getD (p.1.length - 1 - j) 0 :=
    primrec2_int_mul.comp ((Primrec.list_getD 0).comp (Primrec.fst.comp Primrec.fst) Primrec.snd)
      ((Primrec.list_getD 0).comp (Primrec.snd.comp Primrec.fst)
        (Primrec.nat_sub.comp (Primrec.nat_sub.comp (hN.comp Primrec.fst) (Primrec.const 1))
          Primrec.snd))
  exact primrec_list_int_sum.comp (Primrec.list_map (Primrec.list_range.comp hN) hPointwise)

private lemma primrec2_listRecStep : Primrec₂ listRecStep :=
  Primrec.list_concat.comp (Primrec.list_tail.comp Primrec.snd) primrec2_listRecNextTerm

private lemma primrec2_listRecInit : Primrec₂ listRecInit :=
  Primrec.list_map (Primrec.list_range.comp (Primrec.list_length.comp Primrec.fst))
    ((Primrec.list_getD 0).comp (Primrec.snd.comp Primrec.fst) Primrec.snd)

private lemma primrec_listRecEval :
    Primrec fun q : (List ℤ × List ℤ) × ℕ => listRecEval q.1.1 q.1.2 q.2 :=
  (Primrec.list_getD 0).comp
    (Primrec.nat_iterate Primrec.snd
      (primrec2_listRecInit.comp (Primrec.fst.comp Primrec.fst) (Primrec.snd.comp Primrec.fst))
      (primrec2_listRecStep.comp (Primrec.fst.comp (Primrec.fst.comp Primrec.fst)) Primrec.snd))
    (Primrec.const 0)

theorem computable_recSeqList : RecSeqListComputableSpec :=
  (primrec_listRecEval.of_eq fun q => listRecEval_eq_recSeqList q.1.1 q.1.2 q.2).to_comp

end ArithmeticCore.Roth2.Subspace2
