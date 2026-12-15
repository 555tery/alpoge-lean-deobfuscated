/- Reading edition
Develops primitive recursive tools for decoding natural number lists, bounding list
encodings by an iterated pairing bound, and combining primitive recursive relations
through parity and pairing splits.
-/

import Mathlib

set_option autoImplicit false
namespace Complexes.NumericalLemmas
open Encodable

def decodeNatList (j : ℕ) : List ℕ := (decode (α := List ℕ) j).getD []
theorem decodeEncode (l : List ℕ) : decodeNatList (encode l) = l := by rw [decodeNatList, encodek, Option.getD_some]
theorem primrec_decodeList : Primrec decodeNatList := Primrec.option_getD.comp Primrec.decode (Primrec.const [])
theorem primrec_ofNat_intList : Primrec (Denumerable.ofNat (List ℤ)) := Primrec.ofNat _
def top (b n : ℕ) : ℕ := (fun x => (b.pair x).succ)^[n] 0
theorem primrec_top : Primrec₂ top :=
  Primrec.nat_iterate Primrec.snd (Primrec.const 0) (Primrec.succ.comp (Primrec₂.natPair.comp (Primrec.fst.comp Primrec.fst) Primrec.snd)).to₂
theorem pair_lt_pair_of_lt_le {x y b c : ℕ} (h : x < b) (h' : y ≤ c) : x.pair y < b.pair c :=
  h'.eq_or_lt.elim (fun e => e ▸ Nat.pair_lt_pair_left _ h) fun l => (Nat.pair_lt_pair_left _ h).trans (Nat.pair_lt_pair_right _ l)
theorem encode_le_top (b : ℕ) : ∀ l : List ℕ, (∀ x ∈ l, x < b) → encode l ≤ top b l.length
  | [], _ => le_rfl
  | x :: l, h => by
    rw [encode_list_cons, List.length_cons, top, Function.iterate_succ_apply']
    exact Nat.succ_le_succ (pair_lt_pair_of_lt_le (h x List.mem_cons_self) (encode_le_top b l fun y m => h y (List.mem_cons_of_mem _ m))).le
theorem primrecRel_listCode {m : ℕ → ℕ → Prop} {g : ℕ → ℕ} (hm : PrimrecRel m) (hg : Primrec g) :
    PrimrecRel fun k j => encode (decodeNatList j) = j ∧ (decodeNatList j).length = g k ∧ ∀ x ∈ decodeNatList j, m k x :=
  (Primrec.eq.comp (Primrec.encode.comp (primrec_decodeList.comp Primrec.snd)) Primrec.snd).and
    ((Primrec.eq.comp (Primrec.list_length.comp (primrec_decodeList.comp Primrec.snd)) (hg.comp Primrec.fst)).and
      ((PrimrecRel.forall_mem_list (R := fun x k => m k x) (hm.comp Primrec.snd Primrec.fst)).comp (primrec_decodeList.comp Primrec.snd) Primrec.fst))
theorem valid_list_code_iff_exists_fin_function {T : Type} (c : T → ℕ) (n j : ℕ) :
    (encode (decodeNatList j) = j ∧ (decodeNatList j).length = n ∧ ∀ x ∈ decodeNatList j, ∃ i, c i = x) ↔ ∃ w : Fin n → T, encode (List.ofFn (c ∘ w)) = j := by
  constructor
  · rintro ⟨e, rfl, h⟩
    choose f hf using fun i : Fin (decodeNatList j).length => h _ (List.get_mem _ i)
    exact ⟨f, by rw [show c ∘ f = (decodeNatList j).get from funext hf, List.ofFn_get, e]⟩
  · rintro ⟨w, rfl⟩
    rw [decodeEncode]
    exact ⟨rfl, List.length_ofFn, fun x h => let ⟨i, e⟩ := List.mem_ofFn.1 h; ⟨w i, e⟩⟩
theorem decodeList_getD_ofFn {n : ℕ} (f : Fin n → ℕ) (i : Fin n) : (decodeNatList (encode (List.ofFn f))).getD i 0 = f i := by
  simp [decodeEncode]
theorem primrecRel_zero_or_pred {m : ℕ → ℕ → Prop} (hm : PrimrecRel m) : PrimrecRel fun k j => j = 0 ∨ m k j.pred :=
  (Primrec.eq.comp Primrec.snd (Primrec.const 0)).or (hm.comp Primrec.fst (Primrec.pred.comp Primrec.snd))
theorem primrecRel_unpair_and {m m' : ℕ → ℕ → Prop} (hm : PrimrecRel m) (hm' : PrimrecRel m') : PrimrecRel fun k j : ℕ => m k j.unpair.1 ∧ m' k j.unpair.2 :=
  (hm.comp Primrec.fst (Primrec.fst.comp (Primrec.unpair.comp Primrec.snd))).and (hm'.comp Primrec.fst (Primrec.snd.comp (Primrec.unpair.comp Primrec.snd)))
theorem primrecRel_interleave {m m' : ℕ → ℕ → Prop} (hm : PrimrecRel m) (hm' : PrimrecRel m') :
    PrimrecRel fun k j : ℕ => j % 2 = 0 ∧ m k (j / 2) ∨ j % 2 = 1 ∧ m' k (j / 2) :=
  have a : Primrec fun p : ℕ × ℕ => p.2 % 2 := Primrec.nat_mod.comp Primrec.snd (Primrec.const 2)
  have b : Primrec fun p : ℕ × ℕ => p.2 / 2 := Primrec.nat_div.comp Primrec.snd (Primrec.const 2)
  ((Primrec.eq.comp a (Primrec.const 0)).and (hm.comp Primrec.fst b)).or ((Primrec.eq.comp a (Primrec.const 1)).and (hm'.comp Primrec.fst b))
theorem primrec_encode_getD2 {g g' : ℕ → ℕ} (h : Primrec g) (h' : Primrec g') : Primrec fun k => encode ((Denumerable.ofNat (List ℤ) (g k)).getD (g' k) 0) :=
  Primrec.encode.comp ((Primrec.list_getD 0).comp (primrec_ofNat_intList.comp h) h')
end Complexes.NumericalLemmas
