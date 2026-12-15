/- Reading edition
Bounds the encoding of integer lists with bounded entry codes, then derives that definable
predicates remain definable under bounded natural and bounded integer vector existential
quantification.
-/

import P.AdditionalResults.I.IntegerCodingNumericalClosure
import P.AdditionalResults.F.FormulaConnectiveClosure
import P.AdditionalResults.L.ListCodePrimrecToolkit

set_option autoImplicit false
namespace Complexes.NumericalLemmas
open Complexes.FirstOrder3 Complexes.FirstOrder3.NatCoded

theorem encode_intList_le_top (b : ℕ) : ∀ l : List ℤ, (∀ x ∈ l, cd x < b) → Encodable.encode l ≤ NumericalLemmas.top b l.length
  | [], _ => le_rfl
  | x :: l, h => by
    rw [Encodable.encode_list_cons, List.length_cons, NumericalLemmas.top, Function.iterate_succ_apply']
    exact Nat.succ_le_succ (pair_lt_pair_of_lt_le (h x List.mem_cons_self) (encode_intList_le_top b l fun y m => h y (List.mem_cons_of_mem _ m))).le
theorem is_formula_exists_le {Γ : EncodedContext} {N : Γ.α → ℕ} (hN : bigN Γ N) (P : Γ.α → ℕ → Prop) (h : IsFormula (Γ.finiteIndex fun _ => ℕ) fun z => P z.1 z.2) : IsFormula Γ fun a => ∃ n ≤ N a, P a n := by
  obtain ⟨g, hg, e⟩ := hN
  obtain ⟨R, r, q⟩ := h
  refine ⟨_, Γ.L.not _ (Γ.L.pow_bound_le_counting_bound _ _ (Γ.L.not _ r) (Primrec.succ.comp hg)), fun a => ⟨fun ⟨n, l, p⟩ H => H n (Nat.lt_succ_of_le (l.trans_eq (e a))) ((q ⟨a, n⟩).1 p),
    fun H => not_not.1 fun c => H fun n l p => c ⟨n, (Nat.le_of_lt_succ l).trans_eq (e a).symm, (q ⟨a, n⟩).2 p⟩⟩⟩

theorem bounded_quantifier_closure : Complexes.FirstOrder3.BoundedSearchClosure := by
  intro Γ ι _ _ T N hN
  refine ⟨is_formula_exists_le hN, fun P h => ?_⟩
  obtain ⟨b, m, hb, hm, H⟩ := T
  obtain ⟨g, hg, e⟩ := hN
  have u1 : ∀ x y : ℕ, (x.pair y).unpair.1 = x := fun x y => congrArg Prod.fst (Nat.unpair_pair x y)
  have hLeMul3 : ∀ x y : ℕ, (x.pair y).unpair.2 = y := fun x y => congrArg Prod.snd (Nat.unpair_pair x y)
  have hUnpair : ∀ x y z : ℕ, x = ((x.pair y).pair z).unpair.1.unpair.1 := fun x y z => by rw [u1, u1]
  have hC12 : ∀ x y z : ℕ, y = ((x.pair y).pair z).unpair.1.unpair.2 := fun x y z => by rw [u1, hLeMul3]
  have T' : IsPrimrecBoundedIndex (Γ.finiteIndex fun _ => ℕ) fun z => ι z.1 := ⟨fun k => b k.unpair.1, fun k => m k.unpair.1, hb.comp primrec_unpair_fst, hm.comp (primrec_unpair_fst.comp Primrec.fst) Primrec.snd, fun z => by
    have := H z.1
    rw [← u1 (Γ.enc z.1) z.2] at this
    exact this⟩
  have n1 : Datum2 ((Γ.finiteIndex fun _ => ℕ).finiteIndex fun z => ι z.1) fun w => hDist7 w.1.2 w.2 := ⟨_, primrec_encode_getD2 (primrec_unpair_snd.comp primrec_unpair_fst) primrec_unpair_snd, fun w =>
    congrArg₂ (fun x y => Encodable.encode ((Denumerable.ofNat (List ℤ) x).getD y 0)) (hC12 _ _ _) (hLeMul3 _ _).symm⟩
  have hFirstBound4 : bigN ((Γ.finiteIndex fun _ => ℕ).finiteIndex fun z => ι z.1) fun w => N w.1.1 := ⟨_, hg.comp (primrec_unpair_fst.comp primrec_unpair_fst), fun w => (e _).trans (congrArg g (hUnpair _ _ _))⟩
  have sampleDegrees := primrecPred_of_rel (isPrimrecNat_natAbs n1) hFirstBound4 (· ≤ ·) Primrec.nat_le
  obtain ⟨q, hq, s⟩ := primrec_predicate_forall_index T' (fun z i => (hDist7 z.2 i).natAbs ≤ N z.1) sampleDegrees
  refine isFormula_congr3 (is_formula_exists_le (N := fun a => NumericalLemmas.top (2 * g (Γ.enc a) + 1) (b (Γ.enc a))) ⟨_, primrec_top.comp (primrec_odd hg) hb, fun _ => rfl⟩
    (fun a A => (∀ i : ι a, (hDist7 A i).natAbs ≤ N a) ∧ P a (hDist7 A)) (isFormula_and3 ⟨_, Γ.L.nat q hq, s⟩ h)) fun a => ⟨fun ⟨c, l, p⟩ => ?_, fun ⟨A, _, p⟩ => ⟨_, p⟩⟩
  have d : hDist7 (Encodable.encode ((List.range (b (Γ.enc a))).map (Function.extend cd c 0))) = c := funext fun i => by
    have z : ∀ l : List ℤ, Denumerable.ofNat (List ℤ) (Encodable.encode l) = l := fun l => Denumerable.ofNat_encode l
    rw [hDist7, z, List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_range ((H a).1 i), Option.map_some, Option.getD_some, inj.extend_apply]
  refine ⟨_, (encode_intList_le_top (2 * g (Γ.enc a) + 1) ((List.range (b (Γ.enc a))).map (Function.extend cd c 0)) fun x hx => ?_).trans_eq
    (congrArg _ ((List.length_map _).trans List.length_range)), (congrArg (fun c : ι a → ℤ => (∀ i, (c i).natAbs ≤ N a) ∧ P a c) d).mpr ⟨l, p⟩⟩
  obtain ⟨n, -, rfl⟩ := List.mem_map.1 hx
  have : (Function.extend cd c 0 n).natAbs ≤ g (Γ.enc a) := by
    by_cases z : ∃ i : ι a, cd i = n
    · obtain ⟨i, rfl⟩ := z
      rw [inj.extend_apply]
      exact (l i).trans_eq (e a)
    · rw [Function.extend_apply' _ _ _ z]
      exact Nat.zero_le _
  rw [natAbs_eq_cd_succ_div_two] at this
  omega
end Complexes.NumericalLemmas
