/- Reading edition
Establishes closure rules for computable functions and predicates under arithmetic, tuple
formation, list operations, iteration, logical connectives, bounded quantification, and
primality testing.
-/

import P.AdditionalResults.P.PrimitiveRecursiveIntArithmeticAndBoxes

namespace Computable2.tailComplementSum

attribute [fun_prop] Computable

variable {α β γ σ : Type} [Primcodable α] [Primcodable β] [Primcodable γ] [Primcodable σ]

@[fun_prop] theorem id' : Computable fun a : α => a := Computable.id

@[fun_prop] theorem const (s : σ) : Computable fun _ : α => s := Computable.const s

@[fun_prop] theorem comp {f : β → σ} {g : α → β} (hf : Computable f) (hg : Computable g) :
    Computable fun a => f (g a) := hf.comp hg

@[fun_prop] theorem pair2 {f : α → β} {g : α → γ} (hf : Computable f) (hg : Computable g) :
    Computable fun a => (f a, g a) := hf.pair hg

@[fun_prop] theorem toPaired {f : α → β × γ} (hf : Computable f) : Computable fun a => (f a).1 :=
  Computable.fst.comp hf

@[fun_prop] theorem snd {f : α → β × γ} (hf : Computable f) : Computable fun a => (f a).2 :=
  Computable.snd.comp hf

@[fun_prop] theorem computable_fin_eval {n : ℕ} (i : Fin n) : Computable fun f : Fin n → σ => f i :=
  (pairConsistencyIndicator.extendSeqByList Primrec.id i).to_comp

theorem eq_zero_of_zsmul_eq_zero {f : β → γ → σ} (h : Primrec₂ f) {g : α → β} {k : α → γ} (hg : Computable g)
    (hk : Computable k) : Computable fun a => f (g a) (k a) := h.to_comp.comp hg hk

@[fun_prop] theorem computable_fin_pi {n : ℕ} {f : α → Fin n → σ} (hf : ∀ i, Computable fun a => f a i) :
    Computable fun a i => f a i := by
  induction n with
  | zero => exact (Computable.const default).of_eq fun _ => Subsingleton.elim _ _
  | succ n ih =>
    have h := (pairConsistencyIndicator.prepend (α := σ × (Fin n → σ)) Primrec.fst Primrec.snd).to_comp.comp
      ((hf 0).pair (ih fun i => hf i.succ))
    exact h.of_eq fun a => Fin.cons_self_tail (f a)

section Nat
variable {f g : α → ℕ} (hf : Computable f) (hg : Computable g)
include hf

@[fun_prop] theorem computable_succ : Computable fun a => (f a).succ := Computable.succ.comp hf
@[fun_prop] theorem computable_list_range4 : Computable fun a => List.range (f a) :=
  Primrec.list_range.to_comp.comp hf
@[fun_prop] theorem natCast : Computable fun a => (f a : ℤ) := pairConsistencyIndicator.natCast.to_comp.comp hf
@[fun_prop] theorem symmetricIntRange : Computable fun a => pairConsistencyIndicator.symmetricIntRange (f a) := pairConsistencyIndicator.primrec_symmetricIntRange.to_comp.comp hf
@[fun_prop] theorem computable_unpair : Computable fun a => (f a).unpair := Computable.unpair.comp hf

@[fun_prop] theorem factorial2 : Computable fun a => (f a).factorial :=
  (Computable.nat_rec hf (Computable.const 1) (h := fun _ x => (x.1 + 1) * x.2)
    (eq_zero_of_zsmul_eq_zero Primrec.nat_mul (computable_succ (toPaired Computable.snd)) (snd Computable.snd))).of_eq fun a => by
    induction f a with
    | zero => rfl
    | succ n ih => simp [Nat.factorial, ← ih]

include hg
@[fun_prop] theorem add : Computable fun a => f a + g a := eq_zero_of_zsmul_eq_zero Primrec.nat_add hf hg
@[fun_prop] theorem sub2 : Computable fun a => f a - g a := eq_zero_of_zsmul_eq_zero Primrec.nat_sub hf hg
@[fun_prop] theorem mul : Computable fun a => f a * g a := eq_zero_of_zsmul_eq_zero Primrec.nat_mul hf hg
@[fun_prop] theorem isBetweenAt_of_affine : Computable fun a => f a / g a := eq_zero_of_zsmul_eq_zero Primrec.nat_div hf hg
@[fun_prop] theorem nat_mod2 : Computable fun a => f a % g a := eq_zero_of_zsmul_eq_zero Primrec.nat_mod hf hg
@[fun_prop] theorem max : Computable fun a => max (f a) (g a) := eq_zero_of_zsmul_eq_zero Primrec.nat_max hf hg
@[fun_prop] theorem min : Computable fun a => min (f a) (g a) := eq_zero_of_zsmul_eq_zero Primrec.nat_min hf hg
@[fun_prop] theorem computable_natPair : Computable fun a => Nat.pair (f a) (g a) :=
  eq_zero_of_zsmul_eq_zero Primrec₂.natPair hf hg
@[fun_prop] theorem pow : Computable fun a => f a ^ g a :=
  eq_zero_of_zsmul_eq_zero (Primrec₂.unpaired'.1 Nat.Primrec.pow) hf hg
@[fun_prop] theorem int_gcd : Computable fun a => Nat.gcd (f a) (g a) :=
  (pairConsistencyIndicator.primrec_nat_gcd Primrec.fst Primrec.snd).to_comp.comp (hf.pair hg)

end Nat

section Int
variable {f g : α → ℤ} (hf : Computable f) (hg : Computable g)
include hf

@[fun_prop] theorem computable_int_neg2 : Computable fun a => -f a := (pairConsistencyIndicator.neg2 Primrec.id).to_comp.comp hf
@[fun_prop] theorem natAbs2 : Computable fun a => (f a).natAbs :=
  (pairConsistencyIndicator.natAbs2 Primrec.id).to_comp.comp hf
@[fun_prop] theorem computable_toNat : Computable fun a => (f a).toNat := pairConsistencyIndicator.scaled_adjoint_product_nonneg.to_comp.comp hf
@[fun_prop] theorem computable_pow8 {n : α → ℕ} (hn : Computable n) : Computable fun a => f a ^ n a :=
  (pairConsistencyIndicator.pow Primrec.fst Primrec.snd).to_comp.comp (hf.pair hn)

include hg
@[fun_prop] theorem computable_int_add2 : Computable fun a => f a + g a :=
  (pairConsistencyIndicator.add Primrec.fst Primrec.snd).to_comp.comp (hf.pair hg)
@[fun_prop] theorem computable_int_sub : Computable fun a => f a - g a :=
  (pairConsistencyIndicator.sub2 Primrec.fst Primrec.snd).to_comp.comp (hf.pair hg)
@[fun_prop] theorem computable_int_mul2 : Computable fun a => f a * g a :=
  (pairConsistencyIndicator.mul Primrec.fst Primrec.snd).to_comp.comp (hf.pair hg)

end Int

@[fun_prop] theorem computable_encode {f : α → β} (hf : Computable f) :
    Computable fun a => Encodable.encode (f a) := Computable.encode.comp hf

@[fun_prop] theorem cond2 {c : α → Bool} {f g : α → σ} (hc : Computable c) (hf : Computable f)
    (hg : Computable g) : Computable fun a => cond (c a) (f a) (g a) := hc.cond hf hg

theorem ite_guard {c : α → Prop} [DecidablePred c] {f g : α → σ} (hc : ComputablePred c)
    (hf : Computable f) (hg : Computable g) : Computable fun a => if c a then f a else g a := by
  simpa [Bool.cond_decide] using hc.decide.cond hf hg

@[fun_prop] theorem iterate {h : α → σ → σ} {n : α → ℕ} {g : α → σ}
    (hh : Computable fun x : α × σ => h x.1 x.2) (hn : Computable n) (hg : Computable g) :
    Computable fun a => (h a)^[n a] (g a) :=
  (Computable.nat_rec hn hg (h := fun a x => h a x.2)
    (hh.comp (Computable.fst.pair (snd Computable.snd)))).of_eq fun a => by
    induction n a with
    | zero => rfl
    | succ n ih => simp [Function.iterate_succ_apply', ← ih]

section List
variable {f g : α → List β} (hf : Computable f)
include hf

@[fun_prop] theorem prepend {x : α → β} (hx : Computable x) : Computable fun a => x a :: f a :=
  Computable.list_cons.comp hx hf
@[fun_prop] theorem list_append2 (hg : Computable g) : Computable fun a => f a ++ g a :=
  Computable.list_append.comp hf hg
@[fun_prop] theorem list_length2 : Computable fun a => (f a).length := Computable.list_length.comp hf
@[fun_prop] theorem list_reverse2 : Computable fun a => (f a).reverse := Computable.list_reverse.comp hf
@[fun_prop] theorem computable_tail : Computable fun a => (f a).tail := Primrec.list_tail.to_comp.comp hf

@[fun_prop] theorem list_get_default {n : α → ℕ} {d : α → β} (hn : Computable n) (hd : Computable d) :
    Computable fun a => (f a).getD (n a) (d a) :=
  (Computable.option_getD (Computable.list_getElem?.comp hf hn) hd).of_eq fun a => by simp

@[fun_prop] theorem computable_idxOf [DecidableEq β] {x : α → β} (hx : Computable x) :
    Computable fun a => (f a).idxOf (x a) := eq_zero_of_zsmul_eq_zero Primrec.list_idxOf hx hf

@[fun_prop] theorem foldl {h : α → σ → β → σ} {s : α → σ}
    (hh : Computable fun x : α × σ × β => h x.1 x.2.1 x.2.2) (hs : Computable s) :
    Computable fun a => (f a).foldl (h a) (s a) := by
  have h1 : Computable₂ fun (a : α) (x : ℕ × σ) =>
      (Option.casesOn (f a)[x.1]? x.2 (h a x.2) : σ) :=
    Computable.option_casesOn (o := fun y : α × ℕ × σ => (f y.1)[y.2.1]?)
      (Computable.list_getElem?.comp (hf.comp Computable.fst) (toPaired Computable.snd))
      (snd Computable.snd)
      (hh.comp ((toPaired Computable.fst).pair ((snd (snd Computable.fst)).pair Computable.snd)))
  refine (Computable.nat_rec (list_length2 hf) hs h1).of_eq fun a => ?_
  suffices ∀ n, Nat.rec (motive := fun _ => σ) (s a)
      (fun y IH => (Option.casesOn (f a)[y]? IH (h a IH) : σ)) n =
      ((f a).take n).foldl (h a) (s a) by simpa using this (f a).length
  intro n
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [List.take_add_one, List.foldl_append, ← ih]
    cases h2 : (f a)[n]? <;> simp [h2]

@[fun_prop] theorem foldr {h : α → β → σ → σ} {s : α → σ}
    (hh : Computable fun x : α × β × σ => h x.1 x.2.1 x.2.2) (hs : Computable s) :
    Computable fun a => (f a).foldr (h a) (s a) :=
  (foldl (list_reverse2 hf) (h := fun a x y => h a y x)
    (hh.comp (Computable.fst.pair ((snd Computable.snd).pair (toPaired Computable.snd)))) hs).of_eq
    fun a => by simp [List.foldl_reverse]

@[fun_prop] theorem map {h : α → β → σ} (hh : Computable fun x : α × β => h x.1 x.2) :
    Computable fun a => (f a).map (h a) :=
  (foldr hf (h := fun a b l => h a b :: l) (s := fun _ => [])
    (prepend (snd Computable.snd) (hh.comp (Computable.fst.pair (toPaired Computable.snd))))
    (Computable.const _)).of_eq fun a => by induction f a <;> simp [*]

@[fun_prop] theorem list_flat_map {h : α → β → List σ} (hh : Computable fun x : α × β => h x.1 x.2) :
    Computable fun a => (f a).flatMap (h a) :=
  (foldr hf (h := fun a b l => h a b ++ l) (s := fun _ => [])
    (list_append2 (hh.comp (Computable.fst.pair (toPaired Computable.snd))) (snd Computable.snd))
    (Computable.const _)).of_eq fun a => by induction f a <;> simp [*]

@[fun_prop] theorem list_filter {h : α → β → Bool} (hh : Computable fun x : α × β => h x.1 x.2) :
    Computable fun a => (f a).filter (h a) :=
  (foldr hf (h := fun a b l => bif h a b then b :: l else l) (s := fun _ => [])
    (cond2 (hh.comp (Computable.fst.pair (toPaired Computable.snd)))
      (prepend (snd Computable.snd) (toPaired Computable.snd)) (snd Computable.snd))
    (Computable.const _)).of_eq fun a => by
    induction f a with
    | nil => rfl
    | cons b l ih => cases h2 : h a b <;> simp [h2, ← ih]

@[fun_prop] theorem list_sublists_reverse_order : Computable fun a => (f a).sublists' :=
  (foldr hf (h := fun _ b (l : List (List β)) => l ++ l.map fun x => b :: x) (s := fun _ => [[]])
    (by fun_prop) (Computable.const _)).of_eq fun a => by
    induction f a with
    | nil => rfl
    | cons b l ih => simp [List.sublists'_cons, ← ih]

end List

@[fun_prop] theorem list_nat_sum {f : α → List ℕ} (hf : Computable f) : Computable fun a => (f a).sum :=
  (foldr hf (h := fun _ b s => b + s) (s := fun _ => 0) (by fun_prop) (by fun_prop)).of_eq
    fun a => by induction f a <;> simp [*]

@[fun_prop] theorem computable_int_list_sum {f : α → List ℤ} (hf : Computable f) : Computable fun a => (f a).sum :=
  (foldr hf (h := fun _ b s => b + s) (s := fun _ => 0) (by fun_prop) (by fun_prop)).of_eq
    fun a => by induction f a <;> simp [*]

@[fun_prop] theorem computable_replicate {n : α → ℕ} {x : α → β} (hn : Computable n) (hx : Computable x) :
    Computable fun a => List.replicate (n a) (x a) :=
  (map (computable_list_range4 hn) (h := fun a _ => x a) (by fun_prop)).of_eq fun a => by simp

section Pred
variable {p q : α → Prop}

theorem pred_comp {p : β → Prop} (hp : ComputablePred p) {g : α → β} (hg : Computable g) :
    ComputablePred fun a => p (g a) := by
  classical
  exact (hp.decide.comp hg).computablePred

theorem pred_and (hp : ComputablePred p) (hq : ComputablePred q) : ComputablePred fun a => p a ∧ q a := by
  classical
  exact Computable.computablePred ((eq_zero_of_zsmul_eq_zero Primrec.and hp.decide hq.decide).of_eq fun a => by simp)

theorem pred_or (hp : ComputablePred p) (hq : ComputablePred q) : ComputablePred fun a => p a ∨ q a :=
  (pred_and hp.not hq.not).not.of_eq fun _ => by tauto

theorem pred_imp (hp : ComputablePred p) (hq : ComputablePred q) : ComputablePred fun a => p a → q a :=
  (pred_and hp hq.not).not.of_eq fun _ => by tauto

theorem computablePred_iff (hp : ComputablePred p) (hq : ComputablePred q) : ComputablePred fun a => p a ↔ q a :=
  (pred_and (pred_imp hp hq) (pred_imp hq hp)).of_eq fun _ => by tauto

theorem pred_eq {f g : α → β} (hf : Computable f) (hg : Computable g) :
    ComputablePred fun a => f a = g a :=
  pred_comp (PrimrecPred.computablePred (Primrec.eq (α := β))) (hf.pair hg)

theorem computablePred_nat_le {f g : α → ℕ} (hf : Computable f) (hg : Computable g) :
    ComputablePred fun a => f a ≤ g a :=
  pred_comp (PrimrecPred.computablePred Primrec.nat_le) (hf.pair hg)

theorem pred_nat_lt {f g : α → ℕ} (hf : Computable f) (hg : Computable g) :
    ComputablePred fun a => f a < g a := computablePred_nat_le (computable_succ hf) hg

theorem pred_nat_dvd {f g : α → ℕ} (hf : Computable f) (hg : Computable g) :
    ComputablePred fun a => f a ∣ g a :=
  (pred_eq (nat_mod2 hg hf) (const 0)).of_eq fun _ => (Nat.dvd_iff_mod_eq_zero ..).symm

theorem computablePred_int_dvd {f g : α → ℤ} (hf : Computable f) (hg : Computable g) :
    ComputablePred fun a => f a ∣ g a :=
  (pred_nat_dvd (natAbs2 hf) (natAbs2 hg)).of_eq fun _ => Int.natAbs_dvd_natAbs

theorem pred_forall_mem_list {r : α → β → Prop} (hr : ComputablePred fun x : α × β => r x.1 x.2) {l : α → List β}
    (hl : Computable l) : ComputablePred fun a => ∀ b ∈ l a, r a b := by
  classical
  exact (pred_eq (list_filter hl (h := fun a b => decide (r a b)) hr.decide) hl).of_eq fun a => by simp

theorem pred_exists_mem_list {r : α → β → Prop} (hr : ComputablePred fun x : α × β => r x.1 x.2) {l : α → List β}
    (hl : Computable l) : ComputablePred fun a => ∃ b ∈ l a, r a b :=
  (pred_forall_mem_list (r := fun a b => ¬ r a b) hr.not hl).not.of_eq fun _ => by simp

theorem pred_list_mem {x : α → β} {l : α → List β} (hx : Computable x) (hl : Computable l) :
    ComputablePred fun a => x a ∈ l a :=
  (pred_exists_mem_list (r := fun a b => b = x a) (pred_eq (by fun_prop) (by fun_prop)) hl).of_eq fun _ => by simp

theorem computablePred_forall_finite {ι : Type} [Finite ι] {r : ι → α → Prop} (hr : ∀ i, ComputablePred (r i)) :
    ComputablePred fun a => ∀ i, r i a := by
  classical
  have := Fintype.ofFinite ι
  suffices ∀ s : Finset ι, ComputablePred fun a => ∀ i ∈ s, r i a from
    (this Finset.univ).of_eq fun _ => by simp
  intro s
  induction s using Finset.induction_on with
  | empty => exact (pred_eq (const 0) (const 0)).of_eq fun _ => by simp
  | insert i s _ ih => exact (pred_and (hr i) ih).of_eq fun _ => by simp

theorem pred_nat_prime {f : α → ℕ} (hf : Computable f) : ComputablePred fun a => (f a).Prime :=
  (pred_and (computablePred_nat_le (const 2) hf) (pred_forall_mem_list (r := fun a m => m ∣ f a → m = 1)
    (pred_imp (pred_nat_dvd (by fun_prop) (by fun_prop)) (pred_eq (by fun_prop) (by fun_prop))) (computable_list_range4 hf))).of_eq
    fun _ => by simp [Nat.prime_def_lt]

end Pred

example (R : ℕ → List β) (hR : Computable R) (d : β) :
    Computable fun x : (ℕ × ℕ) × List β × (Fin 2 → Fin 2 → ℤ × ℤ) =>
      ((R (x.1.1 + 2)).map fun z => (z, x.2.1.getD x.1.2 d, (x.2.2 0 1).1 * 2),
        fun i j : Fin 2 => x.2.2 j i, [x.1.1, x.1.2.factorial]) := by
  fun_prop

end Computable2.tailComplementSum
