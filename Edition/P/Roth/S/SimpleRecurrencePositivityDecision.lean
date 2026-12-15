/- Reading edition
Constructs a primitive recursive test for nonnegativity through a finite index and derives
a decision procedure for simple recurrences from a computable cutoff.
-/

module
public import P.Roth.I.IntegerRecurrencePositivityDecision
import Mathlib.Computability.Partrec
import Mathlib.Computability.Primrec.List

@[expose] public section

namespace ArithmeticCore.Roth2.Subspace2

open Encodable

section Integers

variable {α : Type} [Primcodable α]

private theorem encode_ofNat2 (m : ℕ) : encode (Int.ofNat m) = 2 * m := rfl

private theorem encode_negSucc (m : ℕ) : encode (Int.negSucc m) = 2 * m + 1 := rfl

private theorem toNat_eq_encode_ite (z : ℤ) :
    z.toNat = if encode z % 2 = 0 then encode z / 2 else 0 := by
  rcases z with m | m
  · change m = if 2 * m % 2 = 0 then 2 * m / 2 else 0
    split_ifs <;> omega
  · change 0 = if (2 * m + 1) % 2 = 0 then (2 * m + 1) / 2 else 0
    split_ifs <;> omega

private theorem natAbs_eq_encode_succ_div_two (z : ℤ) : z.natAbs = (encode z + 1) / 2 := by
  rcases z with m | m
  · change m = (2 * m + 1) / 2
    omega
  · change m + 1 = (2 * m + 1 + 1) / 2
    omega

private theorem encode_natCast_sub (a b : ℕ) :
    encode ((a : ℤ) - b) = if b ≤ a then 2 * (a - b) else 2 * (b - a) - 1 := by
  split_ifs with h
  · have e : (a : ℤ) - b = Int.ofNat (a - b) := by rw [Int.ofNat_eq_natCast]; omega
    rw [e, encode_ofNat2]
  · have e : (a : ℤ) - b = Int.negSucc (b - a - 1) := by rw [Int.negSucc_eq]; omega
    rw [e, encode_negSucc]
    omega

private theorem primrec_toNat {f : α → ℤ} (hf : Primrec f) : Primrec fun a => (f a).toNat :=
  ((Primrec.ite (Primrec.eq.comp (Primrec.nat_mod.comp Primrec.id (Primrec.const 2))
      (Primrec.const 0)) (Primrec.nat_div.comp Primrec.id (Primrec.const 2))
      (Primrec.const 0)).comp (Primrec.encode.comp hf)).of_eq fun a =>
    (toNat_eq_encode_ite (f a)).symm

private theorem primrec_natAbs {f : α → ℤ} (hf : Primrec f) : Primrec fun a => (f a).natAbs :=
  ((Primrec.nat_div.comp (Primrec.succ.comp Primrec.id) (Primrec.const 2)).comp
      (Primrec.encode.comp hf)).of_eq fun a => (natAbs_eq_encode_succ_div_two (f a)).symm

private theorem primrec_natCast_sub {f g : α → ℕ} (hf : Primrec f) (hg : Primrec g) :
    Primrec fun a => (f a : ℤ) - g a :=
  Primrec.encode_iff.1 ((Primrec.ite (Primrec.nat_le.comp hg hf)
    (Primrec.nat_mul.comp (Primrec.const 2) (Primrec.nat_sub.comp hf hg))
    (Primrec.nat_sub.comp (Primrec.nat_mul.comp (Primrec.const 2) (Primrec.nat_sub.comp hg hf))
      (Primrec.const 1))).of_eq fun _ => (encode_natCast_sub _ _).symm)

private theorem eq_toNat_sub_natAbs_sub_toNat (z : ℤ) : z = (z.toNat : ℤ) - ((z.natAbs - z.toNat : ℕ) : ℤ) := by
  omega

private theorem primrec_int_add {f g : α → ℤ} (hf : Primrec f) (hg : Primrec g) :
    Primrec fun a => f a + g a := by
  refine (primrec_natCast_sub
    (Primrec.nat_add.comp (primrec_toNat hf) (primrec_toNat hg))
    (Primrec.nat_add.comp (Primrec.nat_sub.comp (primrec_natAbs hf) (primrec_toNat hf))
      (Primrec.nat_sub.comp (primrec_natAbs hg) (primrec_toNat hg)))).of_eq fun a => ?_
  conv_rhs => rw [eq_toNat_sub_natAbs_sub_toNat (f a), eq_toNat_sub_natAbs_sub_toNat (g a)]
  push_cast
  ring

private theorem primrec_int_mul {f g : α → ℤ} (hf : Primrec f) (hg : Primrec g) :
    Primrec fun a => f a * g a := by
  have hpf := primrec_toNat hf
  have hpg := primrec_toNat hg
  have hNfSub := Primrec.nat_sub.comp (primrec_natAbs hf) hpf
  have hng := Primrec.nat_sub.comp (primrec_natAbs hg) hpg
  refine (primrec_natCast_sub
    (Primrec.nat_add.comp (Primrec.nat_mul.comp hpf hpg) (Primrec.nat_mul.comp hNfSub hng))
    (Primrec.nat_add.comp (Primrec.nat_mul.comp hpf hng) (Primrec.nat_mul.comp hNfSub hpg))).of_eq
    fun a => ?_
  conv_rhs => rw [eq_toNat_sub_natAbs_sub_toNat (f a), eq_toNat_sub_natAbs_sub_toNat (g a)]
  push_cast
  ring

private theorem primrec_decide_int_nonneg {f : α → ℤ} (hf : Primrec f) :
    Primrec fun a => decide (0 ≤ f a) :=
  (Primrec.eq.decide.comp (primrec_natAbs hf) (primrec_toNat hf)).of_eq fun a =>
    decide_eq_decide.mpr (by constructor <;> intro h <;> omega)

end Integers

section Lists

private theorem primrec_int_list_sum : Primrec (List.sum : List ℤ → ℤ) :=
  (Primrec.list_foldr Primrec.id (Primrec.const 0)
    (primrec_int_add (Primrec.fst.comp Primrec.snd) (Primrec.snd.comp Primrec.snd)).to₂).of_eq
    fun l => by induction l <;> simp_all

private theorem sum_zip_with_mul_eq_sum_range_getI (a w : List ℤ) : (List.zipWith (· * ·) a w).sum =
    ((List.range a.length).map fun i => a.getI i * w.getI i).sum := by
  induction a generalizing w with
  | nil => simp
  | cons x a ih =>
    cases w with
    | nil => simp [List.range_succ_eq_map, Function.comp_def]
    | cons y w => simp [List.range_succ_eq_map, ih w, Function.comp_def]

private theorem primrec_sum_zip_with_mul :
    Primrec fun y : List ℤ × List ℤ => (List.zipWith (· * ·) y.1 y.2).sum :=
  (primrec_int_list_sum.comp (Primrec.list_map
    (Primrec.list_range.comp (Primrec.list_length.comp Primrec.fst))
    (primrec_int_mul (Primrec.list_getI.comp (Primrec.fst.comp Primrec.fst) Primrec.snd)
      (Primrec.list_getI.comp (Primrec.snd.comp Primrec.fst) Primrec.snd)).to₂)).of_eq
    fun y => (sum_zip_with_mul_eq_sum_range_getI y.1 y.2).symm

private theorem primrec_recurrence_step :
    Primrec fun y : List ℤ × List ℤ => forwardDotRecurrenceStep y.1 y.2 :=
  (Primrec.list_append.comp (Primrec.list_tail.comp Primrec.snd)
    (Primrec.list_cons.comp primrec_sum_zip_with_mul (Primrec.const []))).of_eq fun _ => rfl

private theorem headI_eq_headD_zero (l : List ℤ) : l.headI = l.headD 0 := by
  cases l <;> rfl

private theorem primrec_list_recurrence :
    Primrec fun x : (List ℤ × List ℤ) × ℕ => forwardListRecurrenceTerm x.1.1 x.1.2 x.2 :=
  (Primrec.list_headI.comp (Primrec.nat_iterate Primrec.snd (Primrec.snd.comp Primrec.fst)
    (primrec_recurrence_step.comp
      ((Primrec.fst.comp (Primrec.fst.comp Primrec.fst)).pair Primrec.snd)).to₂)).of_eq
    fun _ => headI_eq_headD_zero _

private theorem primrec_recurrence_input_max_abs :
    Primrec fun p : List ℤ × List ℤ => recurrenceInputMaxAbs p.1 p.2 :=
  (Primrec.list_foldr (Primrec.list_map (Primrec.list_append.comp Primrec.fst Primrec.snd)
    (primrec_natAbs Primrec.snd).to₂) (Primrec.const 0)
    (Primrec.nat_max.comp (Primrec.fst.comp Primrec.snd) (Primrec.snd.comp Primrec.snd)).to₂).of_eq
    fun _ => rfl

private def nonnegativeThrough (p : List ℤ × List ℤ) (n : ℕ) : Bool :=
  (List.range (n + 1)).foldr (fun m b => decide (0 ≤ forwardListRecurrenceTerm p.1 p.2 m) && b) true

private theorem primrec_nonnegative_through :
    Primrec fun x : (List ℤ × List ℤ) × ℕ => nonnegativeThrough x.1 x.2 :=
  (Primrec.list_foldr (Primrec.list_range.comp (Primrec.succ.comp Primrec.snd)) (Primrec.const true)
    (Primrec.and.comp (primrec_decide_int_nonneg (primrec_list_recurrence.comp
      ((Primrec.fst.comp Primrec.fst).pair (Primrec.fst.comp Primrec.snd))))
      (Primrec.snd.comp Primrec.snd)).to₂).of_eq fun _ => rfl

private theorem nonnegative_through_iff (p : List ℤ × List ℤ) (n : ℕ) :
    nonnegativeThrough p n = true ↔ ∀ m ≤ n, 0 ≤ forwardListRecurrenceTerm p.1 p.2 m := by
  have key : ∀ l : List ℕ, l.foldr (fun m b => decide (0 ≤ forwardListRecurrenceTerm p.1 p.2 m) && b) true =
      true ↔ ∀ m ∈ l, 0 ≤ forwardListRecurrenceTerm p.1 p.2 m := by
    intro l
    induction l <;> simp_all
  rw [nonnegativeThrough, key]
  simp [List.mem_range]

end Lists

section Window

variable (a init : List ℤ)

private theorem length_iterate_recurrence_step (hk : 0 < init.length) (m : ℕ) :
    ((forwardDotRecurrenceStep a)^[m] init).length = init.length := by
  induction m with
  | zero => rfl
  | succ m ih =>
    rw [Function.iterate_succ_apply', forwardDotRecurrenceStep, List.length_append, List.length_tail, ih,
      List.length_singleton]
    omega

private theorem getI_iterate_recurrence_step (hk : 0 < init.length) :
    ∀ i m, i < init.length →
      ((forwardDotRecurrenceStep a)^[m] init).getI i = forwardListRecurrenceTerm a init (m + i) := by
  intro i
  induction i with
  | zero =>
    intro m _
    rw [add_zero, forwardListRecurrenceTerm, ← headI_eq_headD_zero]
    cases (forwardDotRecurrenceStep a)^[m] init <;> rfl
  | succ i ih =>
    intro m hi
    have hlen := length_iterate_recurrence_step a init hk m
    rw [show m + (i + 1) = m + 1 + i by omega, ← ih (m + 1) (by omega),
      Function.iterate_succ_apply', forwardDotRecurrenceStep]
    generalize (forwardDotRecurrenceStep a)^[m] init = w at hlen ⊢
    cases w with
    | nil => simp at hlen; omega
    | cons x w =>
      simp only [List.length_cons] at hlen
      rw [List.tail_cons, List.getI_cons_succ, List.getI_append _ _ _ (by omega)]

private theorem getI_append_singleton_length (d : ℤ) :
    ∀ l : List ℤ, (l ++ [d]).getI l.length = d := by
  intro l
  induction l <;> simp_all

private theorem sum_map_range_eq_finset_sum (g : ℕ → ℤ) (n : ℕ) :
    ((List.range n).map g).sum = ∑ i ∈ Finset.range n, g i := by
  induction n with
  | zero => simp
  | succ n ih => simp [List.range_succ, Finset.sum_range_succ, ih]

private theorem is_linear_recurrence_list_recurrence (hlen : init.length = a.length) (hk : 0 < a.length) :
    IsLinearRecurrence2 (fun i : Fin a.length => a.get i) (forwardListRecurrenceTerm a init) := by
  intro m
  have hk' : 0 < init.length := hlen ▸ hk
  have hw := length_iterate_recurrence_step a init hk' m
  rw [show m + a.length = m + 1 + (init.length - 1) by omega,
    ← getI_iterate_recurrence_step a init hk' _ _ (by omega), Function.iterate_succ_apply',
    forwardDotRecurrenceStep]
  have ht : ((forwardDotRecurrenceStep a)^[m] init).tail.length = init.length - 1 := by
    rw [List.length_tail, hw]
  rw [← ht, getI_append_singleton_length, sum_zip_with_mul_eq_sum_range_getI, sum_map_range_eq_finset_sum, ← Fin.sum_univ_eq_sum_range]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [List.getI_eq_getElem _ i.2, getI_iterate_recurrence_step a init hk' _ _ (by omega)]
  rfl

private theorem list_recurrence_nil_nil (m : ℕ) : forwardListRecurrenceTerm [] [] m = 0 := by
  have key : ∀ m, (forwardDotRecurrenceStep [])^[m] [] = [] ∨ (forwardDotRecurrenceStep [])^[m] [] = [0] := by
    intro m
    induction m with
    | zero => exact Or.inl rfl
    | succ m ih =>
      rw [Function.iterate_succ_apply']
      rcases ih with h | h <;> simp [h, forwardDotRecurrenceStep]
  rcases key m with h | h <;> simp [forwardListRecurrenceTerm, h]

private theorem abs_le_recurrence_input_max_abs {z : ℤ} (hz : z ∈ a ++ init) :
    |z| ≤ (recurrenceInputMaxAbs a init : ℤ) := by
  have key : ∀ l : List ℕ, ∀ x ∈ l, x ≤ l.foldr max 0 := by
    intro l
    induction l with
    | nil => simp
    | cons y l ih =>
      intro x hx
      rw [List.foldr_cons]
      rcases List.mem_cons.1 hx with rfl | hx
      · exact le_max_left _ _
      · exact le_max_of_le_right (ih x hx)
  rw [Int.abs_eq_natAbs]
  exact_mod_cast key _ _ (List.mem_map_of_mem hz)

private theorem simple_recurrence_of_simple_list (hs : SimpleRecurrenceListInput a init) :
    IsSimpleRecurrence2 a.length (recurrenceInputMaxAbs a init) (fun i : Fin a.length => a.get i)
      (forwardListRecurrenceTerm a init) := by
  refine ⟨?_, hs.2.1, hs.2.2, fun i => ?_, fun i hi => ?_⟩
  · rcases Nat.eq_zero_or_pos a.length with h | h
    · have ha : a = [] := List.length_eq_zero_iff.1 h
      have hi : init = [] := List.length_eq_zero_iff.1 (hs.1.trans h)
      subst ha hi
      intro m
      simp [list_recurrence_nil_nil]
    · exact is_linear_recurrence_list_recurrence a init hs.1 h
  · exact abs_le_recurrence_input_max_abs a init (List.mem_append_left _ (List.get_mem a i))
  · have hk : 0 < init.length := by have := hs.1; omega
    have hi' : i < init.length := by have := hs.1; omega
    have e := getI_iterate_recurrence_step                a init hk i 0 hi'
    rw [Function.iterate_zero_apply, zero_add, List.getI_eq_getElem _ hi'] at e
    rw [← e]
    exact abs_le_recurrence_input_max_abs a init             (List.mem_append_right _ (List.getElem_mem hi'))

end Window

theorem decidable_positivity_of_cutoff : positivityDecisionFromFiniteBound := by
  intro N hN hfin
  refine ⟨fun p => nonnegativeThrough p (N p.1.length (recurrenceInputMaxAbs p.1 p.2)), ?_, ?_⟩
  · have hP : Computable₂ nonnegativeThrough := primrec_nonnegative_through.to_comp
    have hc : Computable fun p : List ℤ × List ℤ => N p.1.length (recurrenceInputMaxAbs p.1 p.2) :=
      hN.comp (Computable.list_length.comp Computable.fst) primrec_recurrence_input_max_abs.to_comp
    exact hP.comp Computable.id hc
  · intro a init hs
    rw [nonnegative_through_iff]
    exact ⟨fun h => hfin _ _ _ _ (simple_recurrence_of_simple_list a init hs) h,
      fun h m _ => h m⟩

end ArithmeticCore.Roth2.Subspace2
