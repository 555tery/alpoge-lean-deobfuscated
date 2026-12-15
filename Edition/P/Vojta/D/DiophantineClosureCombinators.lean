/- Reading edition
Builds closure lemmas for Diophantine and decidable relations over complex sequences,
covering congruence, reindexing, interleaving, prepending, constants, inverses, bounded
quantifiers, and computable enumeration of search procedures.
-/

import P.Vojta.H.HeightGapIntegralityCertificates
noncomputable section
namespace ArithmeticCore.Vojta.SlotIndexDiophantine
open MvPolynomial V.SchemeSetting2 SearchHeights2 Encodable
open scoped Classical

variable {α β : Type} [Primcodable α] [Primcodable β]

theorem diophantine_congr2 {R S : α → (ℕ → ℂ) → Prop} (h : IsDiophantineRel R) (e : ∀ a x, S a x ↔ R a x) : IsDiophantineRel S := by
  obtain ⟨E, hE, h⟩ := h
  exact ⟨E, hE, fun a x => (e a x).trans (h a x)⟩

theorem definable_predicate_congr {R S : α → (ℕ → ℂ) → Prop} (h : IsDecidableDiophantine R) (e : ∀ a x, S a x ↔ R a x) :
    IsDecidableDiophantine S :=
  ⟨diophantine_congr2 h.1 e, diophantine_congr2 h.2 fun a x => not_congr (e a x)⟩

theorem interp_tree_congr2 {φ ψ : α → (ℕ → ℂ) → ℂ} (h : HasDefinableGraph φ) (e : ∀ a x, ψ a x = φ a x) : HasDefinableGraph ψ := by
  have : ψ = φ := funext fun a => funext fun x => e a x
  rw [this]
  exact h

theorem decidable_of_diophantine (C : Vojta.DefinableClosedUnderNot) {R : α → (ℕ → ℂ) → Prop} (h : IsDiophantineRel R) : IsDecidableDiophantine R :=
  ⟨h, C α R h⟩

theorem diophantine_comp_reindex (T : AuxiliaryInputs) {R : β → (ℕ → ℂ) → Prop} {S : α → (ℕ → ℂ) → Prop} (h : IsDiophantineRel R) {f : α → β}
    {v : α × ℕ → ℕ} (hf : Computable f) (hWitness : Computable v)
    (e : ∀ a x, S a x ↔ R (f a) fun i => x (v (a, i))) : IsDiophantineRel S :=
  diophantine_congr2 (T.exElim.comp h hf hWitness) e

@[simp] theorem mix_rows_even4 (x y : ℕ → ℂ) (i : ℕ) : interleave6 x y (2 * i) = x i := by
  simp [interleave6]

@[simp] theorem mix_rows_odd3 (x y : ℕ → ℂ) (i : ℕ) : interleave6 x y (2 * i + 1) = y i := by
  have : (2 * i + 1) / 2 = i := by omega
  simp [interleave6, this, Nat.add_mod]

@[simp] theorem mixRows_zero (x y : ℕ → ℂ) : interleave6 x y 0 = x 0 := mix_rows_even4 x y 0

@[simp] theorem mix_rows_one3 (x y : ℕ → ℂ) : interleave6 x y 1 = y 0 := mix_rows_odd3 x y 0

theorem mix_rows_even_odd (w : ℕ → ℂ) : interleave6 (fun i => w (2 * i)) (fun i => w (2 * i + 1)) = w := by
  funext i
  rcases Nat.even_or_odd' i with ⟨k, rfl | rfl⟩ <;> simp

theorem exists_scalar_iff_exists_seq {P : ℂ → Prop} : (∃ τ, P τ) ↔ ∃ y : ℕ → ℂ, P (y 0) :=
  ⟨fun ⟨τ, h⟩ => ⟨fun _ => τ, h⟩, fun ⟨y, h⟩ => ⟨y 0, h⟩⟩

theorem diophantine_exists_interleave (T : AuxiliaryInputs) {R : α → (ℕ → ℂ) → Prop} (h : IsDiophantineRel R) :
    IsDiophantineRel fun a x => ∃ y, R a (interleave6 x y) :=
  T.exElim.ex (R := fun a x y => R a (interleave6 x y)) (diophantine_congr2 h fun a z => by rw [mix_rows_even_odd])

theorem diophantine_searchVal : IsDiophantineRel fun (E : List SearchProcedure2) x => HasAuxiliarySolution E x := ⟨id, Computable.id, fun _ _ => Iff.rfl⟩

theorem interp_tree_zero (T : AuxiliaryInputs) : HasDefinableGraph fun (_ : α) (_ : ℕ → ℂ) => (0 : ℂ) :=
  interp_tree_congr2 (T.term.int (f := fun _ => (0 : ℤ)) (Computable.const 0)) fun _ _ => by simp

theorem term_one (T : AuxiliaryInputs) : HasDefinableGraph fun (_ : α) (_ : ℕ → ℂ) => (1 : ℂ) :=
  interp_tree_congr2 (T.term.int (f := fun _ => (1 : ℤ)) (Computable.const 1)) fun _ _ => by simp

theorem term_natCast (T : AuxiliaryInputs) {n : α → ℕ} (hn : Computable n) : HasDefinableGraph fun a (_ : ℕ → ℂ) => (n a : ℂ) :=
  interp_tree_congr2 (T.term.sum (β := ℕ) (φ := fun _ _ => (1 : ℂ)) (l := fun a => List.range (n a)) (term_one T)
    (Primrec.list_range.to_comp.comp hn)) fun a _ => by simp

theorem term_inv (T : AuxiliaryInputs) {φ : α → (ℕ → ℂ) → ℂ} (h : HasDefinableGraph φ) : HasDefinableGraph fun a x => (φ a x)⁻¹ :=
  interp_tree_congr2 (T.term.div (term_one T) h) fun _ _ => by simp

theorem decidable_eq_zero2 (T : AuxiliaryInputs) {φ : α → (ℕ → ℂ) → ℂ} (h : HasDefinableGraph φ) : IsDecidableDiophantine fun a x => φ a x = 0 :=
  T.term.eq h (interp_tree_zero T)

theorem decidable_ne (T : AuxiliaryInputs) {φ ψ : α → (ℕ → ℂ) → ℂ} (h : HasDefinableGraph φ) (h' : HasDefinableGraph ψ) :
    IsDecidableDiophantine fun a x => φ a x ≠ ψ a x :=
  T.term.not (T.term.eq h h')

theorem definable_forall_le (T : AuxiliaryInputs) {R : α × ℕ → (ℕ → ℂ) → Prop} {n : α → ℕ} (h : IsDecidableDiophantine R) (hn : Computable n) :
    IsDecidableDiophantine fun a x => ∀ i ≤ n a, R (a, i) x :=
  definable_predicate_congr (T.term.below h (Computable.succ.comp hn)).1 fun a x => by
    simp only [Nat.lt_succ_iff]

@[simp] theorem prepend_zero2 {R : Type} (a : R) (x : ℕ → R) : prepend a x 0 = a := rfl

@[simp] theorem prepend_succ2 {R : Type} (a : R) (x : ℕ → R) (i : ℕ) : prepend a x (i + 1) = x i := rfl

theorem prepend_eq_ite {R : Type} (a : R) (x : ℕ → R) (k : ℕ) : prepend a x k = if k = 0 then a else x (k - 1) := by
  cases k <;> simp [prepend]

theorem primrec_eq_zero : PrimrecPred fun k : ℕ => k = 0 := Primrec.eq.comp Primrec.id (Primrec.const 0)

theorem term_prepend_one (T : AuxiliaryInputs) : HasDefinableGraph fun (k : ℕ) x => prepend 1 x k :=
  interp_tree_congr2 (T.term.ite primrec_eq_zero.computablePred (term_one T)
    (T.term.var (Primrec.nat_sub.comp Primrec.id (Primrec.const 1)).to_comp)) fun k x => prepend_eq_ite 1 x k

theorem term_cutOut (T : AuxiliaryInputs) : HasDefinableGraph fun (p : ℕ × ℕ) x => Vojta.truncateCoordinates p.1 x p.2 :=
  interp_tree_congr2 (T.term.ite (b := fun p : ℕ × ℕ => p.2 < 2 * p.1)
    (Primrec.nat_lt.comp Primrec.snd (Primrec.nat_mul.comp (Primrec.const 2) Primrec.fst)).computablePred
    (T.term.var Computable.snd) (interp_tree_zero T)) fun _ _ => rfl

theorem term_prepend_cutOut (T : AuxiliaryInputs) : HasDefinableGraph fun (p : ℕ × ℕ) x => prepend 1 (Vojta.truncateCoordinates p.1 x) p.2 :=
  interp_tree_congr2 (T.term.ite (b := fun p : ℕ × ℕ => p.2 = 0) (primrec_eq_zero.comp Primrec.snd).computablePred
    (term_one T) (T.term.comp (term_cutOut T) (f := fun p : ℕ × ℕ => (p.1, p.2 - 1))
      (v := fun q : (ℕ × ℕ) × ℕ => q.2)
      (Primrec.pair Primrec.fst (Primrec.nat_sub.comp Primrec.snd (Primrec.const 1))).to_comp Computable.snd))
    fun p _ => prepend_eq_ite 1 _ p.2

def searchProceduresUpTo (N : ℕ) : List SearchProcedure2 := (List.range (N + 1)).filterMap (decode₂ SearchProcedure2)

theorem mem_permIndex_iff {N : ℕ} {q : SearchProcedure2} : q ∈ searchProceduresUpTo N ↔ encode q ≤ N := by
  rw [searchProceduresUpTo, List.mem_filterMap]
  constructor
  · rintro ⟨i, hi, h⟩
    rw [← Option.mem_def, mem_decode₂] at h
    rw [h]
    exact Nat.lt_succ_iff.1 (List.mem_range.1 hi)
  · intro h
    exact ⟨encode q, List.mem_range.2 (Nat.lt_succ_of_le h), Option.mem_def.1 (mem_decode₂.2 rfl)⟩

theorem computable_permIndex : Computable searchProceduresUpTo :=
  (Primrec.listFilterMap (Primrec.list_range.comp Primrec.succ) (Primrec.decode₂.comp Primrec.snd).to₂).to_comp

theorem decidable_growthParameters (T : AuxiliaryInputs) {N : α → ℕ} (hN : Computable N) {y : α → (ℕ → ℂ) → ℂ}
    {z : α × ℕ → (ℕ → ℂ) → ℂ} (hy : HasDefinableGraph y) (hz : HasDefinableGraph z) :
    IsDecidableDiophantine fun a x => Vojta.ApproximationCondition (N a) (y a x) fun u => z (a, u) x := by
  have hy' : HasDefinableGraph fun (b : (α × ℕ) × SearchProcedure2) x => y b.1.1 x :=
    T.term.comp hy (f := fun b : (α × ℕ) × SearchProcedure2 => b.1.1) (v := fun p : ((α × ℕ) × SearchProcedure2) × ℕ => p.2)
      (Computable.fst.comp Computable.fst) Computable.snd
  have hl : HasDefinableGraph fun (b : (α × ℕ) × SearchProcedure2) x => ((b.1.2 + 1 : ℕ) : ℂ) * y b.1.1 x :=
    T.term.mul (term_natCast T (n := fun b : (α × ℕ) × SearchProcedure2 => b.1.2 + 1)
      (Computable.succ.comp (Computable.snd.comp Computable.fst))) hy'
  have hz' : HasDefinableGraph fun (q : ((α × ℕ) × SearchProcedure2) × ℕ) x => z (q.1.1.1, q.2) x :=
    T.term.comp hz (f := fun q : ((α × ℕ) × SearchProcedure2) × ℕ => (q.1.1.1, q.2))
      (v := fun p : (((α × ℕ) × SearchProcedure2) × ℕ) × ℕ => p.2)
      (Computable.pair (Computable.fst.comp (Computable.fst.comp Computable.fst)) Computable.snd) Computable.snd
  have hc : HasDefinableGraph fun (q : ((α × ℕ) × SearchProcedure2) × ℕ) x => prepend (y q.1.1.1 x)⁻¹ (fun u => z (q.1.1.1, u) x) q.2 :=
    T.term.cons (φ := fun (b : (α × ℕ) × SearchProcedure2) x => (y b.1.1 x)⁻¹)
      (ψ := fun (q : ((α × ℕ) × SearchProcedure2) × ℕ) x => z (q.1.1.1, q.2) x) (term_inv T hy') hz'
  have hr : HasDefinableGraph fun (b : (α × ℕ) × SearchProcedure2) x => b.2.val (prepend (y b.1.1 x)⁻¹ fun u => z (b.1.1, u) x) :=
    T.term.val (c := fun b : (α × ℕ) × SearchProcedure2 => b.2) Computable.snd hc
  have hq := (T.term.preimage3 (l := fun a' : α × ℕ => searchProceduresUpTo (N a'.1)) (T.term.eq hl hr)
    (computable_permIndex.comp (hN.comp Computable.fst))).2
  have hm := (T.term.below hq (n := fun a => N a + 1) (Computable.succ.comp hN)).2
  refine definable_predicate_congr hm fun a x => ?_
  simp only [Vojta.ApproximationCondition, Nat.lt_succ_iff, mem_permIndex_iff]

end ArithmeticCore.Vojta.SlotIndexDiophantine
