/- Reading edition
Shows Diophantine relations are closed under existentially quantifying a prepended scalar,
and uses this with an assumed trichotomy to prove a value-separation property of search
procedures is Diophantine.
-/

import P.Vojta.C.ComplexDefinabilityInterfaceStatements

noncomputable section

namespace ArithmeticCore.Vojta.ParameterWitnessOfInputs

open V.SchemeSetting2 SearchHeights2 Encodable

variable {α : Type} [Primcodable α]

theorem definability_congr2 {R S : α → (ℕ → ℂ) → Prop} (h : IsDiophantineRel R) (e : ∀ a x, S a x ↔ R a x) :
    IsDiophantineRel S := by
  obtain ⟨E, hE, h⟩ := h
  exact ⟨E, hE, fun a x => (e a x).trans (h a x)⟩

theorem definable_predicate_congr2 {R S : α → (ℕ → ℂ) → Prop} (h : IsDecidableDiophantine R) (e : ∀ a x, S a x ↔ R a x) :
    IsDecidableDiophantine S :=
  ⟨definability_congr2 h.1 e, definability_congr2 h.2 fun a x => not_congr (e a x)⟩

theorem definable_zero_locus2 (T : AuxiliaryInputs) {φ : α → (ℕ → ℂ) → ℂ} (h : HasDefinableGraph φ) :
    IsDecidableDiophantine fun a x => φ a x = 0 :=
  definable_predicate_congr2 (T.term.eq h (T.term.int (f := fun _ : α => (0 : ℤ)) (Computable.const 0)))
    fun a x => by simp

theorem interp_tree_val_of_computable (T : AuxiliaryInputs) {c : α → SearchProcedure2} (hc : Computable c) :
    HasDefinableGraph fun a x => (c a).val x :=
  T.term.val (φ := fun p x => x p.2) hc (T.term.var Computable.snd)

theorem interp_tree_val_tail_of_computable (T : AuxiliaryInputs) {c : α → SearchProcedure2} (hc : Computable c) :
    HasDefinableGraph fun a (z : ℕ → ℂ) => (c a).val fun i => z (i + 1) :=
  T.term.val (φ := fun p z => z (p.2 + 1)) hc (T.term.var (Computable.succ.comp Computable.snd))

theorem prepend_head_tail (z : ℕ → ℂ) : prepend (z 0) (fun i => z (i + 1)) = z := funext fun i => by cases i <;> rfl

theorem diophantine_exists_prepend (T : AuxiliaryInputs) {B : α → (ℕ → ℂ) → Prop} (h : IsDiophantineRel B) :
    IsDiophantineRel fun a x => ∃ t, B a (prepend t x) := by
  have hWitness : Computable fun q : α × ℕ => if q.2 = 0 then 1 else 2 * (q.2 - 1) :=
    (Primrec.ite (PrimrecRel.comp Primrec.eq Primrec.snd (Primrec.const 0)) (Primrec.const 1)
      (Primrec.nat_mul.comp (Primrec.const 2) (Primrec.nat_sub.comp Primrec.snd (Primrec.const 1)))).to_comp
  have h1 := T.exElim.comp h Computable.id hWitness
  have h2 : IsDiophantineRel fun a (z : ℕ → ℂ) => B a (prepend (z (2 * 0 + 1)) fun i => z (2 * i)) := by
    refine definability_congr2 h1 fun a z => ?_
    have e : (prepend (z (2 * 0 + 1)) fun i => z (2 * i)) = fun i => z (if i = 0 then 1 else 2 * (i - 1)) := by
      funext i
      cases i with
      | zero => show z (2 * 0 + 1) = _; simp
      | succ n => show z (2 * n) = _; simp
    rw [e]
    exact Iff.rfl
  exact definability_congr2 (T.exElim.ex (R := fun a x y => B a (prepend (y 0) x)) h2) fun a x =>
    ⟨fun ⟨t, ht⟩ => ⟨fun _ => t, ht⟩, fun ⟨y, hy⟩ => ⟨y 0, hy⟩⟩

@[reducible] def separatesValues (b : List SearchProcedure2 × SearchProcedure2) (x : ℕ → ℂ) : Prop :=
  (∃ t, b.2.val (prepend t x) ≠ 0) ∧ ((∀ t, HasAuxiliarySolution b.1 (prepend t x) → b.2.val (prepend t x) = 0) ∨
    ∀ t, ¬HasAuxiliarySolution b.1 (prepend t x) → b.2.val (prepend t x) = 0)

theorem diophantine_separatesValues (T : AuxiliaryInputs) (hC : DefinableClosedUnderNot) :
    IsDiophantineRel fun (b : List SearchProcedure2 × SearchProcedure2) x => separatesValues b x := by
  have hFormula : IsDiophantineRel fun (b : List SearchProcedure2 × SearchProcedure2) (u : ℕ → ℂ) => HasAuxiliarySolution b.1 u :=
    ⟨fun b => b.1, Computable.fst, fun _ _ => Iff.rfl⟩
  have hNonzero : IsDiophantineRel fun (b : List SearchProcedure2 × SearchProcedure2) (u : ℕ → ℂ) => ¬b.2.val u = 0 :=
    (definable_zero_locus2 T (interp_tree_val_of_computable T Computable.snd)).2
  have d1 := diophantine_exists_prepend T hNonzero
  have d2 := hC _ _ (diophantine_exists_prepend T (T.exElim.and hFormula hNonzero))
  have d3 := hC _ _ (diophantine_exists_prepend T (T.exElim.and (hC _ _ hFormula) hNonzero))
  refine definability_congr2 (T.exElim.and d1 (T.exElim.or d2 d3)) fun b x => ?_
  simp only [separatesValues, ne_eq, not_exists, not_and, not_not]

end ArithmeticCore.Vojta.ParameterWitnessOfInputs
