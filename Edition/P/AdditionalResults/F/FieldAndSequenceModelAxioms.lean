/- Reading edition
Encodes field laws, natural number casts and sequence recurrences as sentences to obtain
algebraically closed fields of characteristic zero and realization of finite sequence
prefixes.
-/

import P.AdditionalResults.F.FieldFormulaBoundPrinciples
import P.AdditionalResults.H.HornerRootsAndCharacteristicZero
set_option autoImplicit false
noncomputable section
namespace Complexes.FieldModelAxioms
open EffectiveCompactness
section
variable {Γ : List FieldModelSort} {a b c d : FieldModelSort}
def T (Γ : List FieldModelSort) (s : FieldModelSort) := {t : ∀ M : UniformBoundCertificate, Environment M Γ → M.T s // IsSortedTerm Γ s t}
def F (Γ : List FieldModelSort) := {φ : ∀ M : UniformBoundCertificate, Environment M Γ → Prop // IsFormula Γ φ}
def headVar : T (a :: Γ) a := ⟨_, .hd Γ a⟩
def secondVar2 : T (b :: a :: Γ) a := ⟨_, .weakenContext b (.hd Γ a)⟩
def thirdVar : T (c :: b :: a :: Γ) a := ⟨_, .weakenContext c (.weakenContext b (.hd Γ a))⟩
def constantSymbol (a : FieldModelSort) (x : sortCarrier a) : T Γ a := ⟨_, .constantSymbol Γ a x⟩
def apTerm (a b c : FieldModelSort) (f : sortCarrier a → sortCarrier b → sortCarrier c) (t : T Γ a) (u : T Γ b) : T Γ c := ⟨_, .ap f t.2 u.2⟩
def eq (t u : T Γ a) : F Γ := ⟨_, .eq t.2 u.2⟩
def F.notFormula (φ : F Γ) : F Γ := ⟨_, φ.2.not⟩
def F.conj2 (φ ψ : F Γ) : F Γ := ⟨_, φ.2.and ψ.2⟩
def all (a : FieldModelSort) (φ : F (a :: Γ)) : F Γ := ⟨_, φ.2.all⟩
def ad : T Γ .k → T Γ .k → T Γ .k := apTerm .k .k .k (· + ·)
def mulTerm : T Γ .k → T Γ .k → T Γ .k := apTerm .k .k .k (· * ·)
def negTerm (t : T Γ .k) : T Γ .k := apTerm .k .k .k (fun x _ => -x) t t
def invTerm (t : T Γ .k) : T Γ .k := apTerm .k .k .k (fun x _ => x⁻¹) t t
def zeroTerm : T Γ .k := constantSymbol .k (0 : ℂ)
def oneTerm : T Γ .k := constantSymbol .k (1 : ℂ)
def natZeroTerm : T Γ .n := constantSymbol .n (0 : ℕ)
def succTerm (t : T Γ .n) : T Γ .n := apTerm .n .n .n (fun a _ : ℕ => a + 1) t t
def natCastTerm (t : T Γ .n) : T Γ .k := apTerm .n .n .k (fun a _ : ℕ => (a : ℂ)) t t
def seqGet : T Γ .e → T Γ .n → T Γ .k := apTerm .e .n .k fun e i => e i
def seqCons : T Γ .k → T Γ .e → T Γ .e := apTerm .k .e .e fun (x : ℂ) (e : E) (n : ℕ) => (Nat.casesOn n x e : ℂ)
def hornerSequenceTerm : T Γ .e → T Γ .k → T Γ .e := apTerm .e .k .e fun (e : E) (x : ℂ) => hornerEval e x
end
def fieldAxioms : F [] := all .k (all .k (all .k ((eq (ad (ad thirdVar secondVar2) headVar) (ad thirdVar (ad secondVar2 headVar))).conj2 ((eq (ad zeroTerm headVar) headVar).conj2 ((eq (ad (negTerm headVar) headVar) zeroTerm).conj2
  ((eq (mulTerm (mulTerm thirdVar secondVar2) headVar) (mulTerm thirdVar (mulTerm secondVar2 headVar))).conj2 ((eq (mulTerm secondVar2 headVar) (mulTerm headVar secondVar2)).conj2 ((eq (mulTerm oneTerm headVar) headVar).conj2 (((eq headVar zeroTerm).notFormula.conj2 (eq (mulTerm headVar (invTerm headVar)) oneTerm).notFormula).notFormula.conj2
    ((eq (invTerm zeroTerm) zeroTerm).conj2 ((eq (mulTerm thirdVar (ad secondVar2 headVar)) (ad (mulTerm thirdVar secondVar2) (mulTerm thirdVar headVar))).conj2 (eq zeroTerm oneTerm).notFormula)))))))))))
def castAndSequenceAxioms : F [] := all .k (all .e (all .n ((eq (natCastTerm natZeroTerm) zeroTerm).conj2 (((eq (natCastTerm (succTerm headVar)) (ad (natCastTerm headVar) oneTerm)).conj2 (eq (natCastTerm (succTerm headVar)) zeroTerm).notFormula).conj2
  ((eq (seqGet (seqCons thirdVar secondVar2) natZeroTerm) thirdVar).conj2 ((eq (seqGet (seqCons thirdVar secondVar2) (succTerm headVar)) (seqGet secondVar2 headVar)).conj2 ((eq (seqGet (hornerSequenceTerm secondVar2 thirdVar) natZeroTerm) oneTerm).conj2
    ((eq (seqGet (hornerSequenceTerm secondVar2 thirdVar) (succTerm headVar)) (ad (mulTerm (seqGet (hornerSequenceTerm secondVar2 thirdVar) headVar) thirdVar) (seqGet secondVar2 headVar))).conj2 (all .k (eq (seqGet (hornerSequenceTerm thirdVar headVar) (succTerm secondVar2)) zeroTerm).notFormula).notFormula))))))))
theorem algClosedCharZeroModel_standard : AlgClosedCharZeroModel := by
  refine ⟨_, (fieldAxioms.conj2 castAndSequenceAxioms).2, ⟨fun x y z : ℂ => ⟨add_assoc x y z, zero_add z, neg_add_cancel z, mul_assoc x y z, mul_comm y z, one_mul z,
    fun h => h.2 (mul_inv_cancel₀ (a := z) h.1), inv_zero (G₀ := ℂ), mul_add x y z, zero_ne_one (α := ℂ)⟩, fun (x : ℂ) (e : E) (n : ℕ) => ⟨Nat.cast_zero (R := ℂ),
      ⟨Nat.cast_succ (R := ℂ) n, Nat.cast_ne_zero (R := ℂ).2 n.succ_ne_zero⟩, rfl, rfl, rfl, rfl, fun h => (exists_horner_root e n).elim h⟩⟩, fun M ⟨h1, h2⟩ => ?_⟩
  let o := M.constantSymbol (a := .k) (0 : ℂ)
  let e₀ := M.constantSymbol (a := .e) (0 : E)
  have pathValue : ∀ a, numeral M (a + 1) = M.ap (a := .n) (b := .n) (c := .n) (fun a _ : ℕ => a + 1) (numeral M a) (numeral M a) := fun a => Function.iterate_succ_apply' _ a _
  have co : ∀ (m : ℕ) (v : ℕ → M.T .k), ∃ e, ∀ i < m, readModelSequence M e i = v i := fun m => by
    induction m with
    | zero => exact fun _ => ⟨e₀, fun _ h => absurd h (Nat.not_lt_zero _)⟩
    | succ m ih =>
      intro v
      obtain ⟨e, he⟩ := ih fun i => v (i + 1)
      refine ⟨M.ap (a := .k) (b := .e) (c := .e) (fun (x : ℂ) (e : E) (n : ℕ) => (Nat.casesOn n x e : ℂ)) (v 0) e, fun i l => ?_⟩
      cases i with
      | zero => exact (h2 (v 0) e (numeral M 0)).2.2.1
      | succ i =>
        rw [readModelSequence, pathValue]
        exact Eq.trans (h2 (v 0) e (numeral M i)).2.2.2.1 (he i (Nat.lt_of_succ_lt_succ l))
  let K : Field (M.T .k) := @Field.ofMinimalAxioms _ ⟨M.ap (a := .k) (b := .k) (c := .k) (· + ·)⟩ ⟨M.ap (a := .k) (b := .k) (c := .k) (· * ·)⟩
    ⟨fun x => M.ap (a := .k) (b := .k) (c := .k) (fun x _ => -x) x x⟩ ⟨fun x => M.ap (a := .k) (b := .k) (c := .k) (fun x _ => x⁻¹) x x⟩ ⟨o⟩ ⟨M.constantSymbol (a := .k) (1 : ℂ)⟩
    (fun x y z => (h1 x y z).1) (fun x => (h1 o o x).2.1) (fun x => (h1 o o x).2.2.1) (fun x y z => (h1 x y z).2.2.2.1) (fun x y => (h1 o x y).2.2.2.2.1)
    (fun x => (h1 o o x).2.2.2.2.2.1) (fun x n => by_contra fun q => (h1 o o x).2.2.2.2.2.2.1 ⟨n, q⟩) (h1 o o o).2.2.2.2.2.2.2.1
    (fun x y z => (h1 x y z).2.2.2.2.2.2.2.2.1) ⟨_, _, (h1 o o o).2.2.2.2.2.2.2.2.2⟩
  refine ⟨⟨K, ⟨fun _ _ => rfl, fun _ _ => rfl, rfl⟩, isAlgClosed_of_horner_roots fun v n => ?_, charZero_of_cast_recurrence (fun n => M.ap (a := .n) (b := .n) (c := .k) (fun a _ : ℕ => (a : ℂ)) (numeral M n) (numeral M n))
    (h2 o e₀ (numeral M 0)).1 fun n => ?_⟩, fun v m => co m v⟩
  · obtain ⟨e, he⟩ := co (n + 1) v
    obtain ⟨x, hx⟩ := not_forall_not.1 (h2 o e (numeral M n)).2.2.2.2.2.2
    have : ∀ n, hornerEval (readModelSequence M e) x n = readModelSequence M (M.ap (a := .e) (b := .k) (c := .e) (fun (e : E) (x : ℂ) => hornerEval e x) e x) n := fun n => by
      induction n with
      | zero => exact Eq.symm (h2 x e (numeral M 0)).2.2.2.2.1
      | succ n ih =>
        rw [hornerEval, ih, readModelSequence.eq_1 M _ (n + 1), pathValue]
        exact Eq.symm (h2 x e (numeral M n)).2.2.2.2.2.1
    refine ⟨readModelSequence M e, x, he, ?_⟩
    rw [this, readModelSequence, pathValue]
    exact hx
  · simp only [pathValue]
    exact (h2 o e₀ (numeral M n)).2.1
end Complexes.FieldModelAxioms
