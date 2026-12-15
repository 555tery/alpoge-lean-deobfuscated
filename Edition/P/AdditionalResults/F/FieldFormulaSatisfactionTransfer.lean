/- Reading edition
Uses finite dependence on sequence coordinates and induction on formulas to transfer
satisfaction from interpreted relations to compatible field structures.
-/

import P.AdditionalResults.F.FieldFormulaBoundPrinciples
set_option autoImplicit false

noncomputable section
namespace Complexes.FieldFormulaTransfer
open EffectiveCompactness
theorem primrec_two_mul_fst : Primrec₂ fun a _ : ℕ => 2 * a := (Primrec.nat_double.comp Primrec.fst).to₂
theorem primrec_two_mul_add_one_fst : Primrec₂ fun a _ : ℕ => 2 * a + 1 := (Primrec.nat_double_succ.comp Primrec.fst).to₂
theorem primrec_unpair_snd_fst : Primrec₂ fun a _ : ℕ => a.unpair.2 := (Primrec.snd.comp (Primrec.unpair.comp Primrec.fst)).to₂
theorem primrec_pair_unpair_fst : Primrec₂ fun a i : ℕ => Nat.pair a.unpair.1 i := (Primrec₂.natPair.comp (Primrec.fst.comp (Primrec.unpair.comp Primrec.fst)) Primrec.snd).to₂
theorem primrec_comp_fst {f : ℕ → ℕ} (h : Primrec f) : Primrec₂ fun a _ : ℕ => f a := (h.comp Primrec.fst).to₂

section
variable {σ : Type} {L : σ → Type} {Γ : List σ} {φ ψ : ∀ M : Interpretation L, Environment M Γ → Prop} {s s' s'' : σ}
theorem isFormula_of_iff (h : IsFormula Γ φ) (e : ∀ M x, φ M x ↔ ψ M x) : IsFormula Γ ψ := (funext fun M => funext fun x => propext (e M x) : φ = ψ) ▸ h
theorem isFormula_imp2 (h : IsFormula Γ φ) (h' : IsFormula Γ ψ) : IsFormula Γ fun M x => φ M x → ψ M x :=
  isFormula_of_iff (h.and h'.not).not fun _ _ => ⟨fun u a => by_contra fun b => u ⟨a, b⟩, fun u a => a.2 (u a.1)⟩
theorem isFormula_iff3 (h : IsFormula Γ φ) (h' : IsFormula Γ ψ) : IsFormula Γ fun M x => φ M x ↔ ψ M x := isFormula_of_iff ((isFormula_imp2 h h').and (isFormula_imp2 h' h)) fun _ _ => iff_def.symm
theorem isFormula_exists {χ : ∀ M : Interpretation L, Environment M (s :: Γ) → Prop} (h : IsFormula (s :: Γ) χ) : IsFormula Γ fun M e => ∃ x : M.T s, χ M (x, e) := isFormula_of_iff h.not.all.not fun _ _ => not_forall_not
theorem ev {χ : ∀ M : Interpretation L, Environment M [] → Prop} (h : IsFormula [] χ) (t : χ (standardInterpretation L) ()) : HasStandardWitnessFormula fun M => χ M () := ⟨χ, h, t, fun _ u => u⟩
theorem definable_head : IsSortedTerm (s :: Γ) s fun (_ : Interpretation L) e => e.1 := .hd Γ s
theorem definable_second : IsSortedTerm (s' :: s :: Γ) s fun (_ : Interpretation L) e => e.2.1 := IsSortedTerm.weakenContext s' (definable_head (L := L) (Γ := Γ) (s := s))
theorem definable_third : IsSortedTerm (s'' :: s' :: s :: Γ) s fun (_ : Interpretation L) e => e.2.2.1 := IsSortedTerm.weakenContext s'' (definable_second (L := L) (Γ := Γ) (s := s) (s' := s'))
end

abbrev R (M : UniformBoundCertificate) (φ : CodedFieldFormula) : M.T .n → M.T .e → Prop := M.binaryRelationSymbol (a := .n) (b := .e) (φ.holdsOnAssignment ℂ)
abbrev A (M : UniformBoundCertificate) : M.T .e → M.T .n → M.T .k := M.ap (a := .e) (b := .n) (c := .k) fun e i => e i
abbrev N (M : UniformBoundCertificate) (f : ℕ → ℕ → ℕ) : M.T .n → M.T .n → M.T .n := M.ap (a := .n) (b := .n) (c := .n) f
abbrev I (M : UniformBoundCertificate) : M.T .e → M.T .e → M.T .e := M.ap (a := .e) (b := .e) (c := .e) (interleave2 (α := ℂ))
abbrev S (M : UniformBoundCertificate) (r : ℕ → ℕ → ℕ) : M.T .n → M.T .e → M.T .e := M.ap (a := .n) (b := .e) (c := .e) fun (n : ℕ) (e : E) (i : ℕ) => e (r n i)
section
variable {Γ : List FieldModelSort} {t t' : ∀ M : UniformBoundCertificate, Environment M Γ → M.T .n} {u u' : ∀ M : UniformBoundCertificate, Environment M Γ → M.T .e}
theorem isFormula_satisfaction (φ : CodedFieldFormula) (h : IsSortedTerm Γ .n t) (h' : IsSortedTerm Γ .e u) : IsFormula Γ fun M x => R M φ (t M x) (u M x) := IsFormula.binaryRelationSymbol _ h h'
theorem isTerm_sequence_apply (h : IsSortedTerm Γ .e u) (h' : IsSortedTerm Γ .n t) : IsSortedTerm Γ .k fun M x => A M (u M x) (t M x) := IsSortedTerm.ap _ h h'
theorem isTerm_nat_binary (f : ℕ → ℕ → ℕ) (h : IsSortedTerm Γ .n t) (h' : IsSortedTerm Γ .n t') : IsSortedTerm Γ .n fun M x => N M f (t M x) (t' M x) := IsSortedTerm.ap _ h h'
theorem isTerm_interleave (h : IsSortedTerm Γ .e u) (h' : IsSortedTerm Γ .e u') : IsSortedTerm Γ .e fun M x => I M (u M x) (u' M x) := IsSortedTerm.ap _ h h'
theorem definable_seq_op (r : ℕ → ℕ → ℕ) (h : IsSortedTerm Γ .n t) (h' : IsSortedTerm Γ .e u) : IsSortedTerm Γ .e fun M x => S M r (t M x) (u M x) := IsSortedTerm.ap _ h h'
theorem definable_numeral_zero : IsSortedTerm Γ .n fun (M : UniformBoundCertificate) _ => numeral M 0 := IsSortedTerm.constantSymbol (sortCarrier := sortCarrier) Γ .n (0 : ℕ)
theorem definable_numeral_one : IsSortedTerm Γ .n fun (M : UniformBoundCertificate) _ => numeral M 1 := (isTerm_nat_binary (fun a _ => a + 1) (definable_numeral_zero (Γ := Γ)) definable_numeral_zero :)
theorem definable_numeral_two : IsSortedTerm Γ .n fun (M : UniformBoundCertificate) _ => numeral M 2 := (isTerm_nat_binary (fun a _ => a + 1) (definable_numeral_one (Γ := Γ)) definable_numeral_one :)
end
theorem consistent_of_standard_formula (φ : CodedFieldFormula) {χ : ∀ M : UniformBoundCertificate, Environment M [FieldModelSort.e, FieldModelSort.n] → Prop} (h : IsFormula [FieldModelSort.e, FieldModelSort.n] χ) (t : ∀ (a : ℕ) (e : E), φ.holdsOnAssignment ℂ a e ↔ χ (standardInterpretation sortCarrier) (e, a, ())) :
    HasStandardWitnessFormula fun M : UniformBoundCertificate => ∀ x e, R M φ x e ↔ χ M (e, x, ()) := (ev (isFormula_iff3 (isFormula_satisfaction φ definable_second definable_head) h).all.all t).mono fun _ u => u

theorem interleave_even {α : Type} (e e' : ℕ → α) (i : ℕ) : interleave2 e e' (2 * i) = e i := by
  rw [interleave2, if_pos (Nat.mul_mod_right 2 i), Nat.mul_div_cancel_left i two_pos]
theorem interleave_odd2 {α : Type} (e e' : ℕ → α) (i : ℕ) : interleave2 e e' (2 * i + 1) = e' i := by
  rw [interleave2, if_neg (by omega), show (2 * i + 1) / 2 = i by omega]
theorem interleave_eq_on_prefix {α : Type} {e e' v v' : ℕ → α} {m : ℕ} (h : ∀ i < m, e i = v i) (h' : ∀ i < m, e' i = v' i) : ∀ i < m, interleave2 e e' i = interleave2 v v' i := fun i l => by
  rw [interleave2, interleave2, h _ ((Nat.div_le_self i 2).trans_lt l), h' _ ((Nat.div_le_self i 2).trans_lt l)]

theorem fin (K : Type) [Field K] (φ : CodedFieldFormula) : ∀ n, ∃ m, ∀ e v : ℕ → K, (∀ i < m, e i = v i) → (φ.holdsOnAssignment K n e ↔ φ.holdsOnAssignment K n v) := by
  induction φ with
  | add => exact fun n => ⟨3, fun e v h => show e 0 + e 1 = e 2 ↔ v 0 + v 1 = v 2 by rw [h 0 (by omega), h 1 (by omega), h 2 (by omega)]⟩
  | mul => exact fun n => ⟨3, fun e v h => show e 0 * e 1 = e 2 ↔ v 0 * v 1 = v 2 by rw [h 0 (by omega), h 1 (by omega), h 2 (by omega)]⟩
  | one => exact fun n => ⟨1, fun e v h => show e 0 = 1 ↔ v 0 = 1 by rw [h 0 (by omega)]⟩
  | not φ ih => exact fun n => (ih n).imp fun m a e v h => not_congr (a e v h)
  | and φ ψ ih ih' =>
    intro n
    obtain ⟨m, a⟩ := ih n
    obtain ⟨m', b⟩ := ih' n
    exact ⟨m + m', fun e v h => and_congr (a e v fun i l => h i (by omega)) (b e v fun i l => h i (by omega))⟩
  | ex φ ih => exact fun n => (ih n).imp fun m a e v h => exists_congr fun e' => a _ _ (interleave_eq_on_prefix h fun _ _ => rfl)
  | all φ ih =>
    intro n
    choose m a using ih
    exact ⟨(Finset.range n.unpair.2).sup fun j => m (Nat.pair n.unpair.1 j), fun e v h => forall₂_congr fun j l => a _ e v fun i u =>
      h i (u.trans_le (Finset.le_sup (f := fun j => m (Nat.pair n.unpair.1 j)) (Finset.mem_range.2 l)))⟩
  | reindex2 f r hf hr φ ih =>
    intro n
    obtain ⟨m, a⟩ := ih (f n)
    exact ⟨(Finset.range m).sup (r n) + 1, fun e v h => a _ _ fun i l => h _ (Nat.lt_succ_of_le (Finset.le_sup (f := r n) (Finset.mem_range.2 l)))⟩

theorem coordinates_interleave (rep : NumeralArithmeticConsistent) : HasStandardWitnessFormula fun M : UniformBoundCertificate => ∀ e e', readModelSequence M (I M e e') = interleave2 (readModelSequence M e) (readModelSequence M e') := by
  have s : HasStandardWitnessFormula fun M : UniformBoundCertificate => ∀ e e' x, A M (I M e e') (N M (fun a _ => 2 * a) x x) = A M e x ∧ A M (I M e e') (N M (fun a _ => 2 * a + 1) x x) = A M e' x :=
    (ev (L := sortCarrier) ((IsFormula.eq (Γ := [FieldModelSort.n, FieldModelSort.e, FieldModelSort.e]) (isTerm_sequence_apply (isTerm_interleave definable_third definable_second) (isTerm_nat_binary (fun a _ => 2 * a) definable_head definable_head)) (isTerm_sequence_apply definable_third definable_head)).and
      (IsFormula.eq (isTerm_sequence_apply (isTerm_interleave definable_third definable_second) (isTerm_nat_binary (fun a _ => 2 * a + 1) definable_head definable_head)) (isTerm_sequence_apply definable_second definable_head))).all.all.all fun (e e' : E) (x : ℕ) => ⟨interleave_even e e' x, interleave_odd2 e e' x⟩).mono fun _ u => u
  refine (s.conj2 ((rep.1 _ primrec_two_mul_fst).conj2 (rep.1 _ primrec_two_mul_add_one_fst))).mono fun M h e e' => funext fun i => ?_
  obtain ⟨j, rfl | rfl⟩ := Nat.even_or_odd' i
  · rw [interleave_even]
    exact (congrArg (A M (I M e e')) (h.2.1 j j)).symm.trans (h.1 e e' _).1
  · rw [interleave_odd2]
    exact (congrArg (A M (I M e e')) (h.2.2 j j)).symm.trans (h.1 e e' _).2

theorem coordinates_reindex (rep : NumeralArithmeticConsistent) {r : ℕ → ℕ → ℕ} (hr : Primrec₂ r) : HasStandardWitnessFormula fun M : UniformBoundCertificate => ∀ a e, readModelSequence M (S M r (numeral M a) e) = fun i => readModelSequence M e (r a i) := by
  have s : HasStandardWitnessFormula fun M : UniformBoundCertificate => ∀ x e y, A M (S M r x e) y = A M e (N M r x y) :=
    (ev (L := sortCarrier) (IsFormula.eq (Γ := [FieldModelSort.n, FieldModelSort.e, FieldModelSort.n]) (isTerm_sequence_apply (definable_seq_op r definable_third definable_second) definable_head) (isTerm_sequence_apply definable_second (isTerm_nat_binary r definable_third definable_head))).all.all.all fun _ _ _ => rfl).mono fun _ u => u
  exact (s.conj2 (rep.1 r hr)).mono fun M h a e => funext fun i => (h.1 _ e _).trans (congrArg (A M e) (h.2 a i))

theorem formula_transfer_of_model_axioms : FormulaTransferFromModelAxioms := by
  intro rep hRepCond φ
  induction φ with
  | add =>
    exact (consistent_of_standard_formula .add (IsFormula.eq (IsSortedTerm.ap (c := FieldModelSort.k) (fun x y : ℂ => x + y) (isTerm_sequence_apply definable_head definable_numeral_zero) (isTerm_sequence_apply definable_head definable_numeral_one)) (isTerm_sequence_apply definable_head definable_numeral_two)) fun _ _ => Iff.rfl).mono fun M h F f a e =>
      (h _ e).trans (Eq.congr_left (f.1 (readModelSequence M e 0) (readModelSequence M e 1)).symm)
  | mul =>
    exact (consistent_of_standard_formula .mul (IsFormula.eq (IsSortedTerm.ap (c := FieldModelSort.k) (fun x y : ℂ => x * y) (isTerm_sequence_apply definable_head definable_numeral_zero) (isTerm_sequence_apply definable_head definable_numeral_one)) (isTerm_sequence_apply definable_head definable_numeral_two)) fun _ _ => Iff.rfl).mono fun M h F f a e =>
      (h _ e).trans (Eq.congr_left (f.2.1 (readModelSequence M e 0) (readModelSequence M e 1)).symm)
  | one => exact (consistent_of_standard_formula .one (IsFormula.eq (isTerm_sequence_apply definable_head definable_numeral_zero) (IsSortedTerm.constantSymbol _ FieldModelSort.k (1 : ℂ))) fun _ _ => Iff.rfl).mono fun M h F f a e => (h _ e).trans (Eq.congr_right f.2.2.symm)
  | not φ ih => exact ((consistent_of_standard_formula φ.not (IsFormula.not (isFormula_satisfaction φ definable_second definable_head)) fun _ _ => Iff.rfl).conj2 ih).mono fun M h F f a e => (h.1 _ e).trans (not_congr (h.2 F f a e))
  | and φ ψ ih ih' =>
    exact ((consistent_of_standard_formula (φ.and ψ) (IsFormula.and (isFormula_satisfaction φ definable_second definable_head) (isFormula_satisfaction ψ definable_second definable_head)) fun _ _ => Iff.rfl).conj2 (ih.conj2 ih')).mono fun M h F f a e =>
      (h.1 _ e).trans (and_congr (h.2.1 F f a e) (h.2.2 F f a e))
  | ex φ ih =>
    refine ((consistent_of_standard_formula φ.ex (isFormula_exists (s := FieldModelSort.e) (isFormula_satisfaction φ definable_third (isTerm_interleave definable_second definable_head))) fun _ _ => Iff.rfl).conj2 (ih.conj2 ((coordinates_interleave rep).conj2 hRepCond))).mono fun M h F f a e => (h.1 _ e).trans ?_
    obtain ⟨m, hm⟩ := @fin _ F φ a
    have k : ∀ e', R M φ (numeral M a) (I M e e') ↔ @CodedFieldFormula.holdsOnAssignment _ F φ a (interleave2 (readModelSequence M e) (readModelSequence M e')) := fun e' => by
      rw [← h.2.2.1 e e']
      exact h.2.1 F f a _
    refine ⟨fun ⟨e', u⟩ => ⟨_, (k e').1 u⟩, fun ⟨v, u⟩ => ?_⟩
    obtain ⟨e', he⟩ := h.2.2.2.2 v m
    exact ⟨e', (k e').2 ((hm _ _ (interleave_eq_on_prefix (fun _ _ => rfl) he)).2 u)⟩
  | all φ ih =>
    refine ((consistent_of_standard_formula φ.all (IsFormula.all (s := FieldModelSort.n) (isFormula_imp2 (IsFormula.binaryRelationSymbol (a := FieldModelSort.n) (b := FieldModelSort.n) (fun x y : ℕ => x < y) definable_head (isTerm_nat_binary (fun a _ => a.unpair.2) definable_third definable_third))
      (isFormula_satisfaction φ (isTerm_nat_binary (fun a i => Nat.pair a.unpair.1 i) definable_third definable_head) definable_second))) fun _ _ => Iff.rfl).conj2 (ih.conj2 (rep.2.conj2 ((rep.1 _ primrec_unpair_snd_fst).conj2 (rep.1 _ primrec_pair_unpair_fst))))).mono
        fun M h F f a e => (h.1 _ e).trans ?_
    have l : ∀ y, M.binaryRelationSymbol (a := .n) (b := .n) (fun x y : ℕ => x < y) y (N M (fun a _ => a.unpair.2) (numeral M a) (numeral M a)) ↔ ∃ i < a.unpair.2, y = numeral M i := fun y =>
      (iff_of_eq (congrArg (M.binaryRelationSymbol (a := .n) (b := .n) (fun x y : ℕ => x < y) y) (h.2.2.2.1 a a))).trans (h.2.2.1 y _)
    have k : ∀ i, R M φ (N M (fun a i => Nat.pair a.unpair.1 i) (numeral M a) (numeral M i)) e ↔ @CodedFieldFormula.holdsOnAssignment _ F φ (Nat.pair a.unpair.1 i) (readModelSequence M e) := fun i =>
      (iff_of_eq (congrArg (fun x => R M φ x e) (h.2.2.2.2 a i))).trans (h.2.1 F f _ e)
    refine ⟨fun u i b => (k i).1 (u _ ((l _).2 ⟨i, b, rfl⟩)), fun u y b => ?_⟩
    obtain ⟨i, c, rfl⟩ := (l y).1 b
    exact (k i).2 (u i c)
  | reindex2 g r hg hr φ ih =>
    refine ((consistent_of_standard_formula (.reindex2 g r hg hr φ) (isFormula_satisfaction φ (isTerm_nat_binary (fun a _ => g a) definable_second definable_second) (definable_seq_op r definable_second definable_head)) fun _ _ => Iff.rfl).conj2 (ih.conj2 ((coordinates_reindex rep hr).conj2 (rep.1 _ (primrec_comp_fst hg))))).mono
      fun M h F f a e => (h.1 _ e).trans ?_
    exact (iff_of_eq (congrArg (fun x => R M φ x (S M r (numeral M a) e)) (h.2.2.2 a a))).trans ((h.2.1 F f _ _).trans
      (iff_of_eq (congrArg (@CodedFieldFormula.holdsOnAssignment _ F φ (g a)) (h.2.2.1 a e))))
end Complexes.FieldFormulaTransfer
