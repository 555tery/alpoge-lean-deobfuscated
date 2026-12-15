/- Reading edition
Proves that interpreted primitive recursive binary functions agree with their values on
standard numerals and characterizes elements below each standard numeral.
-/

import P.AdditionalResults.F.FieldFormulaBoundPrinciples
set_option autoImplicit false
namespace Complexes.NumeralRepresentation
open EffectiveCompactness
abbrev natAp (M : UniformBoundCertificate) (f : ℕ → ℕ → ℕ) (x y : M.T .n) : M.T .n := M.ap (a := .n) (b := .n) (c := .n) f x y
def R (f : ℕ → ℕ → ℕ) : Prop := HasStandardWitnessFormula fun M : UniformBoundCertificate => ∀ a b, natAp M f (numeral M a) (numeral M b) = numeral M (f a b)
abbrev DefinableBinaryNat (t : ∀ M : UniformBoundCertificate, Environment M [.n, .n] → M.T .n) : Prop := IsSortedTerm (sortCarrier := sortCarrier) [FieldModelSort.n, FieldModelSort.n] FieldModelSort.n t
theorem definable_second2 : DefinableBinaryNat fun _ e => e.2.1 := (IsSortedTerm.weakenContext FieldModelSort.n (IsSortedTerm.hd (sortCarrier := sortCarrier) [] FieldModelSort.n) :)
theorem definable_first : DefinableBinaryNat fun _ e => e.1 := IsSortedTerm.hd [FieldModelSort.n] FieldModelSort.n
theorem definable_numeral_zero2 : DefinableBinaryNat fun M _ => numeral M 0 := IsSortedTerm.constantSymbol (sortCarrier := sortCarrier) [FieldModelSort.n, FieldModelSort.n] FieldModelSort.n (0 : ℕ)
variable {t u : ∀ M : UniformBoundCertificate, Environment M [.n, .n] → M.T .n} {f g h p : ℕ → ℕ → ℕ}
theorem isTerm_nat_binary2 (f : ℕ → ℕ → ℕ) (a : DefinableBinaryNat t) (b : DefinableBinaryNat u) : DefinableBinaryNat fun M e => natAp M f (t M e) (u M e) := (IsSortedTerm.ap (sortCarrier := sortCarrier) (a := FieldModelSort.n) (b := FieldModelSort.n) (c := FieldModelSort.n) f a b :)
theorem ev (a : DefinableBinaryNat t) (b : DefinableBinaryNat u) (e : ∀ x y : ℕ, t (standardInterpretation sortCarrier) (y, x, ()) = u (standardInterpretation sortCarrier) (y, x, ())) : HasStandardWitnessFormula fun M : UniformBoundCertificate => ∀ x y : M.T FieldModelSort.n, t M (y, x, ()) = u M (y, x, ()) :=
  ⟨_, (IsFormula.eq a b).all.all, e, fun _ h => h⟩
theorem numeral_succ (M : UniformBoundCertificate) (a : ℕ) : numeral M (a + 1) = natAp M (fun a _ => a + 1) (numeral M a) (numeral M a) := Function.iterate_succ_apply' _ _ _
theorem representable_fst : R fun a _ => a := (ev (isTerm_nat_binary2 (fun a _ => a) definable_second2 definable_first) definable_second2 fun _ _ => rfl).mono fun _ e _ _ => e _ _
theorem snd : R fun _ b => b := (ev (isTerm_nat_binary2 (fun _ b => b) definable_second2 definable_first) definable_first fun _ _ => rfl).mono fun _ e _ _ => e _ _
theorem representable_zero : R fun _ _ => 0 := (ev (isTerm_nat_binary2 (fun _ _ => 0) definable_second2 definable_first) definable_numeral_zero2 fun _ _ => rfl).mono fun _ e _ _ => e _ _
theorem representable_succ : R fun a _ => a + 1 := (ev (isTerm_nat_binary2 (fun a _ => a + 1) definable_second2 definable_first) (isTerm_nat_binary2 (fun a _ => a + 1) definable_second2 definable_second2) fun _ _ => rfl).mono fun M e a _ => (e _ _).trans (numeral_succ M a).symm
theorem R.comp4 (a : R f) (b : R g) (c : R h) : R fun x y => f (g x y) (h x y) :=
  ((ev (isTerm_nat_binary2 (fun x y => f (g x y) (h x y)) definable_second2 definable_first) (isTerm_nat_binary2 f (isTerm_nat_binary2 g definable_second2 definable_first) (isTerm_nat_binary2 h definable_second2 definable_first)) fun _ _ => rfl).conj2 (a.conj2 (b.conj2 c))).mono fun M e x y =>
    (e.1 _ _).trans ((congrArg₂ (natAp M f) (e.2.2.1 x y) (e.2.2.2 x y)).trans (e.2.1 _ _))
theorem R.of_eq3 (a : R f) (e : ∀ x y, g x y = f x y) : R g := (funext₂ e : g = f) ▸ a
theorem representable_rec (a : R f) (b : R g) (c : R p) (e0 : ∀ x, h x 0 = f x x) (e1 : ∀ x y, h x (y + 1) = g (p x y) (h x y)) : R h :=
  (((ev (isTerm_nat_binary2 h definable_second2 definable_numeral_zero2) (isTerm_nat_binary2 f definable_second2 definable_second2) fun x _ => e0 x).conj2 (ev (isTerm_nat_binary2 h definable_second2 (isTerm_nat_binary2 (fun a _ => a + 1) definable_first definable_first)) (isTerm_nat_binary2 g (isTerm_nat_binary2 p definable_second2 definable_first) (isTerm_nat_binary2 h definable_second2 definable_first)) e1)).conj2 (a.conj2 (b.conj2 c))).mono
    fun M e x y => by
      induction y with
      | zero => exact (e.1.1 _ (numeral M 0)).trans ((e.2.1 x x).trans (congrArg _ (e0 x).symm))
      | succ y ih =>
        rw [numeral_succ, e1]
        exact (e.1.2 _ _).trans ((congrArg₂ (natAp M g) (e.2.2.2 x y) ih).trans (e.2.2.1 _ _))
theorem add : R (· + ·) := representable_rec representable_fst (representable_succ.comp4 snd snd) representable_fst (fun _ => rfl) fun _ _ => rfl
theorem mul : R (· * ·) := representable_rec representable_zero (add.comp4 snd representable_fst) representable_fst (fun _ => rfl) fun _ _ => rfl
theorem sub2 : R (· - ·) := representable_rec representable_fst (representable_rec (h := fun _ b => b - 1) representable_zero representable_fst snd (fun _ => rfl) fun _ _ => rfl) representable_fst (fun _ => rfl) fun _ _ => rfl
theorem pair2 : R Nat.pair := by
  have o := representable_succ.comp4 representable_zero representable_zero
  have i := sub2.comp4 o (sub2.comp4 snd representable_fst)
  refine (add.comp4 (mul.comp4 (sub2.comp4 o i) (add.comp4 (mul.comp4 snd snd) representable_fst)) (mul.comp4 i (add.comp4 (add.comp4 (mul.comp4 representable_fst representable_fst) representable_fst) snd))).of_eq3 fun x y => ?_
  rw [Nat.pair]
  split_ifs with l
  · simp [show 1 - (y - x) = 0 by omega]
  · simp [show y - x = 0 by omega]
theorem representable_of_pair {l : ℕ → ℕ} (a : R f) (e : ∀ x y, l (Nat.pair x y) = f x y) : R fun x _ => l x :=
  (((ev (isTerm_nat_binary2 (fun x _ => l x) definable_second2 definable_first) (isTerm_nat_binary2 (fun x _ => l x) definable_second2 definable_second2) fun _ _ => rfl).conj2 (ev (isTerm_nat_binary2 (fun x _ => l x) (isTerm_nat_binary2 Nat.pair definable_second2 definable_first) (isTerm_nat_binary2 Nat.pair definable_second2 definable_first)) (isTerm_nat_binary2 f definable_second2 definable_first) e)).conj2
    (a.conj2 pair2)).mono fun M q x y => by
      obtain ⟨⟨b, c⟩, rfl⟩ : ∃ z : ℕ × ℕ, Nat.pair z.1 z.2 = x := ⟨_, Nat.pair_unpair x⟩
      refine (q.1.1 _ _).trans ?_
      show natAp M _ (numeral M (b.pair c)) (numeral M (b.pair c)) = numeral M (l (b.pair c))
      rw [e, ← q.2.2 b c]
      exact (q.1.2 _ _).trans (q.2.1 b c)
theorem representable_of_primrec {l : ℕ → ℕ} (a : Nat.Primrec l) : R fun x _ => l x := by
  have le : R fun x _ => x.unpair.1 := representable_of_pair representable_fst fun x y => congrArg Prod.fst (Nat.unpair_pair x y)
  have relIndex_ne_zero3 : R fun x _ => x.unpair.2 := representable_of_pair snd fun x y => congrArg Prod.snd (Nat.unpair_pair x y)
  induction a with
  | zero => exact representable_zero
  | succ => exact representable_succ
  | left => exact le
  | right => exact relIndex_ne_zero3
  | pair _ _ a b => exact pair2.comp4 a b
  | comp _ _ a b => exact a.comp4 b b
  | @prec f g _ _ a b =>
    exact (representable_rec (h := fun z n => n.rec (f z) fun y IH => g (z.pair (y.pair IH))) a (b.comp4 (pair2.comp4 le (pair2.comp4 relIndex_ne_zero3 snd)) snd) pair2 (fun _ => rfl)
      fun x y => (congrArg (fun q : ℕ × ℕ => g (q.1.pair (q.2.pair _))) (Nat.unpair_pair x y)).symm).comp4 le relIndex_ne_zero3

theorem rep : Complexes.NumeralArithmeticConsistent := by
  refine ⟨fun f a => ((representable_of_primrec (Primrec₂.unpaired'.2 a)).comp4 pair2 pair2).of_eq3 fun x y => (congrArg (fun q : ℕ × ℕ => f q.1 q.2) (Nat.unpair_pair x y)).symm, ?_⟩
  have z := IsFormula.binaryRelationSymbol (sortCarrier := sortCarrier) (a := FieldModelSort.n) (b := FieldModelSort.n) (· < ·) definable_second2 definable_numeral_zero2
  have a := IsFormula.binaryRelationSymbol (sortCarrier := sortCarrier) (a := FieldModelSort.n) (b := FieldModelSort.n) (· < ·) definable_second2 (isTerm_nat_binary2 (fun a _ => a + 1) definable_first definable_first)
  have b := IsFormula.binaryRelationSymbol (sortCarrier := sortCarrier) (a := FieldModelSort.n) (b := FieldModelSort.n) (· < ·) definable_second2 definable_first
  have c := IsFormula.eq definable_second2 definable_first
  refine ⟨_, (z.not.and ((a.and (b.not.and c.not)).not.and ((b.and a.not).not.and (c.and a.not).not))).all.all, fun (x y : ℕ) => ?_, fun M e x n => ?_⟩
  · show ¬ x < 0 ∧ ¬ (x < y + 1 ∧ ¬ x < y ∧ ¬ x = y) ∧ ¬ (x < y ∧ ¬ x < y + 1) ∧ ¬ (x = y ∧ ¬ x < y + 1)
    omega
  induction n with
  | zero => exact iff_of_false (e x x).1 fun ⟨_, l, _⟩ => absurd l (Nat.not_lt_zero _)
  | succ n ih =>
    obtain ⟨-, p, q, r⟩ := e x (numeral M n)
    rw [numeral_succ, Nat.exists_lt_succ_right, ← ih]
    exact ⟨fun l => by_contra fun o => p ⟨l, not_or.1 o⟩, fun l => by_contra fun o => l.elim (fun l => q ⟨l, o⟩) fun l => r ⟨l, o⟩⟩
end Complexes.NumeralRepresentation
