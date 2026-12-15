/- Reading edition
Defines field formulas, their semantics on sequences, polynomial descriptions of
satisfaction, and the model theoretic principles used to obtain computable witness bounds.
-/

import P.AdditionalResults.M.ManySortedComputableBoundPrinciple
set_option autoImplicit false
noncomputable section
namespace Complexes
open MvPolynomial
def interleave2 {α : Type} (e e' : ℕ → α) (n : ℕ) : α := if n % 2 = 0 then e (n / 2) else e' (n / 2)
inductive CodedFieldFormula : Type
  | add | mul | one
  | not (φ : CodedFieldFormula) | and (φ ψ : CodedFieldFormula) | ex (φ : CodedFieldFormula) | all (φ : CodedFieldFormula)
  | reindex2 (f : ℕ → ℕ) (r : ℕ → ℕ → ℕ) (hf : Primrec f) (hr : Primrec₂ r) (φ : CodedFieldFormula)
def CodedFieldFormula.holdsOnAssignment (K : Type) [Field K] : CodedFieldFormula → ℕ → (ℕ → K) → Prop
  | .add, _, e => e 0 + e 1 = e 2
  | .mul, _, e => e 0 * e 1 = e 2
  | .one, _, e => e 0 = 1
  | .not φ, n, e => ¬ φ.holdsOnAssignment K n e
  | .and φ ψ, n, e => φ.holdsOnAssignment K n e ∧ ψ.holdsOnAssignment K n e
  | .ex φ, n, e => ∃ e', φ.holdsOnAssignment K n (interleave2 e e')
  | .all φ, n, e => ∀ i < n.unpair.2, φ.holdsOnAssignment K (Nat.pair n.unpair.1 i) e
  | .reindex2 f r _ _ φ, n, e => φ.holdsOnAssignment K (f n) fun i => e (r n i)
abbrev E := ℕ → ℂ
def Good {α : Type} (enc : α → ℕ) (P : α → E → Prop) : Prop := ∃ φ : CodedFieldFormula, ∀ a e, P a e ↔ φ.holdsOnAssignment ℂ (enc a) e
def PolynomialNormalForm : Prop := ∀ (φ : CodedFieldFormula) (n : ℕ), ∃ T : Finset (Finset (MvPolynomial ℕ ℤ) × MvPolynomial ℕ ℤ), ∀ (K : Type) [Field K] [IsAlgClosed K] (e : ℕ → K),
  φ.holdsOnAssignment K n e ↔ ∃ t ∈ T, (∀ p ∈ t.1, aeval e p = 0) ∧ aeval e t.2 ≠ 0
def UniformWitnessBound : Prop := ∀ (φ : CodedFieldFormula) (n : ℕ → ℕ) (c : E), (∀ e, ∃ w, φ.holdsOnAssignment ℂ (n w) (interleave2 c e)) → ∃ W, ∀ e, ∃ w ≤ W, φ.holdsOnAssignment ℂ (n w) (interleave2 c e)
def ComputableWitnessBound : Prop := ∀ P : ℕ × ℕ → E → Prop, Good (fun a => Nat.pair a.1 a.2) P → (∀ k e, ∃ w, P (k, w) e) →
  ∃ G : ℕ → ℕ, Computable G ∧ ∀ k e, ∃ w ≤ G k, P (k, w) e
inductive FieldModelSort | n | k | e
abbrev sortCarrier : FieldModelSort → Type
  | .n => ℕ
  | .k => ℂ
  | .e => E
abbrev UniformBoundCertificate := EffectiveCompactness.Interpretation sortCarrier
def numeral (M : UniformBoundCertificate) (a : ℕ) : M.T .n := M.interpretedNumeral (n := .n) (0 : ℕ) (fun a _ : ℕ => a + 1) a
def readModelSequence (M : UniformBoundCertificate) (e : M.T .e) (i : ℕ) : M.T .k := M.ap (a := .e) (b := .n) (c := .k) (fun e i => e i) e (numeral M i)
def FieldMatchesModel (M : UniformBoundCertificate) (F : Field (M.T .k)) : Prop := (∀ x y, F.add x y = M.ap (a := .k) (b := .k) (c := .k) (· + ·) x y) ∧
  (∀ x y, F.mul x y = M.ap (a := .k) (b := .k) (c := .k) (· * ·) x y) ∧ F.one = M.constantSymbol (a := .k) (1 : ℂ)
def NumeralArithmeticConsistent : Prop := (∀ f : ℕ → ℕ → ℕ, Primrec₂ f → EffectiveCompactness.HasStandardWitnessFormula fun M : UniformBoundCertificate => ∀ a b, M.ap (a := .n) (b := .n) (c := .n) f (numeral M a) (numeral M b) = numeral M (f a b)) ∧
  EffectiveCompactness.HasStandardWitnessFormula fun M : UniformBoundCertificate => ∀ x a, M.binaryRelationSymbol (a := .n) (b := .n) (· < ·) x (numeral M a) ↔ ∃ i < a, x = numeral M i
def AlgClosedCharZeroModel : Prop := EffectiveCompactness.HasStandardWitnessFormula fun M : UniformBoundCertificate => (∃ F : Field (M.T .k), FieldMatchesModel M F ∧ @IsAlgClosed _ F ∧ @CharZero _ F.toDivisionRing.toRing.toAddGroupWithOne.toAddMonoidWithOne) ∧
  ∀ (v : ℕ → M.T .k) (m : ℕ), ∃ e, ∀ i < m, readModelSequence M e i = v i
def FormulaNumeralFaithful : Prop := ∀ φ : CodedFieldFormula, EffectiveCompactness.HasStandardWitnessFormula fun M : UniformBoundCertificate => ∀ F : Field (M.T .k), FieldMatchesModel M F → ∀ a e,
  M.binaryRelationSymbol (a := .n) (b := .e) (φ.holdsOnAssignment ℂ) (numeral M a) e ↔ @CodedFieldFormula.holdsOnAssignment _ F φ a (readModelSequence M e)
def FormulaTransferFromModelAxioms : Prop := NumeralArithmeticConsistent → AlgClosedCharZeroModel → FormulaNumeralFaithful
def WitnessBoundFromCompactness : Prop := EffectiveCompactness.ComputableBoundPrinciple → PolynomialNormalForm → UniformWitnessBound → NumeralArithmeticConsistent → AlgClosedCharZeroModel → FormulaNumeralFaithful → ComputableWitnessBound
end Complexes
