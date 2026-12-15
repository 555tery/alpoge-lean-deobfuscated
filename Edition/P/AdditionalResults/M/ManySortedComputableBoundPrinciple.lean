/- Reading edition
Defines many-sorted interpretations, environments, terms and formulas, then states a
computable finite bound principle for iterated operations under a sentence true in the
standard interpretation.
-/

import Mathlib
set_option autoImplicit false

namespace EffectiveCompactness
variable {σ : Type} (sortCarrier : σ → Type)
structure Interpretation : Type 1 where
  T : σ → Type
  ap : ∀ {a b c : σ}, (sortCarrier a → sortCarrier b → sortCarrier c) → T a → T b → T c
  constantSymbol : ∀ {a : σ}, sortCarrier a → T a
  binaryRelationSymbol : ∀ {a b : σ}, (sortCarrier a → sortCarrier b → Prop) → T a → T b → Prop
def standardInterpretation : Interpretation sortCarrier := ⟨sortCarrier, fun f => f, fun c => c, fun r => r⟩
variable {sortCarrier}
def Environment (M : Interpretation sortCarrier) : List σ → Type
  | [] => Unit
  | s :: Γ => M.T s × Environment M Γ
inductive IsSortedTerm : (Γ : List σ) → (s : σ) → (∀ M : Interpretation sortCarrier, Environment M Γ → M.T s) → Prop
  | hd (Γ s) : IsSortedTerm (s :: Γ) s fun _ e => e.1
  | weakenContext {Γ s t} (s') : IsSortedTerm Γ s t → IsSortedTerm (s' :: Γ) s fun M e => t M e.2
  | constantSymbol (Γ s) (c : sortCarrier s) : IsSortedTerm Γ s fun M _ => M.constantSymbol c
  | ap {Γ a b c t u} (f : sortCarrier a → sortCarrier b → sortCarrier c) : IsSortedTerm Γ a t → IsSortedTerm Γ b u → IsSortedTerm Γ c fun M e => M.ap f (t M e) (u M e)
inductive IsFormula : (Γ : List σ) → (∀ M : Interpretation sortCarrier, Environment M Γ → Prop) → Prop
  | eq {Γ s t u} : IsSortedTerm Γ s t → IsSortedTerm Γ s u → IsFormula Γ fun M e => t M e = u M e
  | binaryRelationSymbol {Γ a b t u} (r : sortCarrier a → sortCarrier b → Prop) : IsSortedTerm Γ a t → IsSortedTerm Γ b u → IsFormula Γ fun M e => M.binaryRelationSymbol r (t M e) (u M e)
  | not {Γ φ} : IsFormula Γ φ → IsFormula Γ fun M e => ¬ φ M e
  | and {Γ φ ψ} : IsFormula Γ φ → IsFormula Γ ψ → IsFormula Γ fun M e => φ M e ∧ ψ M e
  | all {Γ s φ} : IsFormula (s :: Γ) φ → IsFormula Γ fun M e => ∀ x : M.T s, φ M (x, e)
def HasStandardWitnessFormula (P : Interpretation sortCarrier → Prop) : Prop := ∃ φ, IsFormula [] φ ∧ φ (standardInterpretation sortCarrier) () ∧ ∀ M, φ M () → P M
theorem HasStandardWitnessFormula.conj2 {P Q : Interpretation sortCarrier → Prop} : HasStandardWitnessFormula P → HasStandardWitnessFormula Q → HasStandardWitnessFormula fun M => P M ∧ Q M
  | ⟨_, a, b, c⟩, ⟨_, a', b', c'⟩ => ⟨_, a.and a', ⟨b, b'⟩, fun M h => ⟨c M h.1, c' M h.2⟩⟩
theorem HasStandardWitnessFormula.mono {P Q : Interpretation sortCarrier → Prop} (h : HasStandardWitnessFormula P) (i : ∀ M, P M → Q M) : HasStandardWitnessFormula Q :=
  h.imp fun _ h => ⟨h.1, h.2.1, fun M m => i M (h.2.2 M m)⟩
def Interpretation.interpretedNumeral (M : Interpretation sortCarrier) {n : σ} (z : sortCarrier n) (sc : sortCarrier n → sortCarrier n → sortCarrier n) (k : ℕ) : M.T n := (fun x => M.ap sc x x)^[k] (M.constantSymbol z)
def ComputableBoundPrinciple : Prop := ∀ (σ : Type) (sortCarrier : σ → Type) [∀ s, Nonempty (sortCarrier s)] (n : σ) (z : sortCarrier n) (sc : sortCarrier n → sortCarrier n → sortCarrier n)
  (lt leRel : sortCarrier n → sortCarrier n → Prop), (HasStandardWitnessFormula fun M : Interpretation sortCarrier => ∀ k B, (∀ j, M.binaryRelationSymbol lt (M.interpretedNumeral z sc j) B) → ¬ M.binaryRelationSymbol leRel (M.interpretedNumeral z sc k) B) →
  ∃ G : ℕ → ℕ, Computable G ∧ ∀ k B, (∀ j ≤ G k, lt ((standardInterpretation sortCarrier).interpretedNumeral z sc j) B) → ¬ leRel ((standardInterpretation sortCarrier).interpretedNumeral z sc k) B

end EffectiveCompactness
