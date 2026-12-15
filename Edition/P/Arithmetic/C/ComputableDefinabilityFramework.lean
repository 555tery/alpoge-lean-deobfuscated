/- Reading edition
Defines computable integer polynomial families, existentially definable complex relations,
definable functions and computable enumerations, together with the closure property
packages and the implications connecting them for the search procedure.
-/

import P.Vojta.E.EncodedPolynomialAndAtlasCertificates
import P.Vojta.E.EffectiveGrowthAndPolynomialPredicates

noncomputable section

namespace ArithmeticCore.SearchHeights2

open MvPolynomial V.SchemeSetting2 V.Vojta

variable {α β : Type} [Primcodable α] [Primcodable β]

def IsComputablePolyFamily (p : α → MvPolynomial ℕ ℤ) : Prop := ∃ c : α → SearchProcedure2, Computable c ∧ ∀ a, (c a).val X = p a

def interleave6 (x y : ℕ → ℂ) (i : ℕ) : ℂ := if i % 2 = 0 then x (i / 2) else y (i / 2)

def HasAuxiliarySolution (E : List SearchProcedure2) (x : ℕ → ℂ) : Prop := ∃ y, ∀ c ∈ E, c.val (interleave6 x y) = 0

def IsDiophantineRel (R : α → (ℕ → ℂ) → Prop) : Prop := ∃ E : α → List SearchProcedure2, Computable E ∧ ∀ a x, R a x ↔ HasAuxiliarySolution (E a) x

def IsDecidableDiophantine (R : α → (ℕ → ℂ) → Prop) : Prop := IsDiophantineRel R ∧ IsDiophantineRel fun a x => ¬ R a x

def HasDefinableGraph (φ : α → (ℕ → ℂ) → ℂ) : Prop := IsDiophantineRel fun a x => x 0 = φ a fun i => x (i + 1)

def IsComputableEnumeration2 {ι : α → Type} [∀ a, Fintype (ι a)] (enc : ∀ a, ι a → β) : Prop :=
  ∃ l : α → List β, Computable l ∧ ∀ a, (l a : Multiset β) = Finset.univ.val.map (enc a)

def size (c : SearchProcedure2) : ℕ := (c.map fun m => m.2.length + 1).sum

def prepend {R : Type} (a : R) (x : ℕ → R) (i : ℕ) : R := i.casesOn a x

def selectCoordinates {R : Type} [Zero R] (T : List ℕ) (x : ℕ → R) (l : ℕ) : R := (T.map x).getD l 0

def SelectedAlgebraicIndependent (T : List ℕ) (x : ℕ → ℂ) : Prop := AlgebraicIndependent ℚ fun l : Fin T.length => x (T.get l)

structure PolyFamilyClosure : Prop where
  comp {α β : Type} [Primcodable α] [Primcodable β] {p : β → _} {f : α → β} : IsComputablePolyFamily p → Computable f → IsComputablePolyFamily fun a => p (f a)
  var {α : Type} [Primcodable α] {f : α → ℕ} : Computable f → IsComputablePolyFamily fun a => X (f a)
  int {α : Type} [Primcodable α] {f : α → ℤ} : Computable f → IsComputablePolyFamily fun a => (f a : MvPolynomial ℕ ℤ)
  add {α : Type} [Primcodable α] {p q : α → _} : IsComputablePolyFamily p → IsComputablePolyFamily q → IsComputablePolyFamily fun a => p a + q a
  sub {α : Type} [Primcodable α] {p q : α → _} : IsComputablePolyFamily p → IsComputablePolyFamily q → IsComputablePolyFamily fun a => p a - q a
  mul {α : Type} [Primcodable α] {p q : α → _} : IsComputablePolyFamily p → IsComputablePolyFamily q → IsComputablePolyFamily fun a => p a * q a
  ite {α : Type} [Primcodable α] {p q : α → _} {b : α → Prop} [DecidablePred b] : ComputablePred b → IsComputablePolyFamily p → IsComputablePolyFamily q →
    IsComputablePolyFamily fun a => if b a then p a else q a
  sum {α : Type} [Primcodable α] {n : α → ℕ} {p : α × ℕ → _} : Computable n → IsComputablePolyFamily p →
    IsComputablePolyFamily fun a => ∑ i ∈ Finset.range (n a), p (a, i)
  prod {α : Type} [Primcodable α] {n : α → ℕ} {p : α × ℕ → _} : Computable n → IsComputablePolyFamily p →
    IsComputablePolyFamily fun a => ∏ i ∈ Finset.range (n a), p (a, i)
  subst {α : Type} [Primcodable α] {p : α → _} {q : α × ℕ → _} : IsComputablePolyFamily p → IsComputablePolyFamily q →
    IsComputablePolyFamily fun a => aeval (fun i => q (a, i)) (p a)
  det {α : Type} [Primcodable α] {n : α → ℕ} {p : α × ℕ × ℕ → _} : Computable n → IsComputablePolyFamily p →
    IsComputablePolyFamily fun a => (Matrix.of fun i j : Fin (n a) => p (a, i, j)).det
  isZero {α : Type} [Primcodable α] {p : α → _} : IsComputablePolyFamily p → ComputablePred fun a => p a = 0
  deriv : Computable₂ SearchProcedure2.partialDerivative
  size : Computable size
  bounded {τ : Type} (c : SearchProcedure2) (v : ℕ → MvPolynomial τ ℤ) : (∀ i, v i = 0 ∨ ∃ t, v i = X t) → Bounded2 (SearchHeights2.size c) (c.val v)
  enumerate : ∃ l : ℕ → List SearchProcedure2, Computable l ∧ ∀ s, ∀ n ≤ s, ∀ H : MvPolynomial (Fin n) ℤ, Bounded2 s H →
    ∃ c ∈ l s, c.val X = rename Fin.val H

structure REPredClosure : Prop where
  comp {α β : Type} [Primcodable α] [Primcodable β] {P : β → Prop} {f : α → β} : REPred P → Computable f →
    REPred fun a => P (f a)
  and {α : Type} [Primcodable α] {P Q : α → Prop} : REPred P → REPred Q → REPred fun a => P a ∧ Q a
  or {α : Type} [Primcodable α] {P Q : α → Prop} : REPred P → REPred Q → REPred fun a => P a ∨ Q a
  ex {α β : Type} [Primcodable α] [Primcodable β] {P : α × β → Prop} : REPred P → REPred fun a => ∃ b, P (a, b)
  all {α β : Type} [Primcodable α] [Primcodable β] {P : α × β → Prop} {l : α → List β} : REPred P → Computable l →
    REPred fun a => ∀ b ∈ l a, P (a, b)
  boundedSearch {α : Type} [Primcodable α] {P : α × ℕ → Prop} {n : α → ℕ} : REPred P → Computable n →
    REPred fun a => ∀ i < n a, P (a, i)
  choice {α β : Type} [Primcodable α] [Primcodable β] {P : α × β → Prop} : REPred P → ∃ f : α →. β, Partrec f ∧
    ∀ a, (∀ b ∈ f a, P (a, b)) ∧ ((∃ b, P (a, b)) → (f a).Dom)
  enumerate2 {α β : Type} [Primcodable α] [Primcodable β] {P : α × β → Prop} : REPred P → (∀ a, ∃ b, P (a, b)) →
    ∃ f : α → β, Computable f ∧ ∀ a, P (a, f a)
  enumeration {β : Type} [Primcodable β] : ∃ t : List β × ℕ → List (List β), Computable t ∧
    ∀ l n w, w ∈ t (l, n) ↔ w.length = n ∧ ∀ b ∈ w, b ∈ l

structure EnumerationClosure : Prop where
  fin {α : Type} [Primcodable α] {n : α → ℕ} : Computable n → IsComputableEnumeration2 fun a (i : Fin (n a)) => (i : ℕ)
  prod {α β γ : Type} [Primcodable α] [Primcodable β] [Primcodable γ] {ι κ : α → Type} [∀ a, Fintype (ι a)]
    [∀ a, Fintype (κ a)] {e : ∀ a, ι a → β} {e' : ∀ a, κ a → γ} : IsComputableEnumeration2 e → IsComputableEnumeration2 e' →
      IsComputableEnumeration2 fun a (p : ι a × κ a) => (e a p.1, e' a p.2)
  pi {α β : Type} [Primcodable α] [Primcodable β] {ι : α → Type} [∀ a, Fintype (ι a)] {e : ∀ a, ι a → β} {n : α → ℕ} :
    Computable n → IsComputableEnumeration2 e → IsComputableEnumeration2 fun a (f : Fin (n a) → ι a) => List.ofFn fun i => e a (f i)
  comp {α β γ : Type} [Primcodable α] [Primcodable β] [Primcodable γ] {ι : α → Type} [∀ a, Fintype (ι a)] {e : ∀ a, ι a → β}
    {f : γ → α} : IsComputableEnumeration2 e → Computable f → IsComputableEnumeration2 fun c => e (f c)

structure DiophantineRelationClosure : Prop where
  comp {α β : Type} [Primcodable α] [Primcodable β] {R : β → _} {f : α → β} {v : α × ℕ → ℕ} : IsDiophantineRel R → Computable f →
    Computable v → IsDiophantineRel fun a x => R (f a) fun i => x (v (a, i))
  pure {α : Type} [Primcodable α] {P : α → Prop} : ComputablePred P → IsDiophantineRel fun a _ => P a
  zero {α : Type} [Primcodable α] {p : α → _} : IsComputablePolyFamily p → IsDecidableDiophantine fun a x => aeval x (p a) = 0
  and {α : Type} [Primcodable α] {R S : α → _} : IsDiophantineRel R → IsDiophantineRel S → IsDiophantineRel fun a x => R a x ∧ S a x
  or {α : Type} [Primcodable α] {R S : α → _} : IsDiophantineRel R → IsDiophantineRel S → IsDiophantineRel fun a x => R a x ∨ S a x
  all {α β : Type} [Primcodable α] [Primcodable β] {R : α × β → _} {l : α → List β} : IsDiophantineRel R → Computable l →
    IsDiophantineRel fun a x => ∀ b ∈ l a, R (a, b) x
  any {α β : Type} [Primcodable α] [Primcodable β] {R : α × β → _} {l : α → List β} : IsDiophantineRel R → Computable l →
    IsDiophantineRel fun a x => ∃ b ∈ l a, R (a, b) x
  ex {α : Type} [Primcodable α] {R : α → (ℕ → ℂ) → (ℕ → ℂ) → Prop} :
    (IsDiophantineRel fun a z => R a (fun i => z (2 * i)) fun i => z (2 * i + 1)) → IsDiophantineRel fun a x => ∃ y, R a x y
  map {α : Type} [Primcodable α] {R : α → _} : IsDiophantineRel R → ∀ a x (σ : ℂ →+* ℂ), R a x → R a (σ ∘ x)

structure DefinableFunctionClosure : Prop where
  comp {α β : Type} [Primcodable α] [Primcodable β] {φ : β → _} {f : α → β} {v : α × ℕ → ℕ} : HasDefinableGraph φ → Computable f →
    Computable v → HasDefinableGraph fun a x => φ (f a) fun i => x (v (a, i))
  var {α : Type} [Primcodable α] {f : α → ℕ} : Computable f → HasDefinableGraph fun a x => x (f a)
  int {α : Type} [Primcodable α] {f : α → ℤ} : Computable f → HasDefinableGraph fun a _ => f a
  val {α : Type} [Primcodable α] {c : α → SearchProcedure2} {φ : α × ℕ → _} : Computable c → HasDefinableGraph φ →
    HasDefinableGraph fun a x => (c a).val fun i => φ (a, i) x
  add {α : Type} [Primcodable α] {φ ψ : α → _} : HasDefinableGraph φ → HasDefinableGraph ψ → HasDefinableGraph fun a x => φ a x + ψ a x
  sub {α : Type} [Primcodable α] {φ ψ : α → _} : HasDefinableGraph φ → HasDefinableGraph ψ → HasDefinableGraph fun a x => φ a x - ψ a x
  mul {α : Type} [Primcodable α] {φ ψ : α → _} : HasDefinableGraph φ → HasDefinableGraph ψ → HasDefinableGraph fun a x => φ a x * ψ a x
  div {α : Type} [Primcodable α] {φ ψ : α → _} : HasDefinableGraph φ → HasDefinableGraph ψ → HasDefinableGraph fun a x => φ a x / ψ a x
  pow {α : Type} [Primcodable α] {φ : α → _} {n : α → ℕ} : HasDefinableGraph φ → Computable n → HasDefinableGraph fun a x => φ a x ^ n a
  ite {α : Type} [Primcodable α] {φ ψ : α → _} {b : α → Prop} [DecidablePred b] : ComputablePred b → HasDefinableGraph φ → HasDefinableGraph ψ →
    HasDefinableGraph fun a x => if b a then φ a x else ψ a x
  cons {α : Type} [Primcodable α] {φ : α → _} {ψ : α × ℕ → _} : HasDefinableGraph φ → HasDefinableGraph ψ →
    HasDefinableGraph fun (p : α × ℕ) x => prepend (φ p.1 x) (fun i => ψ (p.1, i) x) p.2
  pick {α : Type} [Primcodable α] {T : α → List ℕ} {ψ : α × ℕ → _} : Computable T → HasDefinableGraph ψ →
    HasDefinableGraph fun (p : α × ℕ) x => selectCoordinates (T p.1) (fun i => ψ (p.1, i) x) p.2
  sum {α β : Type} [Primcodable α] [Primcodable β] {φ : α × β → _} {l : α → List β} : HasDefinableGraph φ → Computable l →
    HasDefinableGraph fun a x => ((l a).map fun b => φ (a, b) x).sum
  prod {α β : Type} [Primcodable α] [Primcodable β] {φ : α × β → _} {l : α → List β} : HasDefinableGraph φ → Computable l →
    HasDefinableGraph fun a x => ((l a).map fun b => φ (a, b) x).prod
  det {α : Type} [Primcodable α] {n : α → ℕ} {φ : α × ℕ × ℕ → _} : Computable n → HasDefinableGraph φ →
    HasDefinableGraph fun a x => (Matrix.of fun i j : Fin (n a) => φ (a, i, j) x).det
  extend8 {α β : Type} [Primcodable α] [Primcodable β] {ι : α → Type} [∀ a, Fintype (ι a)] {e : ∀ a, ι a → β}
    {φ : α × β → _} : IsComputableEnumeration2 e → HasDefinableGraph φ →
      (HasDefinableGraph fun a x => ∑ i, φ (a, e a i) x) ∧ HasDefinableGraph fun a x => ∏ i, φ (a, e a i) x
  eq {α : Type} [Primcodable α] {φ ψ : α → _} : HasDefinableGraph φ → HasDefinableGraph ψ → IsDecidableDiophantine fun a x => φ a x = ψ a x
  not {α : Type} [Primcodable α] {R : α → _} : IsDecidableDiophantine R → IsDecidableDiophantine fun a x => ¬ R a x
  and {α : Type} [Primcodable α] {R S : α → _} : IsDecidableDiophantine R → IsDecidableDiophantine S → IsDecidableDiophantine fun a x => R a x ∧ S a x
  or {α : Type} [Primcodable α] {R S : α → _} : IsDecidableDiophantine R → IsDecidableDiophantine S → IsDecidableDiophantine fun a x => R a x ∨ S a x
  preimage3 {α β : Type} [Primcodable α] [Primcodable β] {R : α × β → _} {l : α → List β} : IsDecidableDiophantine R → Computable l →
    (IsDecidableDiophantine fun a x => ∀ b ∈ l a, R (a, b) x) ∧ IsDecidableDiophantine fun a x => ∃ b ∈ l a, R (a, b) x
  below {α : Type} [Primcodable α] {R : α × ℕ → _} {n : α → ℕ} : IsDecidableDiophantine R → Computable n →
    (IsDecidableDiophantine fun a x => ∀ i < n a, R (a, i) x) ∧ IsDecidableDiophantine fun a x => ∃ i < n a, R (a, i) x
  finiteUnion {α β : Type} [Primcodable α] [Primcodable β] {ι : α → Type} [∀ a, Fintype (ι a)] {e : ∀ a, ι a → β}
    {R : α × β → _} : IsComputableEnumeration2 e → IsDiophantineRel R →
      (IsDiophantineRel fun a x => ∀ i, R (a, e a i) x) ∧ IsDiophantineRel fun a x => ∃ i, R (a, e a i) x

def CommonDenominatorBound2 : Prop := ∀ (E : List SearchProcedure2) (T : List ℕ), (∀ x, HasAuxiliarySolution E x → ¬ SelectedAlgebraicIndependent T x) →
  ∃ D : SearchProcedure2, D.val (selectCoordinates (List.range T.length) (X : ℕ → MvPolynomial ℕ ℤ)) ≠ 0 ∧ ∀ x, HasAuxiliarySolution E x → D.val (selectCoordinates T x) = 0

def EmptinessSemidecidable : Prop := ∀ (α : Type) [Primcodable α] (R : α → (ℕ → ℂ) → Prop), IsDiophantineRel R →
  (REPred fun a => ∀ x, ¬ R a x) ∧ ∀ T : α → List ℕ, Computable T → REPred fun a => ∀ x, R a x → ¬ SelectedAlgebraicIndependent (T a) x

def PolyClosureStep : Prop := SignedPolynomialCorrectness → REPredClosure → PolyFamilyClosure

def RelationClosureStep : Prop := SignedPolynomialCorrectness → PolyFamilyClosure → DiophantineRelationClosure

def FunctionClosureStep : Prop := SignedPolynomialCorrectness → PolyFamilyClosure → DiophantineRelationClosure → DefinableFunctionClosure

def CommonDenominatorStep : Prop := SignedPolynomialCorrectness → CommonDenominatorBound2

def EmptinessStep : Prop := SignedPolynomialCorrectness → PolyFamilyClosure → REPredClosure → DiophantineRelationClosure → DefinableFunctionClosure → CommonDenominatorBound2 → EmptinessSemidecidable

end ArithmeticCore.SearchHeights2
