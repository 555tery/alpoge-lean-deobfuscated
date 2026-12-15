/- Reading edition
Defines finite rank maps, their traces, almost inverse pairs, a Tate-style relative trace,
the Mumford coefficient 6n²−6n+1, Laurent coordinate systems with polar parts, and the
Virasoro-type cocycle.
-/

import Mathlib

noncomputable section

namespace ArithmeticCore.ValuedFunctionFields.Conjugation

open Module
open scoped Classical

variable {k A V B ι : Type} [Field k] [AddCommGroup A] [Module k A] [AddCommGroup V] [Module k V] {r : ℕ}

def IsFiniteRank2 (E : A →ₗ[k] V) : Prop := Module.Finite k (LinearMap.range E)

def finiteTrace (E : End k A) : k :=
  LinearMap.trace k (LinearMap.range E) (E.restrict fun x _ => LinearMap.mem_range_self E x)

def IsAlmostInverse (p : A →ₗ[k] V) (s : V →ₗ[k] A) : Prop := IsFiniteRank2 (.id - s ∘ₗ p) ∧ IsFiniteRank2 (.id - p ∘ₗ s)

def tateTrace (p : A →ₗ[k] V) (s : V →ₗ[k] A) (T : End k A) (U : End k V) : k :=
  finiteTrace ((.id - s ∘ₗ p) ∘ₗ T) + finiteTrace (p ∘ₗ T ∘ₗ s - U)

def negativeSucc (j : ℕ) : ℤ := -((j : ℤ) + 1)

def mumfordCoeff (n : ℤ) : ℤ := 6 * n ^ 2 - 6 * n + 1

variable (k A B) in
structure Scheme2 where
  c : B → ℤ → A →ₗ[k] k
  t : B → ℤ → A
  fin : ∀ f, (Function.support fun x : B × ℕ => c x.1 (negativeSucc x.2) f).Finite
  dual : ∀ β i j, c β i (t β j) = if i = j then 1 else 0

namespace Scheme2
variable (Y : Scheme2 k A B)

def coordinateForm : A →ₗ[k] B × ℕ →₀ k where
  toFun f := .ofSupportFinite _ (Y.fin f)
  map_add' f g := by ext x; simp [Finsupp.ofSupportFinite_coe]
  map_smul' a f := by ext x; simp [Finsupp.ofSupportFinite_coe]

theorem polarPart_apply (f : A) (x : B × ℕ) : Y.coordinateForm f x = Y.c x.1 (negativeSucc x.2) f := rfl

def G (β : B) (i : ℤ) (f : A) : Prop := ∀ l < i, Y.c β l f = 0

def m (T : End k A) (β : B) (j l : ℤ) : k := Y.c β j (T (Y.t β l))

def blockDiagonalEndomorphism (T : End k A) : End k (B × ℕ →₀ k) :=
  Finsupp.linearCombination k fun x => (Y.coordinateForm (T (Y.t x.1 (negativeSucc x.2)))).filter fun y => y.1 = x.1

def localContribution2 (s : (B × ℕ →₀ k) →ₗ[k] A) (T : End k A) : k := tateTrace Y.coordinateForm s T (Y.blockDiagonalEndomorphism T)

def HasBoundedShift (T : End k A) (D : Finset B) (N : ℕ) : Prop :=
  (∀ β i f, Y.G β i f → Y.G β (i - N) (T f)) ∧ ∀ β ∉ D, ∀ f, Y.G β 0 f → Y.G β 0 (T f)

structure LocalCompatibility (n : ℤ) (T : End k A) (α : B → ℤ → k) : Prop where
  hExistsBound6 : ∃ D N, Y.HasBoundedShift T D N
  entry : ∀ β j l, Y.m T β j l = α β (j - l + 1) * ((l + n * (j - l + 1) : ℤ) : k)
  fin : (Function.support fun x : B × ℕ => α x.1 (negativeSucc x.2)).Finite

structure FiniteWitnessCondition (n : ℤ) (support7 : Finset B) (Γ : Submodule k A) (π : ι → B) (D : Finset ι) (e : ι → ℕ → A)
    (q : Fin r → A) : Prop where
  pos : 1 ≤ n
  inj : Set.InjOn π D
  off : ∀ x ∈ D, π x ∉ support7
  low : ∀ f, (∀ β ∈ support7, Y.G β (1 - n) f) → f ∈ Γ
  up : ∀ f ∈ Γ, ∀ β ∈ support7, Y.G β (-n) f
  free : LinearIndependent k q
  span : ∀ f, f ∈ Submodule.span k (Set.range q) ↔ f ∈ Γ ∧ ∀ β ∉ support7, Y.G β 0 f
  pole : ∀ x ∈ D, ∀ j, e x j ∈ Γ ∧ ∀ β ∉ support7, ∀ i, Y.c β (negativeSucc i) (e x j) = if β = π x ∧ i = j then 1 else 0
  approx : ∀ v : B × ℕ →₀ k, ∃ f, ∀ y : B × ℕ, y.1 ∉ D.image π → Y.coordinateForm f y = v y

end Scheme2

def cubicAlternatingPairing (α α' : B → ℤ → k) : k := ∑ᶠ x : B × ℕ,
  ((x.2 : k) ^ 3 - x.2) * (α x.1 (1 - x.2) * α' x.1 (1 + x.2) - α' x.1 (1 - x.2) * α x.1 (1 + x.2))

def IsTraceDecomposition (c : ι → ℤ → A → k) (T : A → A) (n : ℤ) (a : ι → k) (D : Finset ι) (N : ℕ) (e : ι → ℕ → A)
    (q : Fin r → A) (τ : k) : Prop := ∃ m : Matrix (Fin r) (Fin r) k,
  (∀ i, T (q i) = ∑ j, m i j • q j + ∑ x ∈ D, ∑ j ∈ Finset.range N, c x (negativeSucc j) (T (q i)) • e x j) ∧
    τ = m.trace + ∑ x ∈ D, ∑ j ∈ Finset.range N, (c x (negativeSucc j) (T (e x j)) - a x * ((negativeSucc j + n : ℤ) : k))

def IsBasisOf (k : Type) {A : Type} [Field k] [AddCommGroup A] [Module k A] {r : ℕ} (q : Fin r → A)
    (W : Submodule k A) : Prop := LinearIndependent k q ∧ Submodule.span k (Set.range q) = W

end ArithmeticCore.ValuedFunctionFields.Conjugation
