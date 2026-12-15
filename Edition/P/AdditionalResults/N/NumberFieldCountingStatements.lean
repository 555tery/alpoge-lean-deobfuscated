/- Reading edition
Defines finite-degree subfields of the algebraic closure of ℚ and states counting bounds
for number fields by discriminant, ramified primes, and Galois index, plus a bound for
l-torsion in class groups.
-/

module
public import Mathlib.NumberTheory.NumberField.ClassNumber
public import Mathlib.NumberTheory.NumberField.Discriminant.Basic
public import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure
public import Mathlib.GroupTheory.Perm.Cycle.Type

@[expose] public section

noncomputable section
namespace CountingFields2
open NumberField Module

abbrev EmbeddedNumberField : Type := {K : IntermediateField ℚ (AlgebraicClosure ℚ) // FiniteDimensional ℚ K}

instance (K : EmbeddedNumberField) : NumberField K.1 := @NumberField.mk _ _ inferInstance K.2

def FiniteWithCardAtMost (S : Set EmbeddedNumberField) (x : ℝ) : Prop := S.Finite ∧ (S.ncard : ℝ) ≤ x

def UnramifiedOutside : Prop := ∀ d : ℕ, ∀ ε > (0 : ℝ), ∃ C : ℝ, ∀ m : ℕ, 0 < m →
  FiniteWithCardAtMost {K | finrank ℚ K.1 = d ∧ ∀ p : ℕ, p.Prime → (p : ℤ) ∣ discr K.1 → p ∣ m} (C * (m : ℝ) ^ ε)

def DiscriminantMultiplicity : Prop := ∀ d : ℕ, ∀ ε > (0 : ℝ), ∃ C : ℝ, ∀ D : ℕ, 0 < D →
  FiniteWithCardAtMost {K | finrank ℚ K.1 = d ∧ (discr K.1).natAbs = D} (C * (D : ℝ) ^ ε)

def DiscriminantFiberSum : Prop := ∀ d : ℕ, ∀ ε > (0 : ℝ), ∃ C : ℝ, ∀ X : ℝ, 1 ≤ X →
  FiniteWithCardAtMost {K | finrank ℚ K.1 = d ∧ |(discr K.1 : ℝ)| ≤ X} (C * X ^ (1 + ε))

open Classical in
def index (K : EmbeddedNumberField) (σ : AlgebraicClosure ℚ ≃ₐ[ℚ] AlgebraicClosure ℚ) : ℕ :=
  (Multiset.map (· - 1) (Equiv.Perm.cycleType (α := K.1 →ₐ[ℚ] AlgebraicClosure ℚ)
    (AlgEquiv.arrowCongr AlgEquiv.refl σ))).sum

def MalleUpper : Prop := ∀ d a : ℕ, 0 < a → ∀ ε > (0 : ℝ), ∃ C : ℝ, ∀ X : ℝ, 1 ≤ X →
  FiniteWithCardAtMost {K | finrank ℚ K.1 = d ∧ |(discr K.1 : ℝ)| ≤ X ∧ ∀ σ, index K σ = 0 ∨ a ≤ index K σ}
    (C * X ^ (1 / (a : ℝ) + ε))

def ClassGroupTorsion2 : Prop := ∀ d l : ℕ, 0 < l → ∀ ε > (0 : ℝ), ∃ C : ℝ,
  ∀ (K : Type) [Field K] [NumberField K], finrank ℚ K = d →
    (Nat.card {c : ClassGroup (𝓞 K) // c ^ l = 1} : ℝ) ≤ C * |(discr K : ℝ)| ^ ε

end CountingFields2
