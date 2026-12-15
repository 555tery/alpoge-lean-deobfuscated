/- Reading edition
Defines closed sets as common zero loci, irreducible subvarieties, chain dimension, defect
relative to special sets, optimal and atypical subvarieties, and the abstract finiteness
statement packaging the Zilber–Pink conclusion.
-/

import Mathlib

set_option autoImplicit false
noncomputable section
namespace Siegel4.Uniformity2

section
variable {A : Type} (X : Set A) (𝓕 : Set (A → ℂ)) (SpecialSet2 : Set A → Prop)

def Closed2 (W : Set A) : Prop := ∃ T ⊆ 𝓕, W = {p ∈ X | ∀ f ∈ T, f p = 0}
def Subvariety2 (W : Set A) : Prop :=
  Closed2 X 𝓕 W ∧ W.Nonempty ∧ ∀ Y Z, Closed2 X 𝓕 Y → Closed2 X 𝓕 Z → W ⊆ Y ∪ Z → W ⊆ Y ∨ W ⊆ Z
def chains2 (W : Set A) : Set ℕ :=
  {n | ∃ c : Fin (n + 1) → Set A, StrictMono c ∧ ∀ i, Subvariety2 X 𝓕 (c i) ∧ c i ⊆ W}
def dim (W : Set A) : ℕ := sSup (chains2 X 𝓕 W)
def sectionMassDefect (W : Set A) : ℤ := (sInf {n | ∃ S, SpecialSet2 S ∧ W ⊆ S ∧ dim X 𝓕 S = n} : ℕ) - (dim X 𝓕 W : ℤ)
def Optimal2 (V W : Set A) : Prop := Subvariety2 X 𝓕 W ∧ W ⊆ V ∧
  ∀ W', Subvariety2 X 𝓕 W' → W ⊂ W' → W' ⊆ V → sectionMassDefect X 𝓕 SpecialSet2 W < sectionMassDefect X 𝓕 SpecialSet2 W'
def Atypical2 (S V W : Set A) : Prop :=
  ∃ T, SpecialSet2 T ∧ T ⊆ S ∧ Maximal (fun Y => Subvariety2 X 𝓕 Y ∧ Y ⊆ V ∩ T) W ∧
    dim X 𝓕 V + dim X 𝓕 T < dim X 𝓕 W + dim X 𝓕 S
def OptFinite2 : Prop := ∀ V, Subvariety2 X 𝓕 V → {W | Optimal2 X 𝓕 SpecialSet2 V W}.Finite
def AtypFinite2 : Prop :=
  ∀ S V, SpecialSet2 S → Subvariety2 X 𝓕 V → V ⊆ S → ∃ 𝒬 : Set (Set A), 𝒬.Finite ∧
    (∀ Q ∈ 𝒬, Atypical2 X 𝓕 SpecialSet2 S V Q) ∧ ∀ W, Atypical2 X 𝓕 SpecialSet2 S V W → ∃ Q ∈ 𝒬, W ⊆ Q
def hull2 (R : A → A → Prop) (D : Set A) : Set A := {q | ∃ p ∈ D, R p q}
def ZilberPinkHolds2 (R : A → A → Prop) (N : ℕ) : Prop :=
  ((∀ p ∈ X, Subvariety2 X 𝓕 (hull2 R {p})) ∧ (∀ W, Closed2 X 𝓕 W → hull2 R W = W) ∧
    (∀ S, SpecialSet2 S → Subvariety2 X 𝓕 S) ∧ IsGreatest (chains2 X 𝓕 X) N ∧
    ∀ W, Subvariety2 X 𝓕 W → ∃ S, IsLeast {S | SpecialSet2 S ∧ W ⊆ S} S) ∧
  OptFinite2 X 𝓕 SpecialSet2 ∧ AtypFinite2 X 𝓕 SpecialSet2
end

end Siegel4.Uniformity2
