/- Reading edition
States and proves that distinct irreducible components of a scheme smooth over a field are
disjoint, arguing by contradiction from a hypothetical common point of two components.
-/

import Mathlib
import R.AdditionalResults.S.SmoothSchemeStalksAndComponents
import R.AdditionalResults.I.IrreducibleComponentsDisjointness

universe u

open CategoryTheory AlgebraicGeometry

namespace SchemeGeometry

def SmoothComponentsDisjoint : Prop :=
  ∀ (k : Type u) [Field k] (X : Scheme.{u}) (p : X ⟶ Spec (CommRingCat.of k)),
    AlgebraicGeometry.Smooth p →
    ∀ C₁ ∈ irreducibleComponents ↥X, ∀ C₂ ∈ irreducibleComponents ↥X,
      C₁ ≠ C₂ → Disjoint C₁ C₂

theorem smooth_components_disjoint : SmoothComponentsDisjoint.{u} := by
  intro k _ X p hp C₁ h₁ C₂ h₂ hNonzero
  have : AlgebraicGeometry.Smooth p := hp
  rw [Set.disjoint_left]
  intro x hx₁ hx₂
  exact hNonzero
    (components_eq_of_common_point X
      (fun y => domain_stalk_of_smooth_over_field p y) h₁ h₂ hx₁ hx₂)

end SchemeGeometry
