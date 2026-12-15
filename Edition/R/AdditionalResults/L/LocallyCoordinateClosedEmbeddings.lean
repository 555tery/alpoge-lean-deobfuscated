/- Reading edition
Defines when a morphism's kernel is locally, near each image point, the ideal of exactly c
coordinates in some étale chart over a field, with an unfolding lemma.
-/

import Mathlib
import R.AdditionalResults.E.EtaleCoordinatesForNormalCrossings

universe u

open CategoryTheory AlgebraicGeometry

noncomputable section

namespace SchemeGeometry

def IsLocallyCoordinateSubspace {X X' : Scheme.{u}} {k : Type u} [Field k]
    (p : X' ⟶ Spec (CommRingCat.of k)) (τ : X ⟶ X') (c : ℕ) : Prop :=
  ∀ x : X, ∃ (U : X'.Opens) (_ : τ.base x ∈ U) (m : ℕ) (ch : JacobianChart p U m)
    (S : Finset (Fin m)), S.card = c ∧ restrictIdeal2 τ.ker U = ch.coordinateIdeal S

theorem isLocallyCoordinateSubspace_iff {X X' : Scheme.{u}} {k : Type u} [Field k]
    (p : X' ⟶ Spec (CommRingCat.of k)) (τ : X ⟶ X') (c : ℕ) :
    IsLocallyCoordinateSubspace p τ c ↔
      ∀ x : X, ∃ (U : X'.Opens) (_ : τ.base x ∈ U) (m : ℕ) (ch : JacobianChart p U m)
        (S : Finset (Fin m)), S.card = c ∧ restrictIdeal2 τ.ker U = ch.coordinateIdeal S :=
  Iff.rfl

end SchemeGeometry
