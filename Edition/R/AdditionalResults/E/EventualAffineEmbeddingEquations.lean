/- Reading edition
Defines a condition requiring closed embeddings into affine space of dimension M + N with
c + (N − r) smooth local equations for all sufficiently large N.
-/

import Mathlib
import R.AdditionalResults.A.AffineSpaceCoordinateExtensions
import R.AdditionalResults.S.SmoothLocalEquationsCriterion

universe u

open CategoryTheory AlgebraicGeometry

noncomputable section

namespace SchemeGeometry

def EventualAffineEmbeddingProperty : Prop :=
  ∀ (k : Type u) [Field k] [CharZero k] (X Y A : Scheme.{u})
    (xToSpec : X ⟶ Spec (CommRingCat.of k)) (hDimY : Y ⟶ Spec (CommRingCat.of k))
    (aToSpec : A ⟶ Spec (CommRingCat.of k)) [IsAffine A] [Smooth aToSpec]
    [LocallyOfFiniteType aToSpec] [QuasiCompact aToSpec]
    (i : X ⟶ A) [IsClosedImmersion i], i ≫ aToSpec = xToSpec →
    ∀ (M c : ℕ) (ρ : A ⟶ affineSpaceOverField k (ULift.{u} (Fin M))) [IsClosedImmersion ρ],
      ρ ≫ affineSpaceProjection k (ULift.{u} (Fin M)) = aToSpec →
      HasSmoothLocalEquations (affineSpaceProjection k (ULift.{u} (Fin M))) ρ c →
    ∀ (r : ℕ) (h : Y ⟶ X) [SmoothOfRelativeDimension r h], h ≫ xToSpec = hDimY →
    ∀ y : Y,
      ∃ (V : Y.Opens) (_ : y ∈ V) (_ : IsAffineOpen V)
        (A' : Scheme.{u}) (aPrimeToSpec : A' ⟶ Spec (CommRingCat.of k)),
        IsAffine A' ∧ Smooth aPrimeToSpec ∧ LocallyOfFiniteType aPrimeToSpec ∧ QuasiCompact aPrimeToSpec ∧
        ∃ g : A' ⟶ A, Smooth g ∧ g ≫ aToSpec = aPrimeToSpec ∧
          ∃ j : V.toScheme ⟶ A', IsClosedImmersion j ∧
            IsPullback j (V.ι ≫ h) g i ∧
            ∃ N₀ : ℕ, r ≤ N₀ ∧ ∀ N : ℕ, N₀ ≤ N →
              ∃ σ : A' ⟶ affineSpaceOverField k (ULift.{u} (Fin (M + N))),
                IsClosedImmersion σ ∧
                σ ≫ affineSpaceProjection k (ULift.{u} (Fin (M + N))) = aPrimeToSpec ∧
                HasSmoothLocalEquations
                  (affineSpaceProjection k (ULift.{u} (Fin (M + N)))) σ (c + (N - r))

end SchemeGeometry

end
