/- Reading edition
Defines a morphism retaining the first affine coordinates and using prescribed sections
for the rest, computes its coordinate pullbacks, and formulates a smooth presentation
condition.
-/

import Mathlib
import R.AdditionalResults.A.AffineSpaceCoordinateExtensions
import R.AdditionalResults.A.AffineSpaceCoordinateProducts
import R.AdditionalResults.F.FunctorialResolutionByBlowupTowers

universe u

open CategoryTheory AlgebraicGeometry TopologicalSpace

noncomputable section

namespace SchemeGeometry

def coordinateEquationMap (k : Type u) [Field k] (M n q : ℕ)
    (F : Fin q →
      ↑((affineSpaceOverField k (ULift.{u, 0} (Fin M ⊕ Fin n))).presheaf.obj (Opposite.op ⊤)))
    (D : (affineSpaceOverField k (ULift.{u, 0} (Fin M ⊕ Fin n))).Opens) :
    D.toScheme ⟶ affineSpaceOverField k (ULift.{u, 0} (Fin M ⊕ Fin q)) :=
  AffineSpace.homOfVector
    (D.ι ≫ affineSpaceProjection k (ULift.{u, 0} (Fin M ⊕ Fin n)))
    (fun i =>
      Sum.elim
        (fun a : Fin M =>
          (ConcreteCategory.hom (Scheme.Hom.appTop D.ι))
            (AffineSpace.coord (Spec (CommRingCat.of k))
              (ULift.up (Sum.inl a) : ULift.{u, 0} (Fin M ⊕ Fin n))))
        (fun j : Fin q => (ConcreteCategory.hom (Scheme.Hom.appTop D.ι)) (F j))
        i.down)

theorem coordinate_equation_map_def (k : Type u) [Field k] (M n q : ℕ)
    (F : Fin q →
      ↑((affineSpaceOverField k (ULift.{u, 0} (Fin M ⊕ Fin n))).presheaf.obj (Opposite.op ⊤)))
    (D : (affineSpaceOverField k (ULift.{u, 0} (Fin M ⊕ Fin n))).Opens) :
    coordinateEquationMap k M n q F D =
      AffineSpace.homOfVector
        (D.ι ≫ affineSpaceProjection k (ULift.{u, 0} (Fin M ⊕ Fin n)))
        (fun i =>
          Sum.elim
            (fun a : Fin M =>
              (ConcreteCategory.hom (Scheme.Hom.appTop D.ι))
                (AffineSpace.coord (Spec (CommRingCat.of k))
                  (ULift.up (Sum.inl a) : ULift.{u, 0} (Fin M ⊕ Fin n))))
            (fun j : Fin q => (ConcreteCategory.hom (Scheme.Hom.appTop D.ι)) (F j))
            i.down) :=
  rfl

theorem coordinate_equation_map_projection (k : Type u) [Field k] (M n q : ℕ)
    (F : Fin q →
      ↑((affineSpaceOverField k (ULift.{u, 0} (Fin M ⊕ Fin n))).presheaf.obj (Opposite.op ⊤)))
    (D : (affineSpaceOverField k (ULift.{u, 0} (Fin M ⊕ Fin n))).Opens) :
    coordinateEquationMap k M n q F D ≫ affineSpaceProjection k (ULift.{u, 0} (Fin M ⊕ Fin q)) =
      D.ι ≫ affineSpaceProjection k (ULift.{u, 0} (Fin M ⊕ Fin n)) := by
  simp [coordinateEquationMap]

theorem coordinate_equation_map_appTop_inl (k : Type u) [Field k] (M n q : ℕ)
    (F : Fin q →
      ↑((affineSpaceOverField k (ULift.{u, 0} (Fin M ⊕ Fin n))).presheaf.obj (Opposite.op ⊤)))
    (D : (affineSpaceOverField k (ULift.{u, 0} (Fin M ⊕ Fin n))).Opens) (a : Fin M) :
    (ConcreteCategory.hom (Scheme.Hom.appTop (coordinateEquationMap k M n q F D)))
        (AffineSpace.coord (Spec (CommRingCat.of k))
          (ULift.up (Sum.inl a) : ULift.{u, 0} (Fin M ⊕ Fin q))) =
      (ConcreteCategory.hom (Scheme.Hom.appTop D.ι))
        (AffineSpace.coord (Spec (CommRingCat.of k))
          (ULift.up (Sum.inl a) : ULift.{u, 0} (Fin M ⊕ Fin n))) := by
  simp [coordinateEquationMap]

theorem coordinate_equation_map_appTop_inr (k : Type u) [Field k] (M n q : ℕ)
    (F : Fin q →
      ↑((affineSpaceOverField k (ULift.{u, 0} (Fin M ⊕ Fin n))).presheaf.obj (Opposite.op ⊤)))
    (D : (affineSpaceOverField k (ULift.{u, 0} (Fin M ⊕ Fin n))).Opens) (j : Fin q) :
    (ConcreteCategory.hom (Scheme.Hom.appTop (coordinateEquationMap k M n q F D)))
        (AffineSpace.coord (Spec (CommRingCat.of k))
          (ULift.up (Sum.inr j) : ULift.{u, 0} (Fin M ⊕ Fin q))) =
      (ConcreteCategory.hom (Scheme.Hom.appTop D.ι)) (F j) := by
  simp [coordinateEquationMap]

def SmoothAffinePresentationHypothesis : Prop :=
  ∀ (k : Type u) [Field k] [CharZero k] (X Y A : Scheme.{u})
    (xToSpec2 : X ⟶ Spec (CommRingCat.of k)) (hDimY : Y ⟶ Spec (CommRingCat.of k))
    (ambientMap2 : A ⟶ Spec (CommRingCat.of k)) [IsAffine A] [Smooth ambientMap2]
    [LocallyOfFiniteType ambientMap2] [QuasiCompact ambientMap2]
    (i : X ⟶ A) [IsClosedImmersion i], i ≫ ambientMap2 = xToSpec2 →
    ∀ (M : ℕ) (ρ : A ⟶ affineSpaceOverField k (ULift.{u, 0} (Fin M))) [IsClosedImmersion ρ],
      ρ ≫ affineSpaceProjection k (ULift.{u, 0} (Fin M)) = ambientMap2 →
    ∀ (r : ℕ) (h : Y ⟶ X) [SmoothOfRelativeDimension r h], h ≫ xToSpec2 = hDimY →
    ∀ y : Y,
      ∃ (V : Y.Opens) (_ : y ∈ V) (_ : IsAffineOpen V)
        (A' : Scheme.{u}) (aPrimeToSpec : A' ⟶ Spec (CommRingCat.of k)),
        IsAffine A' ∧ Smooth aPrimeToSpec ∧ LocallyOfFiniteType aPrimeToSpec ∧ QuasiCompact aPrimeToSpec ∧
        ∃ g : A' ⟶ A, Smooth g ∧ g ≫ ambientMap2 = aPrimeToSpec ∧
          ∃ j : V.toScheme ⟶ A', IsClosedImmersion j ∧
            IsPullback j (V.ι ≫ h) g i ∧
            ∃ (n q : ℕ), n = q + r ∧
              ∃ σ : A' ⟶ affineSpaceOverField k (ULift.{u, 0} (Fin M ⊕ Fin n)),
                IsClosedImmersion σ ∧
                σ ≫ affineSumLeftProjection k M n = g ≫ ρ ∧
                ∃ (F : Fin q →
                    ↑((affineSpaceOverField k (ULift.{u, 0} (Fin M ⊕ Fin n))).presheaf.obj
                      (Opposite.op ⊤)))
                  (Δ : ↑((affineSpaceOverField k (ULift.{u, 0} (Fin M ⊕ Fin n))).presheaf.obj
                      (Opposite.op ⊤))),
                  RingHom.ker (CommRingCat.Hom.hom (Scheme.Hom.appTop σ)) =
                      Ideal.map (CommRingCat.Hom.hom (Scheme.Hom.appTop (affineSumLeftProjection k M n)))
                        (RingHom.ker (CommRingCat.Hom.hom (Scheme.Hom.appTop ρ))) ⊔
                      Ideal.span (Set.range F) ∧
                  σ ⁻¹ᵁ ((affineSpaceOverField k (ULift.{u, 0} (Fin M ⊕ Fin n))).basicOpen Δ) = ⊤ ∧
                  Smooth (coordinateEquationMap k M n q F
                    ((affineSpaceOverField k (ULift.{u, 0} (Fin M ⊕ Fin n))).basicOpen Δ))

end SchemeGeometry

end
