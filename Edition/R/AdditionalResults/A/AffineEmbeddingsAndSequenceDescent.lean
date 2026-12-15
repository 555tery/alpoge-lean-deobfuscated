/- Reading edition
Formulates affine embedding and stabilization properties, then defines compatibility and
étale descent conditions for blowup sequences assigned to reduced affine schemes.
-/

import Mathlib
import R.AdditionalResults.B.BlowupSequenceComparisonRelations
import R.AdditionalResults.A.AffineSpaceCoordinateExtensions
import R.AdditionalResults.E.EtaleCoordinatesForNormalCrossings
import R.AdditionalResults.F.FunctorialResolutionByBlowupTowers

universe u

open CategoryTheory AlgebraicGeometry TopologicalSpace

noncomputable section

namespace SchemeGeometry

def AffineEmbeddingAvoidingComponents : Prop :=
  ∀ (k : Type u) [Field k] (Y : Scheme.{u}) [AlgebraicGeometry.IsAffine Y]
    (p : Y ⟶ Spec (CommRingCat.of k)) [AlgebraicGeometry.LocallyOfFiniteType p],
    ∃ (n : ℕ) (e : Y ⟶ affineSpaceOverField k (ULift.{u} (Fin n))),
      AlgebraicGeometry.IsClosedImmersion e ∧ SupportContainsNoComponent e.ker ∧
        e ≫ affineSpaceProjection k (ULift.{u} (Fin n)) = p

def AffineSpaceEmptyBoundarySNC : Prop :=
  ∀ (k : Type u) [Field k] (n : ℕ),
    IsSimpleNormalCrossings (affineSpaceProjection k (ULift.{u} (Fin n)))
      ([] : List (affineSpaceOverField k (ULift.{u} (Fin n))).IdealSheafData)

def AffineSpaceProjectionSmooth : Prop :=
  ∀ (k : Type u) [Field k] (n : ℕ),
    AlgebraicGeometry.Smooth (affineSpaceProjection k (ULift.{u} (Fin n)))

def StableAffineEmbeddingEquivalence : Prop :=
  ∀ (k : Type u) [Field k] (Y : Scheme.{u}) [AlgebraicGeometry.IsAffine Y]
    (p : Y ⟶ Spec (CommRingCat.of k)) [AlgebraicGeometry.LocallyOfFiniteType p] (n m : ℕ)
    (e₁ : Y ⟶ affineSpaceOverField k (ULift.{u} (Fin n)))
    [AlgebraicGeometry.IsClosedImmersion e₁]
    (e₂ : Y ⟶ affineSpaceOverField k (ULift.{u} (Fin m)))
    [AlgebraicGeometry.IsClosedImmersion e₂],
    e₁ ≫ affineSpaceProjection k (ULift.{u} (Fin n)) = p →
    e₂ ≫ affineSpaceProjection k (ULift.{u} (Fin m)) = p →
    ∃ Φ : affineSpaceOverField k (ULift.{u} (Fin n ⊕ Fin m)) ≅
            affineSpaceOverField k (ULift.{u} (Fin n ⊕ Fin m)),
      Φ.hom ≫ affineSpaceProjection k (ULift.{u} (Fin n ⊕ Fin m)) =
          affineSpaceProjection k (ULift.{u} (Fin n ⊕ Fin m)) ∧
        AffineSpace.homOfVector p (leftBlockCoords n m e₁) ≫ Φ.hom =
          AffineSpace.homOfVector p (rightBlockCoords n m e₂)

abbrev AffineBlowupSequenceRule : Type (u + 1) :=
  ∀ (k : Type u) [Field k] [CharZero k] (Y : Scheme.{u})
    (p : Y ⟶ Spec (CommRingCat.of k)) [AlgebraicGeometry.LocallyOfFiniteType p]
    [AlgebraicGeometry.QuasiCompact p] [AlgebraicGeometry.IsReduced Y]
    [AlgebraicGeometry.IsAffine Y], BlowupSequence2 Y

def AffineOpenImmersionCompatibility (R : AffineBlowupSequenceRule.{u}) : Prop :=
  ∀ (k : Type u) [Field k] [CharZero k] (Y V : Scheme.{u})
    (hDimY : Y ⟶ Spec (CommRingCat.of k)) (hDimV : V ⟶ Spec (CommRingCat.of k))
    [AlgebraicGeometry.LocallyOfFiniteType hDimY] [AlgebraicGeometry.QuasiCompact hDimY]
    [AlgebraicGeometry.IsReduced Y] [AlgebraicGeometry.IsAffine Y]
    [AlgebraicGeometry.LocallyOfFiniteType hDimV] [AlgebraicGeometry.QuasiCompact hDimV]
    [AlgebraicGeometry.IsReduced V] [AlgebraicGeometry.IsAffine V]
    (φ : V ⟶ Y) [AlgebraicGeometry.IsOpenImmersion φ],
    φ ≫ hDimY = hDimV → isPullbackAfterOmittingEmptyCenters φ (R k V hDimV) (R k Y hDimY)

def AffineEtaleCoverCompatibility (R : AffineBlowupSequenceRule.{u}) : Prop :=
  ∀ (k : Type u) [Field k] [CharZero k] (Y W : Scheme.{u})
    (hDimY : Y ⟶ Spec (CommRingCat.of k)) (structW : W ⟶ Spec (CommRingCat.of k))
    [AlgebraicGeometry.LocallyOfFiniteType hDimY] [AlgebraicGeometry.QuasiCompact hDimY]
    [AlgebraicGeometry.IsReduced Y] [AlgebraicGeometry.IsAffine Y]
    [AlgebraicGeometry.LocallyOfFiniteType structW] [AlgebraicGeometry.QuasiCompact structW]
    [AlgebraicGeometry.IsReduced W] [AlgebraicGeometry.IsAffine W]
    (φ : W ⟶ Y) [AlgebraicGeometry.Etale φ],
    φ ≫ hDimY = structW → (∀ y : ↥Y, ∃ w : ↥W, φ.base w = y) →
    IsSequencePullback φ (R k W structW) (R k Y hDimY)

def IsFieldExtensionCompatible (R : AffineBlowupSequenceRule.{u}) : Prop :=
  ∀ (k : Type u) [Field k] [CharZero k] (Y : Scheme.{u})
    (p : Y ⟶ Spec (CommRingCat.of k)) [AlgebraicGeometry.LocallyOfFiniteType p]
    [AlgebraicGeometry.QuasiCompact p] [AlgebraicGeometry.IsReduced Y]
    [AlgebraicGeometry.IsAffine Y] (K : Type u) [Field K] [CharZero K] [Algebra k K]
    [AlgebraicGeometry.IsReduced (baseChange2 p K)]
    [AlgebraicGeometry.IsAffine (baseChange2 p K)],
    IsSequencePullback (baseChangeProjection p K)
      (R K (baseChange2 p K) (baseChangeStructureMap p K)) (R k Y p)

def IsEtaleDescentOfAffineRule (R : AffineBlowupSequenceRule.{u}) (k : Type u) [Field k] [CharZero k] (Y : Scheme.{u})
    (p : Y ⟶ Spec (CommRingCat.of k)) (B : BlowupSequence2 Y) : Prop :=
  ∀ (W : Scheme.{u}) (q : W ⟶ Spec (CommRingCat.of k))
    [AlgebraicGeometry.LocallyOfFiniteType q] [AlgebraicGeometry.QuasiCompact q]
    [AlgebraicGeometry.IsReduced W] [AlgebraicGeometry.IsAffine W]
    (φ : W ⟶ Y) [AlgebraicGeometry.Etale φ],
    φ ≫ p = q → (∀ y : ↥Y, ∃ w : ↥W, φ.base w = y) → IsSequencePullback φ (R k W q) B

def AffineSequenceDescentExistence (R : AffineBlowupSequenceRule.{u}) : Prop :=
  AffineEtaleCoverCompatibility R →
  ∀ (k : Type u) [Field k] [CharZero k] (Y : Scheme.{u})
    (p : Y ⟶ Spec (CommRingCat.of k)) [AlgebraicGeometry.LocallyOfFiniteType p]
    [AlgebraicGeometry.QuasiCompact p] [AlgebraicGeometry.IsReduced Y],
    ∃ B : BlowupSequence2 Y, (∀ i, i < B.length → B.center i ≠ ⊤) ∧ IsEtaleDescentOfAffineRule R k Y p B

def DescendedRuleCompatibilityPrinciple (R : AffineBlowupSequenceRule.{u}) : Prop :=
  AffineOpenImmersionCompatibility R → IsFieldExtensionCompatible R →
  ∀ F : ResolutionRule.{u},
    (∀ (k : Type u) [Field k] [CharZero k] (X : Scheme.{u})
      (f : X ⟶ Spec (CommRingCat.of k)) [AlgebraicGeometry.LocallyOfFiniteType f]
      [AlgebraicGeometry.QuasiCompact f] [AlgebraicGeometry.IsReduced X],
      IsEtaleDescentOfAffineRule R k X f (F k X f)) →
    isFieldExtensionCompatible F

end SchemeGeometry
