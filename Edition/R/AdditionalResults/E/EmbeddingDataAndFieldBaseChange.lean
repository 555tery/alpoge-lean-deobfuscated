/- Reading edition
Defines closed embeddings into smooth affine schemes, constructs their field extensions
under additional hypotheses, and formulates compatibility conditions for
embedding-dependent blowup algorithms.
-/

import Mathlib
import R.AdditionalResults.B.BlowupSequenceComparisonRelations
import R.AdditionalResults.E.EtaleCoordinatesForNormalCrossings
import R.AdditionalResults.A.AffineEmbeddingsAndSequenceDescent
import R.AdditionalResults.A.AffineEtaleCoversAfterFieldExtension
import R.AdditionalResults.F.FunctorialResolutionByBlowupTowers

universe u

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry

noncomputable section

namespace SchemeGeometry

theorem locally_finite_type_base_change {X : Scheme.{u}} {k : Type u} [Field k]
    (p : X ⟶ Spec (CommRingCat.of k)) [AlgebraicGeometry.LocallyOfFiniteType p]
    (K : Type u) [Field K] [Algebra k K] :
    AlgebraicGeometry.LocallyOfFiniteType (baseChangeStructureMap p K) :=
  MorphismProperty.IsStableUnderBaseChange.of_isPullback
    (IsPullback.of_hasPullback p (fieldExtensionMap k K))
    (inferInstanceAs (AlgebraicGeometry.LocallyOfFiniteType p))

theorem quasi_compact_base_change {X : Scheme.{u}} {k : Type u} [Field k]
    (p : X ⟶ Spec (CommRingCat.of k)) [AlgebraicGeometry.QuasiCompact p]
    (K : Type u) [Field K] [Algebra k K] :
    AlgebraicGeometry.QuasiCompact (baseChangeStructureMap p K) :=
  MorphismProperty.IsStableUnderBaseChange.of_isPullback
    (IsPullback.of_hasPullback p (fieldExtensionMap k K))
    (inferInstanceAs (AlgebraicGeometry.QuasiCompact p))

theorem smooth_base_change {X : Scheme.{u}} {k : Type u} [Field k]
    (p : X ⟶ Spec (CommRingCat.of k)) [AlgebraicGeometry.Smooth p]
    (K : Type u) [Field K] [Algebra k K] :
    AlgebraicGeometry.Smooth (baseChangeStructureMap p K) :=
  MorphismProperty.IsStableUnderBaseChange.of_isPullback
    (IsPullback.of_hasPullback p (fieldExtensionMap k K))
    (inferInstanceAs (AlgebraicGeometry.Smooth p))

structure EmbeddingDatum (k : Type u) [Field k] [CharZero k] (Y : Scheme.{u})
    (p : Y ⟶ Spec (CommRingCat.of k)) where
  ambient2 : Scheme.{u}
  ambientStructureMap : ambient2 ⟶ Spec (CommRingCat.of k)
  emb : Y ⟶ ambient2
  fieldInst : AlgebraicGeometry.IsAffine ambient2
  evalSmul : AlgebraicGeometry.Smooth ambientStructureMap
  evalAdd : AlgebraicGeometry.LocallyOfFiniteType ambientStructureMap
  evalMul : AlgebraicGeometry.QuasiCompact ambientStructureMap
  kerTrivial : AlgebraicGeometry.IsClosedImmersion emb
  kernel_eq : SupportContainsNoComponent emb.ker
  comp_eq : emb ≫ ambientStructureMap = p
  evalCompat : IsSimpleNormalCrossings ambientStructureMap ([] : List ambient2.IdealSheafData)

namespace EmbeddingDatum

variable {k : Type u} [Field k] [CharZero k] {Y : Scheme.{u}}
  {p : Y ⟶ Spec (CommRingCat.of k)}

instance instIsAffineAmbient (D : EmbeddingDatum k Y p) :
    AlgebraicGeometry.IsAffine D.ambient2 := D.fieldInst

instance instSmoothAmbient (D : EmbeddingDatum k Y p) :
    AlgebraicGeometry.Smooth D.ambientStructureMap := D.evalSmul

instance instLocallyOfFiniteTypeAmbient (D : EmbeddingDatum k Y p) :
    AlgebraicGeometry.LocallyOfFiniteType D.ambientStructureMap :=
  D.evalAdd

instance instQuasiCompactAmbient (D : EmbeddingDatum k Y p) :
    AlgebraicGeometry.QuasiCompact D.ambientStructureMap := D.evalMul

instance instIsClosedImmersionEmb (D : EmbeddingDatum k Y p) :
    AlgebraicGeometry.IsClosedImmersion D.emb := D.kerTrivial

end EmbeddingDatum

def ofClosedImmersion {k : Type u} [Field k] [CharZero k] {Y : Scheme.{u}}
    {p : Y ⟶ Spec (CommRingCat.of k)} (A : Scheme.{u}) [AlgebraicGeometry.IsAffine A]
    (q : A ⟶ Spec (CommRingCat.of k)) [AlgebraicGeometry.Smooth q]
    [AlgebraicGeometry.LocallyOfFiniteType q] [AlgebraicGeometry.QuasiCompact q]
    (e : Y ⟶ A) [AlgebraicGeometry.IsClosedImmersion e]
    (hKerEq14 : SupportContainsNoComponent e.ker) (hcomp : e ≫ q = p)
    (hNormalCrossings2 : IsSimpleNormalCrossings q ([] : List A.IdealSheafData)) :
    EmbeddingDatum k Y p where
  ambient2 := A
  ambientStructureMap := q
  emb := e
  fieldInst := inferInstance
  evalSmul := inferInstance
  evalAdd := inferInstance
  evalMul := inferInstance
  kerTrivial := inferInstance
  kernel_eq := hKerEq14
  comp_eq := hcomp
  evalCompat := hNormalCrossings2

namespace EmbeddingDatum

variable {k : Type u} [Field k] [CharZero k] {Y : Scheme.{u}}
  {p : Y ⟶ Spec (CommRingCat.of k)}

private theorem base_change_embedding_condition (D : EmbeddingDatum k Y p) (K : Type u) [Field K]
    [Algebra k K] :
    (baseChangeProjection p K ≫ D.emb) ≫ D.ambientStructureMap =
      baseChangeStructureMap p K ≫ fieldExtensionMap k K := by
  rw [Category.assoc, D.comp_eq]
  exact pullback.condition

def baseChangeEmbedding (D : EmbeddingDatum k Y p) (K : Type u) [Field K] [Algebra k K] :
    baseChange2 p K ⟶ baseChange2 D.ambientStructureMap K :=
  pullback.lift (baseChangeProjection p K ≫ D.emb) (baseChangeStructureMap p K)
    (base_change_embedding_condition D K)

@[simp]
theorem base_change_embedding_fst (D : EmbeddingDatum k Y p) (K : Type u) [Field K]
    [Algebra k K] :
    D.baseChangeEmbedding K ≫ baseChangeProjection D.ambientStructureMap K = baseChangeProjection p K ≫ D.emb :=
  pullback.lift_fst _ _ _

@[simp]
theorem base_change_embedding_snd (D : EmbeddingDatum k Y p) (K : Type u)
    [Field K] [Algebra k K] :
    D.baseChangeEmbedding K ≫ baseChangeStructureMap D.ambientStructureMap K = baseChangeStructureMap p K :=
  pullback.lift_snd _ _ _

theorem is_pullback_base_change_embedding (D : EmbeddingDatum k Y p) (K : Type u) [Field K]
    [Algebra k K] :
    IsPullback (D.baseChangeEmbedding K) (baseChangeProjection p K) (baseChangeProjection D.ambientStructureMap K)
      D.emb := by
  have hPowLe : IsPullback (D.baseChangeEmbedding K ≫ baseChangeStructureMap D.ambientStructureMap K)
      (baseChangeProjection p K) (fieldExtensionMap k K) (D.emb ≫ D.ambientStructureMap) := by
    rw [base_change_embedding_snd D K, D.comp_eq]
    exact (IsPullback.of_hasPullback p (fieldExtensionMap k K)).flip
  exact IsPullback.of_right hPowLe (base_change_embedding_fst D K)
    (IsPullback.of_hasPullback D.ambientStructureMap (fieldExtensionMap k K)).flip

theorem closed_immersion_base_change_embedding (D : EmbeddingDatum k Y p) (K : Type u) [Field K]
    [Algebra k K] : AlgebraicGeometry.IsClosedImmersion (D.baseChangeEmbedding K) :=
  MorphismProperty.IsStableUnderBaseChange.of_isPullback
    (is_pullback_base_change_embedding D K).flip D.kerTrivial

instance instClosedImmersionBaseChangeEmbedding (D : EmbeddingDatum k Y p) (K : Type u) [Field K]
    [Algebra k K] : AlgebraicGeometry.IsClosedImmersion (D.baseChangeEmbedding K) :=
  closed_immersion_base_change_embedding D K

theorem is_affine_base_change_ambient (D : EmbeddingDatum k Y p) (K : Type u) [Field K]
    [Algebra k K] : AlgebraicGeometry.IsAffine (baseChange2 D.ambientStructureMap K) :=
  is_affine_base_change D.ambientStructureMap K

theorem smooth_base_change_ambient (D : EmbeddingDatum k Y p) (K : Type u) [Field K]
    [Algebra k K] :
    AlgebraicGeometry.Smooth (baseChangeStructureMap D.ambientStructureMap K) :=
  smooth_base_change D.ambientStructureMap K

theorem locally_finite_type_changed_ambient (D : EmbeddingDatum k Y p) (K : Type u)
    [Field K] [Algebra k K] :
    AlgebraicGeometry.LocallyOfFiniteType (baseChangeStructureMap D.ambientStructureMap K) :=
  locally_finite_type_base_change D.ambientStructureMap K

theorem quasi_compact_base_change_ambient (D : EmbeddingDatum k Y p) (K : Type u)
    [Field K] [Algebra k K] :
    AlgebraicGeometry.QuasiCompact (baseChangeStructureMap D.ambientStructureMap K) :=
  quasi_compact_base_change D.ambientStructureMap K

def baseChangeDatum (D : EmbeddingDatum k Y p) (K : Type u) [Field K] [CharZero K]
    [Algebra k K]
    (hKerEq14 : SupportContainsNoComponent (D.baseChangeEmbedding K).ker)
    (hNormalCrossings2 : IsSimpleNormalCrossings (baseChangeStructureMap D.ambientStructureMap K)
      ([] : List (baseChange2 D.ambientStructureMap K).IdealSheafData)) :
    EmbeddingDatum K (baseChange2 p K) (baseChangeStructureMap p K) where
  ambient2 := baseChange2 D.ambientStructureMap K
  ambientStructureMap := baseChangeStructureMap D.ambientStructureMap K
  emb := D.baseChangeEmbedding K
  fieldInst := is_affine_base_change_ambient D K
  evalSmul := smooth_base_change_ambient D K
  evalAdd := locally_finite_type_changed_ambient D K
  evalMul := quasi_compact_base_change_ambient D K
  kerTrivial := closed_immersion_base_change_embedding D K
  kernel_eq := hKerEq14
  comp_eq := base_change_embedding_snd D K
  evalCompat := hNormalCrossings2

end EmbeddingDatum

abbrev EmbeddedBlowupAlgorithm : Type (u + 1) :=
  ∀ (k : Type u) [Field k] [CharZero k] (Y : Scheme.{u})
    (p : Y ⟶ Spec (CommRingCat.of k)) [AlgebraicGeometry.LocallyOfFiniteType p]
    [AlgebraicGeometry.QuasiCompact p] [AlgebraicGeometry.IsReduced Y]
    [AlgebraicGeometry.IsAffine Y], EmbeddingDatum k Y p → BlowupSequence2 Y

abbrev EmbeddingSelector : Type (u + 1) :=
  ∀ (k : Type u) [Field k] [CharZero k] (Y : Scheme.{u})
    (p : Y ⟶ Spec (CommRingCat.of k)) [AlgebraicGeometry.LocallyOfFiniteType p]
    [AlgebraicGeometry.QuasiCompact p] [AlgebraicGeometry.IsReduced Y]
    [AlgebraicGeometry.IsAffine Y], EmbeddingDatum k Y p

def EmbeddedBlowupAlgorithm.withEmbeddingSelector (R : EmbeddedBlowupAlgorithm.{u}) (S : EmbeddingSelector.{u}) :
    AffineBlowupSequenceRule.{u} :=
  fun k _ _ Y p _ _ _ _ => R k Y p (S k Y p)

@[simp]
theorem EmbeddedBlowupAlgorithm.with_embedding_selector_apply (R : EmbeddedBlowupAlgorithm.{u}) (S : EmbeddingSelector.{u})
    (k : Type u) [Field k] [CharZero k] (Y : Scheme.{u})
    (p : Y ⟶ Spec (CommRingCat.of k)) [AlgebraicGeometry.LocallyOfFiniteType p]
    [AlgebraicGeometry.QuasiCompact p] [AlgebraicGeometry.IsReduced Y]
    [AlgebraicGeometry.IsAffine Y] :
    R.withEmbeddingSelector S k Y p = R k Y p (S k Y p) := rfl

def EmbeddedBlowupAlgorithm.HasNonunitCenters (R : EmbeddedBlowupAlgorithm.{u}) : Prop :=
  ∀ (k : Type u) [Field k] [CharZero k] (Y : Scheme.{u})
    (p : Y ⟶ Spec (CommRingCat.of k)) [AlgebraicGeometry.LocallyOfFiniteType p]
    [AlgebraicGeometry.QuasiCompact p] [AlgebraicGeometry.IsReduced Y]
    [AlgebraicGeometry.IsAffine Y] (D : EmbeddingDatum k Y p) (i : ℕ),
    i < (R k Y p D).length → (R k Y p D).center i ≠ ⊤

def EmbeddedBlowupAlgorithm.IsSmoothPullbackCompatible (R : EmbeddedBlowupAlgorithm.{u}) : Prop :=
  ∀ (k : Type u) [Field k] [CharZero k] (Y Y' : Scheme.{u})
    (p : Y ⟶ Spec (CommRingCat.of k)) (p' : Y' ⟶ Spec (CommRingCat.of k))
    [AlgebraicGeometry.LocallyOfFiniteType p] [AlgebraicGeometry.QuasiCompact p]
    [AlgebraicGeometry.IsReduced Y] [AlgebraicGeometry.IsAffine Y]
    [AlgebraicGeometry.LocallyOfFiniteType p'] [AlgebraicGeometry.QuasiCompact p']
    [AlgebraicGeometry.IsReduced Y'] [AlgebraicGeometry.IsAffine Y']
    (D : EmbeddingDatum k Y p) (D' : EmbeddingDatum k Y' p')
    (φ : D'.ambient2 ⟶ D.ambient2) [AlgebraicGeometry.Smooth φ] (ψ : Y' ⟶ Y),
    φ ≫ D.ambientStructureMap = D'.ambientStructureMap →
    IsPullback D'.emb ψ φ D.emb →
    isPullbackAfterOmittingEmptyCenters ψ (R k Y' p' D') (R k Y p D)

def EmbeddedBlowupAlgorithm.IsFieldExtensionCompatible (R : EmbeddedBlowupAlgorithm.{u}) : Prop :=
  ∀ (k : Type u) [Field k] [CharZero k] (Y : Scheme.{u})
    (p : Y ⟶ Spec (CommRingCat.of k)) [AlgebraicGeometry.LocallyOfFiniteType p]
    [AlgebraicGeometry.QuasiCompact p] [AlgebraicGeometry.IsReduced Y]
    [AlgebraicGeometry.IsAffine Y] (D : EmbeddingDatum k Y p) (K : Type u) [Field K]
    [CharZero K] [Algebra k K] [AlgebraicGeometry.IsReduced (baseChange2 p K)]
    (hKerEq14 : SupportContainsNoComponent (D.baseChangeEmbedding K).ker)
    (hNormalCrossings2 : IsSimpleNormalCrossings (baseChangeStructureMap D.ambientStructureMap K)
      ([] : List (baseChange2 D.ambientStructureMap K).IdealSheafData)),
    haveI : AlgebraicGeometry.IsAffine (baseChange2 p K) := is_affine_base_change p K
    haveI : AlgebraicGeometry.LocallyOfFiniteType (baseChangeStructureMap p K) :=
      locally_finite_type_base_change p K
    haveI : AlgebraicGeometry.QuasiCompact (baseChangeStructureMap p K) :=
      quasi_compact_base_change p K
    IsSequencePullback (baseChangeProjection p K)
      (R K (baseChange2 p K) (baseChangeStructureMap p K) (D.baseChangeDatum K hKerEq14 hNormalCrossings2))
      (R k Y p D)

end SchemeGeometry

end
