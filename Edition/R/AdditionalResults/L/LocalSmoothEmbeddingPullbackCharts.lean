/- Reading edition
Packages a local pullback square for embeddings over a smooth ambient map and proves that
its domain is affine open when the source is affine.
-/

import Mathlib
import R.AdditionalResults.E.EmbeddingDataAndFieldBaseChange

universe u

open CategoryTheory AlgebraicGeometry

noncomputable section

namespace SchemeGeometry

structure SmoothEmbeddingPullbackChart {k : Type u} [Field k] [CharZero k] {Y V : Scheme.{u}}
    {hDimY : Y ⟶ Spec (CommRingCat.of k)} {hDimV : V ⟶ Spec (CommRingCat.of k)}
    (G : EmbeddingDatum k Y hDimY) (H : EmbeddingDatum k V hDimV) (u : V ⟶ Y) (y : ↥V) where
  func : Γ(H.ambient2, ⊤)
  mem_domain : y ∈ (H.emb ⁻¹ᵁ H.ambient2.basicOpen func)
  ambient2 : Scheme.{u}
  ambientStructureMap : ambient2 ⟶ Spec (CommRingCat.of k)
  fieldInst : AlgebraicGeometry.IsAffine ambient2
  evalSmul : AlgebraicGeometry.Smooth ambientStructureMap
  evalAdd : AlgebraicGeometry.LocallyOfFiniteType ambientStructureMap
  evalMul : AlgebraicGeometry.QuasiCompact ambientStructureMap
  basicMap : ambient2 ⟶ G.ambient2
  hBasicSmooth : AlgebraicGeometry.Smooth basicMap
  comp_eq : basicMap ≫ G.ambientStructureMap = ambientStructureMap
  ambientEmb : (H.emb ⁻¹ᵁ H.ambient2.basicOpen func).toScheme ⟶ ambient2
  hClosedImm : AlgebraicGeometry.IsClosedImmersion ambientEmb
  isPullback :
    CategoryTheory.IsPullback ambientEmb ((H.emb ⁻¹ᵁ H.ambient2.basicOpen func).ι ≫ u) basicMap
      G.emb

namespace SmoothEmbeddingPullbackChart

variable {k : Type u} [Field k] [CharZero k] {Y V : Scheme.{u}}
  {hDimY : Y ⟶ Spec (CommRingCat.of k)} {hDimV : V ⟶ Spec (CommRingCat.of k)}
  {G : EmbeddingDatum k Y hDimY} {H : EmbeddingDatum k V hDimV} {u : V ⟶ Y} {y : ↥V}

abbrev domainOpen (C : SmoothEmbeddingPullbackChart G H u y) : V.Opens :=
  H.emb ⁻¹ᵁ H.ambient2.basicOpen C.func

instance instIsAffineAmbient (C : SmoothEmbeddingPullbackChart G H u y) :
    AlgebraicGeometry.IsAffine C.ambient2 := C.fieldInst

instance instSmoothAmbient (C : SmoothEmbeddingPullbackChart G H u y) :
    AlgebraicGeometry.Smooth C.ambientStructureMap := C.evalSmul

instance instLocallyOfFiniteTypeAmbient (C : SmoothEmbeddingPullbackChart G H u y) :
    AlgebraicGeometry.LocallyOfFiniteType C.ambientStructureMap :=
  C.evalAdd

instance instQuasiCompactAmbient (C : SmoothEmbeddingPullbackChart G H u y) :
    AlgebraicGeometry.QuasiCompact C.ambientStructureMap := C.evalMul

instance instSmoothBasicMap (C : SmoothEmbeddingPullbackChart G H u y) :
    AlgebraicGeometry.Smooth C.basicMap := C.hBasicSmooth

instance instClosedImmersionChartEmbedding (C : SmoothEmbeddingPullbackChart G H u y) :
    AlgebraicGeometry.IsClosedImmersion C.ambientEmb := C.hClosedImm

theorem domain_is_affine_open [AlgebraicGeometry.IsAffine V]
    (C : SmoothEmbeddingPullbackChart G H u y) :
    AlgebraicGeometry.IsAffineOpen C.domainOpen := by
  show AlgebraicGeometry.IsAffineOpen (H.emb ⁻¹ᵁ H.ambient2.basicOpen C.func)
  have h : (H.emb ⁻¹ᵁ H.ambient2.basicOpen C.func) = V.basicOpen (H.emb.app ⊤ C.func) :=
    Scheme.preimage_basicOpen H.emb C.func
  rw [h]
  exact (isAffineOpen_top V).basicOpen _

theorem restricted_embedding_is_pullback (C : SmoothEmbeddingPullbackChart G H u y) :
    CategoryTheory.IsPullback
      (AlgebraicGeometry.morphismRestrict H.emb (H.ambient2.basicOpen C.func))
      C.domainOpen.ι (H.ambient2.basicOpen C.func).ι H.emb :=
  AlgebraicGeometry.isPullback_morphismRestrict H.emb (H.ambient2.basicOpen C.func)

end SmoothEmbeddingPullbackChart

end SchemeGeometry

end
