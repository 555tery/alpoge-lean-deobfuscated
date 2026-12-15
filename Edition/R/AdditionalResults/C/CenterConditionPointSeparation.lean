/- Reading edition
Derives from the center condition a multiplicity one criterion excluding center support at
a chosen point when the generic point lies outside that support.
-/

import Mathlib
import R.AdditionalResults.E.EtaleCoordinatesForNormalCrossings
import R.AdditionalResults.I.IdealSheafStalkOrdersAndLoci
import R.AdditionalResults.G.GenericPointsAndIdealSheafSupports
import R.AdditionalResults.E.ExcludingIntersectingGenericPointPairs
import R.AdditionalResults.I.InductiveCenterConditions

universe u

open CategoryTheory AlgebraicGeometry TopologicalSpace

namespace SchemeGeometry.IdentityPullback

structure PointedIrreducibleClosedSet (W : Scheme.{u}) where
  S : Set ↥W
  witness18 : ↥W
  pt : ↥W
  hSClosed : IsClosed S
  hSIrreducible : IsIrreducible S
  hGenericPoint2 : IsGenericPoint witness18 S
  hPtMem2 : pt ∈ S

structure VanishingIdealGeometry (V : ClosedSetIdealAssignment.{u}) : Prop where
  supportProp : ∀ (k : Type u) [Field k] [CharZero k] (W : Scheme.{u})
      (p : W ⟶ Spec (CommRingCat.of k)), Smooth p →
      ∀ T : Closeds ↥W, IsIrreducible (T : Set ↥W) →
      Smooth ((V W T).subschemeι ≫ p) →
      (∀ E ∈ irreducibleComponents ↥W, ¬ E ⊆ (T : Set ↥W)) →
      ∀ x ∈ (T : Set ↥W), orderAt (V W T) x = 1
  schemeProperty : ∀ (k : Type u) [Field k] [CharZero k] (W : Scheme.{u})
      (p : W ⟶ Spec (CommRingCat.of k)) (U : W.Opens), Smooth p → Smooth (U.ι ≫ p)
  schemeCondition : ∀ (k : Type u) [Field k] [CharZero k] (W : Scheme.{u})
      (p : W ⟶ Spec (CommRingCat.of k)) (U : W.Opens) (H : (U.toScheme).IdealSheafData),
      IsSmoothEffectiveCartierDivisor (U.ι ≫ p) H →
      ∀ (T : Closeds ↥W) (S : Closeds ↥(H.subscheme)),
        (S : Set ↥(H.subscheme)) = (H.subschemeι ≫ U.ι).base ⁻¹' (T : Set ↥W) →
        (U.ι.base ⁻¹' (T : Set ↥W)) ⊆ (H.support : Set ↥(U.toScheme)) →
        Smooth ((V W T).subschemeι ≫ p) →
        Smooth ((V H.subscheme S).subschemeι ≫ (H.subschemeι ≫ (U.ι ≫ p)))
  schemeConclusion : ∀ (k : Type u) [Field k] [CharZero k] (W : Scheme.{u})
      (p : W ⟶ Spec (CommRingCat.of k)) (U : W.Opens) (T : Closeds ↥W)
      (S : Closeds ↥(U.toScheme)),
      (S : Set ↥(U.toScheme)) = U.ι.base ⁻¹' (T : Set ↥W) →
      Smooth ((V W T).subschemeι ≫ p) →
      Smooth ((V U.toScheme S).subschemeι ≫ (U.ι ≫ p))

def centerPointSeparation (V : ClosedSetIdealAssignment.{u}) {k : Type u} [Field k] [CharZero k]
    (W : Scheme.{u}) (p : W ⟶ Spec (CommRingCat.of k)) (I : W.IdealSheafData) (m : ℕ)
    (Mem : Set ↥W) (Z : W.IdealSheafData) : Prop :=
  ∀ C : PointedIrreducibleClosedSet W, Smooth p → m = 1 →
    Smooth ((V W ⟨C.S, C.hSClosed⟩).subschemeι ≫ p) →
    (∀ E ∈ irreducibleComponents ↥W, ¬ E ⊆ C.S) →
    C.witness18 ∉ (Z.support : Set ↥W) →
    Disjoint C.S Mem →
    (∀ x ∈ C.S, IdealsAgreeNear I (V W ⟨C.S, C.hSClosed⟩) x) →
    C.pt ∈ (Z.support : Set ↥W) → False

theorem subset_support_of_local_agreement {V : ClosedSetIdealAssignment.{u}} (hV : ClosedSetIdealLaws V)
    (W : Scheme.{u}) (N : W.IdealSheafData) (T : Set ↥W) (hT : IsClosed T)
    (hAgree : ∀ x ∈ T, IdealsAgreeNear N (V W ⟨T, hT⟩) x) :
    T ⊆ (N.support : Set ↥W) := by
  intro x hx
  rw [mem_support_iff_of_agree_near hV (hAgree x hx), hV.vanishingSupport W ⟨T, hT⟩]
  exact hx

private theorem avoids_components_on_open {V : ClosedSetIdealAssignment.{u}} (hV : ClosedSetIdealLaws V)
    (W : Scheme.{u}) (U : W.Opens) (T : Set ↥W) (hT : IsClosed T)
    (hcomp : ∀ E ∈ irreducibleComponents ↥W, ¬ E ⊆ T) :
    ∀ E ∈ irreducibleComponents ↥(U.toScheme), ¬ E ⊆ U.ι.base ⁻¹' T := by
  intro E hE hsub
  have hEIrreducible : IsIrreducible E := hE.1
  have hrange := hV.range_ι W U
  have hcont : Continuous ⇑U.ι.base := (hV.openEmbedding W U).continuous
  have hBaseMem2 : ∀ y : ↥(U.toScheme), U.ι.base y ∈ (U : Set ↥W) := by
    intro y
    rw [← hrange]
    exact Set.mem_range_self y
  obtain ⟨genericPt, hy0⟩ := hEIrreducible.nonempty
  have hCompat : IsIrreducible (U.ι.base '' E) := hEIrreducible.image _ hcont.continuousOn
  obtain ⟨transport2, hPreirreducible, hLinearEq, hMaximalPreirreducible⟩ :=
    exists_preirreducible (closure (U.ι.base '' E)) hCompat.closure.2
  have hClosureIrreducible : IsIrreducible transport2 := ⟨hCompat.closure.1.mono hLinearEq, hPreirreducible⟩
  have hZSpec12 : transport2 ∈ irreducibleComponents ↥W :=
    ⟨hClosureIrreducible, fun u hu hZNondeg => (hMaximalPreirreducible u hu.2 hZNondeg).le⟩
  have hEZ : E ⊆ U.ι.base ⁻¹' transport2 := by
    intro y hy
    exact hLinearEq (subset_closure ⟨y, hy, rfl⟩)
  have hZU : (transport2 ∩ (U : Set ↥W)).Nonempty := ⟨U.ι.base genericPt, hEZ hy0, hBaseMem2 genericPt⟩
  have hInterIrreducible : IsIrreducible (transport2 ∩ (U : Set ↥W)) :=
    SchemeGeometry.irreducible_inter_open hClosureIrreducible (hV.isOpenOpens W U) hZU
  have hSupport8 : (transport2 ∩ (U : Set ↥W)) ⊆ Set.range ⇑U.ι.base := by
    rw [hrange]
    exact Set.inter_subset_right
  have hPirr : IsIrreducible (U.ι.base ⁻¹' (transport2 ∩ (U : Set ↥W))) :=
    SchemeGeometry.irreducible_preimage_of_embedding (hV.openEmbedding W U) hInterIrreducible hSupport8
  have hPrime6 : U.ι.base ⁻¹' (transport2 ∩ (U : Set ↥W)) = U.ι.base ⁻¹' transport2 := by
    ext y
    constructor
    · intro hy
      exact hy.1
    · intro hy
      exact ⟨hy, hBaseMem2 y⟩
  rw [hPrime6] at hPirr
  have hDetermined2 : U.ι.base ⁻¹' transport2 ⊆ E := hE.2 hPirr hEZ
  have hZT : transport2 ∩ (U : Set ↥W) ⊆ T := by
    rintro x ⟨hXBound4, hxU⟩
    rw [← hrange] at hxU
    obtain ⟨y, rfl⟩ := hxU
    exact hsub (hDetermined2 hXBound4)
  have hClosedUnion : IsClosed transport2 := isClosed_of_mem_irreducibleComponents transport2 hZSpec12
  refine hcomp transport2 hZSpec12 ?_
  rw [← SchemeGeometry.closure_inter_open_eq_of_irreducible hClosedUnion hClosureIrreducible (hV.isOpenOpens W U) hZU]
  exact closure_minimal hZT hT

private theorem order_one_of_local_agreement {V : ClosedSetIdealAssignment.{u}} (hV : ClosedSetIdealLaws V)
    (hG : VanishingIdealGeometry V) {k : Type u} [Field k] [CharZero k] {W : Scheme.{u}}
    {p : W ⟶ Spec (CommRingCat.of k)} {I : W.IdealSheafData} (C : PointedIrreducibleClosedSet W)
    (hp : Smooth p)
    (hSmooth31 : Smooth ((V W ⟨C.S, C.hSClosed⟩).subschemeι ≫ p))
    (hcomp : ∀ E ∈ irreducibleComponents ↥W, ¬ E ⊆ C.S)
    (hAgree : ∀ x ∈ C.S, IdealsAgreeNear I (V W ⟨C.S, C.hSClosed⟩) x)
    {x : ↥W} (hx : x ∈ C.S) : orderAt I x = 1 := by
  rw [hV.supportInf W I (V W ⟨C.S, C.hSClosed⟩) x (hAgree x hx)]
  exact hG.supportProp k W p hp ⟨C.S, C.hSClosed⟩ C.hSIrreducible hSmooth31 hcomp x hx

theorem point_contradiction_of_open_separation {V : ClosedSetIdealAssignment.{u}} (hV : ClosedSetIdealLaws V)
    (hG : VanishingIdealGeometry V) {k : Type u} [Field k] [CharZero k] {W : Scheme.{u}}
    (p : W ⟶ Spec (CommRingCat.of k)) (I Z : W.IdealSheafData) (m : ℕ) (Mem : Set ↥W)
    (C : PointedIrreducibleClosedSet W) (U : W.Opens) (hPtMemOpen : C.pt ∈ (U : Set ↥W))
    (hLocal57 : centerPointSeparation V U.toScheme (U.ι ≫ p) (I.comap U.ι) m
      (U.ι.base ⁻¹' Mem) (Z.comap U.ι))
    (hp : Smooth p) (hm : m = 1)
    (hSmooth31 : Smooth ((V W ⟨C.S, C.hSClosed⟩).subschemeι ≫ p))
    (hcomp : ∀ E ∈ irreducibleComponents ↥W, ¬ E ⊆ C.S)
    (hxi : C.witness18 ∉ (Z.support : Set ↥W))
    (hdisj : Disjoint C.S Mem)
    (hAgree : ∀ x ∈ C.S, IdealsAgreeNear I (V W ⟨C.S, C.hSClosed⟩) x)
    (hxSupport4 : C.pt ∈ (Z.support : Set ↥W)) : False := by
  have hcont : Continuous ⇑U.ι.base := (hV.openEmbedding W U).continuous
  have hrange := hV.range_ι W U
  have hGenericMemOpen : C.witness18 ∈ (U : Set ↥W) :=
    (C.hGenericPoint2.mem_open_set_iff (hV.isOpenOpens W U)).mpr ⟨C.pt, C.hPtMem2, hPtMemOpen⟩
  have hGenericMemRange : C.witness18 ∈ Set.range ⇑U.ι.base := by
    rw [hrange]
    exact hGenericMemOpen
  have hPtMemRange : C.pt ∈ Set.range ⇑U.ι.base := by
    rw [hrange]
    exact hPtMemOpen
  obtain ⟨genericPt, hy0⟩ := hGenericMemRange
  obtain ⟨preimagePt, hy1⟩ := hPtMemRange
  have hPreimageClosed : IsClosed (U.ι.base ⁻¹' C.S) := C.hSClosed.preimage hcont
  have hGeneric12 : IsGenericPoint genericPt (U.ι.base ⁻¹' C.S) :=
    SchemeGeometry.generic_point_preimage_of_inducing (hV.openEmbedding W U).toIsInducing
      C.hGenericPoint2 hy0
  have hIrreducible2 : IsIrreducible (U.ι.base ⁻¹' C.S) := by
    rw [← hGeneric12]
    exact isIrreducible_singleton.closure
  have hPointMem5 : preimagePt ∈ U.ι.base ⁻¹' C.S := by
    show U.ι.base preimagePt ∈ C.S
    rw [hy1]
    exact C.hPtMem2
  refine hLocal57 ⟨U.ι.base ⁻¹' C.S, genericPt, preimagePt, hPreimageClosed, hIrreducible2, hGeneric12, hPointMem5⟩
    (hG.schemeProperty k W p U hp) hm
    (hG.schemeConclusion k W p U ⟨C.S, C.hSClosed⟩ ⟨U.ι.base ⁻¹' C.S, hPreimageClosed⟩ rfl hSmooth31)
    (avoids_components_on_open hV W U C.S C.hSClosed hcomp) ?_ ?_ ?_ ?_
  · intro hmem
    apply hxi
    have h1 : (1 : ℕ∞) ≤ orderAt (Z.comap U.ι) genericPt :=
      (one_le_order_at_iff_mem_support (Z.comap U.ι) genericPt).mpr hmem
    rw [hV.order_at_comap_smooth W U Z genericPt, hy0] at h1
    exact (one_le_order_at_iff_mem_support Z C.witness18).mp h1
  · rw [Set.disjoint_left]
    intro y hy hy2
    exact (Set.disjoint_left.mp hdisj hy) hy2
  · intro y hy
    have h1 := hV.comapInf W U I (V W ⟨C.S, C.hSClosed⟩) y (hAgree _ hy)
    rw [hV.restrictClosed W ⟨C.S, C.hSClosed⟩ U ⟨U.ι.base ⁻¹' C.S, hPreimageClosed⟩ rfl] at h1
    exact h1
  · have h1 : (1 : ℕ∞) ≤ orderAt Z C.pt := (one_le_order_at_iff_mem_support Z C.pt).mpr hxSupport4
    rw [← hy1, ← hV.order_at_comap_smooth W U Z preimagePt] at h1
    exact (one_le_order_at_iff_mem_support (Z.comap U.ι) preimagePt).mp h1

private theorem point_contradiction_on_hypersurface {V : ClosedSetIdealAssignment.{u}} (hV : ClosedSetIdealLaws V)
    (hG : VanishingIdealGeometry V) {k : Type u} [Field k] [CharZero k] {W : Scheme.{u}}
    (p : W ⟶ Spec (CommRingCat.of k)) (N Z : W.IdealSheafData) (μ : ℕ) (Mem : Set ↥W)
    (C : PointedIrreducibleClosedSet W) (U : W.Opens) (H : (U.toScheme).IdealSheafData)
    (hPtMemOpen : C.pt ∈ (U : Set ↥W))
    (hH : IsSmoothEffectiveCartierDivisor (U.ι ≫ p) H)
    (hSupportSub4 : ((N.comap U.ι).support : Set ↥(U.toScheme)) ⊆ (H.support : Set ↥(U.toScheme)))
    (hSubset56 : ((Z.comap U.ι).support : Set ↥(U.toScheme)) ⊆ (H.support : Set ↥(U.toScheme)))
    (J : Option ((H.subscheme).IdealSheafData))
    (hNone : J = none →
      IsOpen (H.subschemeι.base ⁻¹' ((Z.comap U.ι).support : Set ↥(U.toScheme))))
    (hSome : ∀ localIdeal, J = some localIdeal → SupportContainsNoComponent localIdeal)
    (hJLocal : ∀ localIdeal, J = some localIdeal → ∀ x : ↥(H.subscheme),
      (H.subschemeι ≫ U.ι).base x ∉ Mem →
      ∃ V' : (H.subscheme).Opens, x ∈ V' ∧
        localIdeal.comap V'.ι = ((N.comap U.ι).comap H.subschemeι).comap V'.ι)
    (ih : ∀ localIdeal, J = some localIdeal →
      centerPointSeparation V H.subscheme (H.subschemeι ≫ (U.ι ≫ p)) localIdeal μ
        ((H.subschemeι ≫ U.ι).base ⁻¹' Mem) ((Z.comap U.ι).comap H.subschemeι))
    (hp : Smooth p) (hm : μ = 1)
    (hSmooth31 : Smooth ((V W ⟨C.S, C.hSClosed⟩).subschemeι ≫ p))
    (hcomp : ∀ E ∈ irreducibleComponents ↥W, ¬ E ⊆ C.S)
    (hxi : C.witness18 ∉ (Z.support : Set ↥W))
    (hdisj : Disjoint C.S Mem)
    (hAgree : ∀ x ∈ C.S, IdealsAgreeNear N (V W ⟨C.S, C.hSClosed⟩) x)
    (hxSupport4 : C.pt ∈ (Z.support : Set ↥W)) : False := by
  have hGenericMemS : C.witness18 ∈ C.S := C.hGenericPoint2.mem
  have hGenericOrderOne : orderAt N C.witness18 = 1 :=
    order_one_of_local_agreement hV hG C hp hSmooth31 hcomp hAgree hGenericMemS
  have hGenericMemSupport3 : C.witness18 ∈ (N.support : Set ↥W) :=
    (one_le_order_at_iff_mem_support N C.witness18).mp (le_of_eq hGenericOrderOne.symm)
  cases hIndexJ : J with
  | none =>
    exact false_of_open_support_on_subscheme hV W N Z
      ⟨C.S, C.S, C.witness18, C.witness18, C.pt, C.hSClosed, C.hSClosed, C.hSIrreducible, C.hSIrreducible, C.hGenericPoint2,
        C.hGenericPoint2, C.hPtMem2, C.hPtMem2⟩ U H hPtMemOpen hxSupport4 hSubset56 hSupportSub4 (hNone hIndexJ) hxi hGenericMemSupport3
  | some localIdeal =>
    have hIAux3 := ih localIdeal hIndexJ
    have hGenericMemOpen : C.witness18 ∈ (U : Set ↥W) :=
      (C.hGenericPoint2.mem_open_set_iff (hV.isOpenOpens W U)).mpr ⟨C.pt, C.hPtMem2, hPtMemOpen⟩
    have hProductAux4 : C.S ⊆ (N.support : Set ↥W) :=
      subset_support_of_local_agreement hV W N C.S C.hSClosed hAgree
    have hPreimageSubsetSupport : (U.ι.base ⁻¹' C.S) ⊆ (H.support : Set ↥(U.toScheme)) := by
      intro y hy
      apply hSupportSub4
      rw [SchemeGeometry.support_comap_eq_preimage]
      exact hProductAux4 hy
    obtain ⟨genericPt, hy0⟩ := exists_global_lift hV W U H C.S hPreimageSubsetSupport C.witness18 hGenericMemOpen hGenericMemS
    obtain ⟨preimagePt, hy1⟩ := exists_global_lift hV W U H C.S hPreimageSubsetSupport C.pt hPtMemOpen C.hPtMem2
    have hPreimageClosed : IsClosed ((H.subschemeι ≫ U.ι).base ⁻¹' C.S) :=
      isClosed_subscheme_preimage hV W U H C.S C.hSClosed
    have hGeneric12 : IsGenericPoint genericPt ((H.subschemeι ≫ U.ι).base ⁻¹' C.S) :=
      generic_point_subscheme_preimage hV W U H C.S C.witness18 C.hGenericPoint2 genericPt hy0
    have hIrreducible2 : IsIrreducible ((H.subschemeι ≫ U.ι).base ⁻¹' C.S) := by
      rw [← hGeneric12]
      exact isIrreducible_singleton.closure
    have hPointMem5 : preimagePt ∈ (H.subschemeι ≫ U.ι).base ⁻¹' C.S := by
      show (H.subschemeι ≫ U.ι).base preimagePt ∈ C.S
      rw [hy1]
      exact C.hPtMem2
    have hEvalEq39 : ∀ x ∈ (H.subschemeι ≫ U.ι).base ⁻¹' C.S,
        IdealsAgreeNear localIdeal (V H.subscheme ⟨(H.subschemeι ≫ U.ι).base ⁻¹' C.S, hPreimageClosed⟩) x := by
      intro x hx
      have h1 : IdealsAgreeNear ((N.comap U.ι).comap H.subschemeι)
          (V H.subscheme ⟨(H.subschemeι ≫ U.ι).base ⁻¹' C.S, hPreimageClosed⟩) x :=
        hV.restrictIdeal W N U H ⟨C.S, C.hSClosed⟩
          ⟨(H.subschemeι ≫ U.ι).base ⁻¹' C.S, hPreimageClosed⟩ x rfl hPreimageSubsetSupport (hAgree _ hx)
      have h2 : IdealsAgreeNear localIdeal ((N.comap U.ι).comap H.subschemeι) x :=
        hJLocal localIdeal hIndexJ x (Set.disjoint_left.mp hdisj hx)
      exact hV.idealTrans H.subscheme localIdeal ((N.comap U.ι).comap H.subschemeι)
        (V H.subscheme ⟨(H.subschemeι ≫ U.ι).base ⁻¹' C.S, hPreimageClosed⟩) x h2 h1
    have hPreimageSubset : ((H.subschemeι ≫ U.ι).base ⁻¹' C.S) ⊆ (localIdeal.support : Set ↥(H.subscheme)) :=
      subset_support_of_local_agreement hV H.subscheme localIdeal ((H.subschemeι ≫ U.ι).base ⁻¹' C.S)
        hPreimageClosed hEvalEq39
    have hComp17 : ∀ E ∈ irreducibleComponents ↥(H.subscheme),
        ¬ E ⊆ (H.subschemeι ≫ U.ι).base ⁻¹' C.S := by
      intro E hE hESubset
      exact hV.supportIff H.subscheme localIdeal (hSome localIdeal hIndexJ) E hE
        (hESubset.trans hPreimageSubset)
    have hsupp : ∀ x : ↥(H.subscheme),
        x ∈ ((((Z.comap U.ι).comap H.subschemeι)).support : Set ↥(H.subscheme)) ↔
          (H.subschemeι ≫ U.ι).base x ∈ (Z.support : Set ↥W) := by
      intro x
      constructor
      · intro hx
        have h1 : (H.subschemeι.base x) ∈ ((Z.comap U.ι).support : Set ↥(U.toScheme)) := by
          rw [SchemeGeometry.support_comap_eq_preimage] at hx
          exact hx
        have h2 : (U.ι.base (H.subschemeι.base x)) ∈ (Z.support : Set ↥W) := by
          rw [SchemeGeometry.support_comap_eq_preimage] at h1
          exact h1
        rw [hV.base_comp]
        exact h2
      · intro hx
        rw [hV.base_comp] at hx
        have h1 : (H.subschemeι.base x) ∈ ((Z.comap U.ι).support : Set ↥(U.toScheme)) := by
          rw [SchemeGeometry.support_comap_eq_preimage]
          exact hx
        rw [SchemeGeometry.support_comap_eq_preimage]
        exact h1
    have hNotMemSupp : genericPt ∉ ((((Z.comap U.ι).comap H.subschemeι)).support : Set ↥(H.subscheme)) := by
      intro hmem
      apply hxi
      have h1 := (hsupp genericPt).mp hmem
      rw [hy0] at h1
      exact h1
    have hPoint3 : preimagePt ∈ ((((Z.comap U.ι).comap H.subschemeι)).support : Set ↥(H.subscheme)) := by
      refine (hsupp preimagePt).mpr ?_
      rw [hy1]
      exact hxSupport4
    have hDisjoint14 : Disjoint ((H.subschemeι ≫ U.ι).base ⁻¹' C.S)
        ((H.subschemeι ≫ U.ι).base ⁻¹' Mem) := by
      rw [Set.disjoint_left]
      intro x hx hx2
      exact (Set.disjoint_left.mp hdisj hx) hx2
    have hsmooth : Smooth (H.subschemeι ≫ (U.ι ≫ p)) :=
      ((smooth_effective_cartier_divisor_iff (U.ι ≫ p) H).mp hH).2
    have hSmoothV : Smooth ((V H.subscheme
        ⟨(H.subschemeι ≫ U.ι).base ⁻¹' C.S, hPreimageClosed⟩).subschemeι ≫
        (H.subschemeι ≫ (U.ι ≫ p))) :=
      hG.schemeCondition k W p U H hH ⟨C.S, C.hSClosed⟩
        ⟨(H.subschemeι ≫ U.ι).base ⁻¹' C.S, hPreimageClosed⟩ rfl hPreimageSubsetSupport hSmooth31
    exact hIAux3 ⟨(H.subschemeι ≫ U.ι).base ⁻¹' C.S, genericPt, preimagePt, hPreimageClosed, hIrreducible2, hGeneric12, hPointMem5⟩
      hsmooth hm hSmoothV hComp17 hNotMemSupp hDisjoint14 hEvalEq39 hPoint3

theorem point_separation_of_center_condition {V : ClosedSetIdealAssignment.{u}} (hV : ClosedSetIdealLaws V)
    (hG : VanishingIdealGeometry V) {k : Type u} [Field k] [CharZero k] {W : Scheme.{u}}
    {p : W ⟶ Spec (CommRingCat.of k)} {I : W.IdealSheafData} {m : ℕ} {Mem : Set ↥W}
    {Z : W.IdealSheafData} (h : CenterCondition W p I m Mem Z) :
    centerPointSeparation V W p I m Mem Z := by
  refine CenterCondition.rec
    (motive_1 := fun W p I m Mem Z _ => centerPointSeparation V W p I m Mem Z)
    (motive_2 := fun W p N μ Mem Z _ => centerPointSeparation V W p N μ Mem Z)
    ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ h
  · intro W p I m Mem Z hSubset59 C hp hm hSmooth31 hcomp hxi hdisj hAgree hxSupport4
    exact (Set.disjoint_left.mp hdisj C.hPtMem2) (hSubset59 hxSupport4)
  · intro W p I m Mem Z hHalfBound C hp hm hSmooth31 hcomp hxi hdisj hAgree hxSupport4
    omega
  · intro W p I m Mem Z M N μ hI hM hmAux hZc hStageHyp2 ih C hp hm hSmooth31 hcomp hxi hdisj hAgree hxSupport4
    have hIN : ∀ x ∈ C.S, IdealsAgreeNear I N x := by
      intro x hx
      have hxM : x ∉ (M.support : Set ↥W) := fun hmm =>
        (Set.disjoint_left.mp hdisj hx) (hM hmm)
      obtain ⟨Uc, hxUc, hUcDisjoint⟩ :
          ∃ Uc : W.Opens, x ∈ Uc ∧ Disjoint ((Uc : Set ↥W)) (M.support : Set ↥W) :=
        ⟨⟨(M.support : Set ↥W)ᶜ, (hV.isClosed_support W M).isOpen_compl⟩, hxM,
          disjoint_compl_left⟩
      refine ⟨Uc, hxUc, ?_⟩
      have hTopComparison : M.comap Uc.ι = ⊤ := SchemeGeometry.comap_eq_top_of_disjoint_support M Uc hUcDisjoint
      rw [hI, hV.comap_mul W Uc.toScheme Uc.ι M N, hTopComparison, hV.top_mul]
    have hLocalAt : ∀ x ∈ C.S, IdealsAgreeNear N (V W ⟨C.S, C.hSClosed⟩) x := fun x hx =>
      hV.idealTrans W N I (V W ⟨C.S, C.hSClosed⟩) x (ideals_agree_near_symm (hIN x hx)) (hAgree x hx)
    rcases Nat.lt_or_ge μ 2 with h2 | h2
    · have hValUpper : μ = 1 := by omega
      exact ih C hp hValUpper hSmooth31 hcomp hxi hdisj hLocalAt hxSupport4
    · have hValEq : orderAt N C.pt = 1 :=
        order_one_of_local_agreement hV hG C hp hSmooth31 hcomp hLocalAt C.hPtMem2
      have hmem : C.pt ∈ orderLocus N μ := hZc hxSupport4
      rw [SchemeGeometry.mem_order_locus_iff, hValEq] at hmem
      have hle : μ ≤ 1 := by exact_mod_cast hmem
      omega
  · intro W p I m Mem Z U hU hStageHyp2 ih C hp hm hSmooth31 hcomp hxi hdisj hAgree hxSupport4
    have hz : C.pt ∈ Z.support := hxSupport4
    exact point_contradiction_of_open_separation hV hG p I Z m Mem C (U C.pt hz) (hU C.pt hz)
      (ih C.pt hz) hp hm hSmooth31 hcomp hxi hdisj hAgree hxSupport4
  · intro W p N μ Mem Z hSubset59 C hp hm hSmooth31 hcomp hxi hdisj hAgree hxSupport4
    exact (Set.disjoint_left.mp hdisj C.hPtMem2) (hSubset59 hxSupport4)
  · intro W p N μ Mem Z hmTwo2 C hp hm hSmooth31 hcomp hxi hdisj hAgree hxSupport4
    omega
  · intro W p N μ Mem Z U hU hStageHyp2 ih C hp hm hSmooth31 hcomp hxi hdisj hAgree hxSupport4
    have hz : C.pt ∈ Z.support := hxSupport4
    exact point_contradiction_of_open_separation hV hG p N Z μ Mem C (U C.pt hz) (hU C.pt hz)
      (ih C.pt hz) hp hm hSmooth31 hcomp hxi hdisj hAgree hxSupport4
  · intro W p N μ Mem Z U hU H hH hSupportSub4 hSubset56 J hNone hSome hJLocal hStep27 ih C hp hm hSmooth31 hcomp hxi
      hdisj hAgree hxSupport4
    have hz : C.pt ∈ Z.support := hxSupport4
    exact point_contradiction_on_hypersurface hV hG p N Z μ Mem C (U C.pt hz) (H C.pt hz) (hU C.pt hz) (hH C.pt hz)
      (hSupportSub4 C.pt hz) (hSubset56 C.pt hz) (J C.pt hz) (hNone C.pt hz) (hSome C.pt hz)
      (hJLocal C.pt hz) (fun localIdeal hIndexJ => ih C.pt hz localIdeal hIndexJ) hp hm hSmooth31 hcomp hxi hdisj hAgree hxSupport4

end SchemeGeometry.IdentityPullback
