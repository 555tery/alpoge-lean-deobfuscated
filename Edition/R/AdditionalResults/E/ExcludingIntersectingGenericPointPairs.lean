/- Reading edition
Defines local agreement of ideal sheaves and derives conditions excluding certain
intersecting irreducible closed sets by passing to opens, products, and subschemes.
-/

import Mathlib
import R.AdditionalResults.E.EtaleCoordinatesForNormalCrossings
import R.AdditionalResults.I.IdealSheafStalkOrdersAndLoci
import R.AdditionalResults.G.GenericPointsAndIdealSheafSupports
import R.AdditionalResults.I.InductiveCenterConditions

universe u

open CategoryTheory AlgebraicGeometry TopologicalSpace

namespace SchemeGeometry.IdentityPullback

abbrev ClosedSetIdealAssignment := ∀ X : Scheme.{u}, Closeds ↥X → X.IdealSheafData

structure IntersectingIrreduciblePair (W : Scheme.{u}) where
  S1 : Set ↥W
  locusSet : Set ↥W
  pt1 : ↥W
  secondPt : ↥W
  pt : ↥W
  isOpenS1 : IsClosed S1
  isOpenS2 : IsClosed locusSet
  s1Def : IsIrreducible S1
  s2Def : IsIrreducible locusSet
  isGeneric1 : IsGenericPoint pt1 S1
  isGeneric2 : IsGenericPoint secondPt locusSet
  ptMem1 : pt ∈ S1
  ptMem2 : pt ∈ locusSet

def IdealsAgreeNear {W : Scheme.{u}} (I J : W.IdealSheafData) (x : ↥W) : Prop :=
  ∃ U : W.Opens, x ∈ U ∧ I.comap U.ι = J.comap U.ι

theorem ideals_agree_near_iff {W : Scheme.{u}} (I J : W.IdealSheafData) (x : ↥W) :
    IdealsAgreeNear I J x ↔ ∃ U : W.Opens, x ∈ U ∧ I.comap U.ι = J.comap U.ι := Iff.rfl

theorem ideals_agree_near_symm {W : Scheme.{u}} {I J : W.IdealSheafData} {x : ↥W}
    (h : IdealsAgreeNear I J x) : IdealsAgreeNear J I x := by
  obtain ⟨U, hU, hExpandEq⟩ := h
  exact ⟨U, hU, hExpandEq.symm⟩

structure ClosedSetIdealLaws (V : ClosedSetIdealAssignment.{u}) : Prop where
  comapInf : ∀ (W : Scheme.{u}) (U : W.Opens) (I J : W.IdealSheafData)
      (y : ↥(U.toScheme)), IdealsAgreeNear I J (U.ι.base y) →
      IdealsAgreeNear (I.comap U.ι) (J.comap U.ι) y
  idealTrans : ∀ (W : Scheme.{u}) (I J K : W.IdealSheafData) (x : ↥W),
      IdealsAgreeNear I J x → IdealsAgreeNear J K x → IdealsAgreeNear I K x
  comap_mul : ∀ (W X : Scheme.{u}) (f : X ⟶ W) (I J : W.IdealSheafData),
      (I * J).comap f = I.comap f * J.comap f
  base_comp : ∀ (X Y Z : Scheme.{u}) (f : X ⟶ Y) (g : Y ⟶ Z) (x : ↥X),
      (f ≫ g).base x = g.base (f.base x)
  isClosed_support : ∀ (W : Scheme.{u}) (I : W.IdealSheafData),
      IsClosed (I.support : Set ↥W)
  closedEmbedding : ∀ (W : Scheme.{u}) (I : W.IdealSheafData),
      Topology.IsClosedEmbedding ⇑I.subschemeι.base
  openEmbedding : ∀ (W : Scheme.{u}) (U : W.Opens), Topology.IsEmbedding ⇑U.ι.base
  isOpenOpens : ∀ (W : Scheme.{u}) (U : W.Opens), IsOpen (U : Set ↥W)
  order_at_comap_smooth : ∀ (W : Scheme.{u}) (U : W.Opens) (I : W.IdealSheafData)
      (y : ↥(U.toScheme)), orderAt (I.comap U.ι) y = orderAt I (U.ι.base y)
  supportInf : ∀ (W : Scheme.{u}) (I J : W.IdealSheafData) (x : ↥W),
      IdealsAgreeNear I J x → orderAt I x = orderAt J x
  supportProp : ∀ (k : Type u) [Field k] (W : Scheme.{u})
      (p : W ⟶ Spec (CommRingCat.of k)) (U : W.Opens) (D : (U.toScheme).IdealSheafData),
      IsSmoothEffectiveCartierDivisor (U.ι ≫ p) D →
      ∀ (T : Closeds ↥(D.subscheme)) (y : ↥(D.subscheme)),
        IsGenericPoint y (T : Set ↥(D.subscheme)) →
        (T : Set ↥(D.subscheme)) ∉ irreducibleComponents ↥(D.subscheme) →
        orderAt (V D.subscheme T) y = 1
  range_ι : ∀ (W : Scheme.{u}) (U : W.Opens), Set.range ⇑U.ι.base = (U : Set ↥W)
  range_subschemeι : ∀ (W : Scheme.{u}) (I : W.IdealSheafData),
      Set.range ⇑I.subschemeι.base = (I.support : Set ↥W)
  support_mul : ∀ (W : Scheme.{u}) (I J : W.IdealSheafData),
      ((I * J).support : Set ↥W) = (I.support : Set ↥W) ∪ (J.support : Set ↥W)
  supportIff : ∀ (W : Scheme.{u}) (I : W.IdealSheafData),
      SupportContainsNoComponent I →
      ∀ T ∈ irreducibleComponents ↥W, ¬ T ⊆ (I.support : Set ↥W)
  vanishingSupport : ∀ (W : Scheme.{u}) (T : Closeds ↥W),
      ((V W T).support : Set ↥W) = (T : Set ↥W)
  top_mul : ∀ (W : Scheme.{u}) (I : W.IdealSheafData), (⊤ : W.IdealSheafData) * I = I
  restrictIdeal : ∀ (W : Scheme.{u}) (I : W.IdealSheafData) (U : W.Opens)
      (D : (U.toScheme).IdealSheafData) (T : Closeds ↥W) (T' : Closeds ↥(D.subscheme))
      (y : ↥(D.subscheme)),
      (T' : Set ↥(D.subscheme)) = (D.subschemeι ≫ U.ι).base ⁻¹' (T : Set ↥W) →
      (U.ι.base ⁻¹' (T : Set ↥W)) ⊆ (D.support : Set ↥(U.toScheme)) →
      IdealsAgreeNear I (V W T) ((D.subschemeι ≫ U.ι).base y) →
      IdealsAgreeNear ((I.comap U.ι).comap D.subschemeι) (V D.subscheme T') y
  restrictClosed : ∀ (W : Scheme.{u}) (T : Closeds ↥W) (U : W.Opens)
      (T' : Closeds ↥(U.toScheme)),
      (T' : Set ↥(U.toScheme)) = U.ι.base ⁻¹' (T : Set ↥W) →
      (V W T).comap U.ι = V U.toScheme T'

theorem mem_support_iff_of_agree_near {V : ClosedSetIdealAssignment.{u}} (hV : ClosedSetIdealLaws V)
    {W : Scheme.{u}} {I J : W.IdealSheafData} {x : ↥W} (h : IdealsAgreeNear I J x) :
    x ∈ (I.support : Set ↥W) ↔ x ∈ (J.support : Set ↥W) := by
  have h1 := hV.supportInf W I J x h
  constructor
  · intro hx
    have hx' : (1 : ℕ∞) ≤ orderAt I x := (one_le_order_at_iff_mem_support I x).2 hx
    refine (one_le_order_at_iff_mem_support J x).1 ?_
    rw [← h1]
    exact hx'
  · intro hx
    have hx' : (1 : ℕ∞) ≤ orderAt J x := (one_le_order_at_iff_mem_support J x).2 hx
    refine (one_le_order_at_iff_mem_support I x).1 ?_
    rw [h1]
    exact hx'

def TowerBaseLocusFinite (V : ClosedSetIdealAssignment.{u}) {k : Type u} [Field k] (W : Scheme.{u})
    (_p : W ⟶ Spec (CommRingCat.of k)) (I : W.IdealSheafData) (m : ℕ) (Mem : Set ↥W)
    (Z : W.IdealSheafData) : Prop :=
  ∀ C : IntersectingIrreduciblePair W, m = 1 → C.S1 ⊆ (Z.support : Set ↥W) →
    C.secondPt ∉ (Z.support : Set ↥W) → C.pt1 ∉ Mem → C.secondPt ∉ Mem →
    IdealsAgreeNear I (V W ⟨C.S1, C.isOpenS1⟩) C.pt1 → orderAt I C.pt1 = 1 →
    C.secondPt ∈ (I.support : Set ↥W) → False

def ResidualPairExclusion (V : ClosedSetIdealAssignment.{u}) {k : Type u} [Field k] (W : Scheme.{u})
    (p : W ⟶ Spec (CommRingCat.of k)) (N : W.IdealSheafData) (μ : ℕ) (Mem : Set ↥W)
    (Z : W.IdealSheafData) : Prop :=
  TowerBaseLocusFinite V W p N μ Mem Z

theorem residual_pair_exclusion_iff (V : ClosedSetIdealAssignment.{u}) {k : Type u} [Field k]
    (W : Scheme.{u}) (p : W ⟶ Spec (CommRingCat.of k)) (N : W.IdealSheafData) (μ : ℕ)
    (Mem : Set ↥W) (Z : W.IdealSheafData) :
    ResidualPairExclusion V W p N μ Mem Z ↔ TowerBaseLocusFinite V W p N μ Mem Z := Iff.rfl

theorem isInducing_subscheme_comp_open {V : ClosedSetIdealAssignment.{u}} (hV : ClosedSetIdealLaws V)
    (W : Scheme.{u}) (U : W.Opens) (D : (U.toScheme).IdealSheafData) :
    Topology.IsInducing ⇑(D.subschemeι ≫ U.ι).base := by
  have h1 : Topology.IsInducing ⇑D.subschemeι.base :=
    (hV.closedEmbedding U.toScheme D).toIsEmbedding.toIsInducing
  have h2 : Topology.IsInducing ⇑U.ι.base := (hV.openEmbedding W U).toIsInducing
  have hFun : ⇑(D.subschemeι ≫ U.ι).base = ⇑U.ι.base ∘ ⇑D.subschemeι.base := by
    funext y
    exact hV.base_comp _ _ _ D.subschemeι U.ι y
  rw [hFun]
  exact h2.comp h1

theorem generic_point_subscheme_preimage {V : ClosedSetIdealAssignment.{u}} (hV : ClosedSetIdealLaws V)
    (W : Scheme.{u}) (U : W.Opens) (D : (U.toScheme).IdealSheafData) (T : Set ↥W)
    (ξ : ↥W) (hξ : IsGenericPoint ξ T) (y : ↥(D.subscheme))
    (hy : (D.subschemeι ≫ U.ι).base y = ξ) :
    IsGenericPoint y ((D.subschemeι ≫ U.ι).base ⁻¹' T) :=
  generic_point_preimage_of_inducing (isInducing_subscheme_comp_open hV W U D) hξ hy

theorem isClosed_subscheme_preimage {V : ClosedSetIdealAssignment.{u}} (hV : ClosedSetIdealLaws V)
    (W : Scheme.{u}) (U : W.Opens) (D : (U.toScheme).IdealSheafData) (T : Set ↥W)
    (hT : IsClosed T) :
    IsClosed ((D.subschemeι ≫ U.ι).base ⁻¹' T) :=
  hT.preimage (isInducing_subscheme_comp_open hV W U D).continuous

theorem exists_global_lift {V : ClosedSetIdealAssignment.{u}} (hV : ClosedSetIdealLaws V)
    (W : Scheme.{u}) (U : W.Opens) (D : (U.toScheme).IdealSheafData) (T : Set ↥W)
    (hT : U.ι.base ⁻¹' T ⊆ (D.support : Set ↥(U.toScheme)))
    (x : ↥W) (hxU : x ∈ (U : Set ↥W)) (hMemT13 : x ∈ T) :
    ∃ y : ↥(D.subscheme), (D.subschemeι ≫ U.ι).base y = x := by
  have hx : x ∈ Set.range ⇑U.ι.base := by
    rw [hV.range_ι W U]
    exact hxU
  obtain ⟨y₀, hy₀⟩ := hx
  have hy0Mem : y₀ ∈ (D.support : Set ↥(U.toScheme)) := by
    refine hT ?_
    have h' : U.ι.base y₀ ∈ T := by
      rw [hy₀]
      exact hMemT13
    exact h'
  have hy0Range : y₀ ∈ Set.range ⇑D.subschemeι.base := by
    rw [hV.range_subschemeι U.toScheme D]
    exact hy0Mem
  obtain ⟨y, hy⟩ := hy0Range
  refine ⟨y, ?_⟩
  rw [hV.base_comp _ _ _ D.subschemeι U.ι y, hy, hy₀]

theorem false_of_open_support_on_subscheme {V : ClosedSetIdealAssignment.{u}} (hV : ClosedSetIdealLaws V)
    (W : Scheme.{u}) (N Z : W.IdealSheafData) (C : IntersectingIrreduciblePair W) (U : W.Opens)
    (H : (U.toScheme).IdealSheafData)
    (hPtMemOpen : C.pt ∈ (U : Set ↥W)) (hPtZ : C.pt ∈ (Z.support : Set ↥W))
    (hSubset56 : ((Z.comap U.ι).support : Set ↥(U.toScheme)) ⊆ (H.support : Set ↥(U.toScheme)))
    (hSupportSub4 : ((N.comap U.ι).support : Set ↥(U.toScheme)) ⊆ (H.support : Set ↥(U.toScheme)))
    (hopen : IsOpen (H.subschemeι.base ⁻¹' ((Z.comap U.ι).support : Set ↥(U.toScheme))))
    (hS2_2 : C.secondPt ∉ (Z.support : Set ↥W))
    (hPt2Mem : C.secondPt ∈ (N.support : Set ↥W)) : False := by
  have hOpen4 : IsOpen ((U : Set ↥W)) := hV.isOpenOpens W U
  have hPt2U0 : C.secondPt ∈ (U : Set ↥W) :=
    (C.isGeneric2.mem_open_set_iff hOpen4).mpr ⟨C.pt, C.ptMem2, hPtMemOpen⟩
  have hClosureSubset : ⇑U.ι.base ⁻¹' (Z.support : Set ↥W) ⊆ (H.support : Set ↥(U.toScheme)) := by
    rw [← support_comap_eq_preimage]
    exact hSubset56
  have hPreSub : ⇑U.ι.base ⁻¹' (N.support : Set ↥W) ⊆ (H.support : Set ↥(U.toScheme)) := by
    rw [← support_comap_eq_preimage]
    exact hSupportSub4
  obtain ⟨genericPt, hy0⟩ := exists_global_lift hV W U H (Z.support : Set ↥W) hClosureSubset C.pt hPtMemOpen hPtZ
  obtain ⟨y2, hy2⟩ := exists_global_lift hV W U H (N.support : Set ↥W) hPreSub C.secondPt hPt2U0 hPt2Mem
  have hCurveAux5 : IsGenericPoint y2 ((H.subschemeι ≫ U.ι).base ⁻¹' C.locusSet) :=
    generic_point_subscheme_preimage hV W U H C.locusSet C.secondPt C.isGeneric2 y2 hy2
  have hClosed9 : IsClosed (⇑H.subschemeι.base ⁻¹'
      ((Z.comap U.ι).support : Set ↥(U.toScheme))) :=
    (hV.isClosed_support U.toScheme (Z.comap U.ι)).preimage
      (hV.closedEmbedding U.toScheme H).continuous
  have hA : IsClopen (⇑H.subschemeι.base ⁻¹'
      ((Z.comap U.ι).support : Set ↥(U.toScheme))) := ⟨hClosed9, hopen⟩
  have hirr : IsIrreducible ((H.subschemeι ≫ U.ι).base ⁻¹' C.locusSet) := by
    rw [← hCurveAux5.def]
    exact isIrreducible_singleton.closure
  have hGenPre : genericPt ∈ ⇑H.subschemeι.base ⁻¹' ((Z.comap U.ι).support : Set ↥(U.toScheme)) := by
    rw [support_comap_eq_preimage]
    show U.ι.base (H.subschemeι.base genericPt) ∈ (Z.support : Set ↥W)
    rw [← hV.base_comp _ _ _ H.subschemeι U.ι genericPt, hy0]
    exact hPtZ
  have hGenMax : genericPt ∈ (H.subschemeι ≫ U.ι).base ⁻¹' C.locusSet := by
    show (H.subschemeι ≫ U.ι).base genericPt ∈ C.locusSet
    rw [hy0]
    exact C.ptMem2
  have hsub := hirr.isPreirreducible.isPreconnected.subset_isClopen hA ⟨genericPt, hGenMax, hGenPre⟩
  have hy2Pre : y2 ∈ ⇑H.subschemeι.base ⁻¹' ((Z.comap U.ι).support : Set ↥(U.toScheme)) :=
    hsub hCurveAux5.mem
  apply hS2_2
  rw [support_comap_eq_preimage] at hy2Pre
  have h' : U.ι.base (H.subschemeι.base y2) ∈ (Z.support : Set ↥W) := hy2Pre
  rw [← hV.base_comp _ _ _ H.subschemeι U.ι y2, hy2] at h'
  exact h'

private theorem exclude_pair_of_support_subset_mem {V : ClosedSetIdealAssignment.{u}} {k : Type u} [Field k]
    {W : Scheme.{u}} {p : W ⟶ Spec (CommRingCat.of k)} (I : W.IdealSheafData) (m : ℕ)
    {Mem : Set ↥W} {Z : W.IdealSheafData} (h : (Z.support : Set ↥W) ⊆ Mem) :
    TowerBaseLocusFinite V W p I m Mem Z := by
  intro C _ hS1 _ hPt1Not _ _ _ _
  exact hPt1Not (h (hS1 C.isGeneric1.mem))

private theorem exclude_pair_of_two_le_mark {V : ClosedSetIdealAssignment.{u}} {k : Type u} [Field k]
    {W : Scheme.{u}} {p : W ⟶ Spec (CommRingCat.of k)} (I : W.IdealSheafData) (m : ℕ)
    {Mem : Set ↥W} {Z : W.IdealSheafData} (hm : 2 ≤ m) :
    TowerBaseLocusFinite V W p I m Mem Z := by
  intro _ hm1 _ _ _ _ _ _ _
  omega

private theorem exclude_pair_of_product {V : ClosedSetIdealAssignment.{u}} (hV : ClosedSetIdealLaws V)
    {k : Type u} [Field k] {W : Scheme.{u}} {p : W ⟶ Spec (CommRingCat.of k)}
    {I : W.IdealSheafData} {m : ℕ} {Mem : Set ↥W} {Z : W.IdealSheafData}
    (M N : W.IdealSheafData) (μ : ℕ) (hI : I = M * N)
    (hM : (M.support : Set ↥W) ⊆ Mem) (hMultLe3 : m ≤ μ)
    (hDataZ : (Z.support : Set ↥W) ⊆ orderLocus N μ)
    (ih : TowerBaseLocusFinite V W p N μ Mem Z) : TowerBaseLocusFinite V W p I m Mem Z := by
  intro C hm1 hS1 hS2_2 hPt1Not hPt2Not hAgree hOrderOne6 hPt2I
  have hPt1S1 : C.pt1 ∈ C.S1 := C.isGeneric1.mem
  have hM1 : C.pt1 ∉ (M.support : Set ↥W) := fun hh => hPt1Not (hM hh)
  have hM2 : C.secondPt ∉ (M.support : Set ↥W) := fun hh => hPt2Not (hM hh)
  obtain ⟨Uc, hPt1Uc, hMTop⟩ : ∃ Uc : W.Opens, C.pt1 ∈ Uc ∧ M.comap Uc.ι = ⊤ :=
    ⟨⟨(M.support : Set ↥W)ᶜ, (hV.isClosed_support W M).isOpen_compl⟩, hM1,
      comap_eq_top_of_disjoint_support M _ disjoint_compl_left⟩
  have hLocalPt1 : IdealsAgreeNear I N C.pt1 :=
    ⟨Uc, hPt1Uc, by rw [hI, hV.comap_mul, hMTop, hV.top_mul]⟩
  have hAN : IdealsAgreeNear N (V W ⟨C.S1, C.isOpenS1⟩) C.pt1 :=
    hV.idealTrans W N I (V W ⟨C.S1, C.isOpenS1⟩) C.pt1 (ideals_agree_near_symm hLocalPt1) hAgree
  have hMBound : orderAt M C.pt1 = 0 := (order_at_eq_zero_iff M C.pt1).2 hM1
  have hle : orderAt N C.pt1 ≤ 1 := by
    have h2 := add_order_at_le_order_at_mul M N C.pt1
    rw [hMBound, zero_add, ← hI, hOrderOne6] at h2
    exact h2
  have hValUpper : (μ : ℕ∞) ≤ orderAt N C.pt1 := (mem_order_locus_iff N μ C.pt1).1 (hDataZ (hS1 hPt1S1))
  have hMuLe3 : μ ≤ 1 := by exact_mod_cast le_trans hValUpper hle
  have hμ1 : μ = 1 := by omega
  have hValBound3 : orderAt N C.pt1 = 1 := by
    refine le_antisymm hle ?_
    rw [hμ1] at hValUpper
    exact_mod_cast hValUpper
  have hPt2N : C.secondPt ∈ (N.support : Set ↥W) := by
    rw [hI, hV.support_mul] at hPt2I
    rcases (Set.mem_union _ _ _).1 hPt2I with h' | h'
    · exact absurd h' hM2
    · exact h'
  exact ih C hμ1 hS1 hS2_2 hPt1Not hPt2Not hAN hValBound3 hPt2N

private theorem false_of_pair_exclusion_on_open {V : ClosedSetIdealAssignment.{u}} (hV : ClosedSetIdealLaws V)
    {k : Type u} [Field k] {W : Scheme.{u}} {p : W ⟶ Spec (CommRingCat.of k)}
    {I : W.IdealSheafData} {m : ℕ} {Mem : Set ↥W} {Z : W.IdealSheafData}
    (U₀ : W.Opens) (C : IntersectingIrreduciblePair W) (hPtMemOpen : C.pt ∈ (U₀ : Set ↥W))
    (key : TowerBaseLocusFinite V U₀.toScheme (U₀.ι ≫ p) (I.comap U₀.ι) m (⇑U₀.ι.base ⁻¹' Mem)
      (Z.comap U₀.ι))
    (hm1 : m = 1) (hS1 : C.S1 ⊆ (Z.support : Set ↥W)) (hS2_2 : C.secondPt ∉ (Z.support : Set ↥W))
    (hPt1Not : C.pt1 ∉ Mem) (hPt2Not : C.secondPt ∉ Mem)
    (hAgree : IdealsAgreeNear I (V W ⟨C.S1, C.isOpenS1⟩) C.pt1) (hOrderOne6 : orderAt I C.pt1 = 1)
    (hPt2I : C.secondPt ∈ (I.support : Set ↥W)) : False := by
  have hOpen4 : IsOpen ((U₀ : Set ↥W)) := hV.isOpenOpens W U₀
  have hPt1U0 : C.pt1 ∈ (U₀ : Set ↥W) :=
    (C.isGeneric1.mem_open_set_iff hOpen4).mpr ⟨C.pt, C.ptMem1, hPtMemOpen⟩
  have hPt2U0 : C.secondPt ∈ (U₀ : Set ↥W) :=
    (C.isGeneric2.mem_open_set_iff hOpen4).mpr ⟨C.pt, C.ptMem2, hPtMemOpen⟩
  have hrange : Set.range ⇑U₀.ι.base = (U₀ : Set ↥W) := hV.range_ι W U₀
  obtain ⟨x1, hx1⟩ : ∃ y, U₀.ι.base y = C.pt1 := by
    rw [← Set.mem_range, hrange]; exact hPt1U0
  obtain ⟨scaled_C_zero_add_beta_le_C_zero_aux, hx2⟩ : ∃ y, U₀.ι.base y = C.secondPt := by
    rw [← Set.mem_range, hrange]; exact hPt2U0
  obtain ⟨x0, hx0⟩ : ∃ y, U₀.ι.base y = C.pt := by
    rw [← Set.mem_range, hrange]; exact hPtMemOpen
  have hcont : Continuous ⇑U₀.ι.base := (hV.openEmbedding W U₀).continuous
  have hg1 : IsGenericPoint x1 (⇑U₀.ι.base ⁻¹' C.S1) :=
    generic_point_preimage_of_inducing (hV.openEmbedding W U₀).toIsInducing C.isGeneric1 hx1
  have hg2 : IsGenericPoint scaled_C_zero_add_beta_le_C_zero_aux (⇑U₀.ι.base ⁻¹' C.locusSet) :=
    generic_point_preimage_of_inducing (hV.openEmbedding W U₀).toIsInducing C.isGeneric2 hx2
  refine key
    { S1 := ⇑U₀.ι.base ⁻¹' C.S1
      locusSet := ⇑U₀.ι.base ⁻¹' C.locusSet
      pt1 := x1
      secondPt := scaled_C_zero_add_beta_le_C_zero_aux
      pt := x0
      isOpenS1 := C.isOpenS1.preimage hcont
      isOpenS2 := C.isOpenS2.preimage hcont
      s1Def := by
        rw [← hg1.def]
        exact isIrreducible_singleton.closure
      s2Def := by
        rw [← hg2.def]
        exact isIrreducible_singleton.closure
      isGeneric1 := hg1
      isGeneric2 := hg2
      ptMem1 := by
        show U₀.ι.base x0 ∈ C.S1
        rw [hx0]; exact C.ptMem1
      ptMem2 := by
        show U₀.ι.base x0 ∈ C.locusSet
        rw [hx0]; exact C.ptMem2 }
    hm1 ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · rw [support_comap_eq_preimage]
    exact Set.preimage_mono hS1
  · rw [support_comap_eq_preimage]
    intro hcon
    apply hS2_2
    have h' : U₀.ι.base scaled_C_zero_add_beta_le_C_zero_aux ∈ (Z.support : Set ↥W) := hcon
    rwa [hx2] at h'
  · intro hcon
    apply hPt1Not
    have h' : U₀.ι.base x1 ∈ Mem := hcon
    rwa [hx1] at h'
  · intro hcon
    apply hPt2Not
    have h' : U₀.ι.base scaled_C_zero_add_beta_le_C_zero_aux ∈ Mem := hcon
    rwa [hx2] at h'
  · have h1 : IdealsAgreeNear I (V W ⟨C.S1, C.isOpenS1⟩) (U₀.ι.base x1) := by
      rw [hx1]; exact hAgree
    have h2 := hV.comapInf W U₀ I (V W ⟨C.S1, C.isOpenS1⟩) x1 h1
    rw [hV.restrictClosed W ⟨C.S1, C.isOpenS1⟩ U₀
      ⟨⇑U₀.ι.base ⁻¹' C.S1, C.isOpenS1.preimage hcont⟩ rfl] at h2
    exact h2
  · show orderAt (I.comap U₀.ι) x1 = 1
    rw [hV.order_at_comap_smooth W U₀ I x1, hx1]
    exact hOrderOne6
  · show scaled_C_zero_add_beta_le_C_zero_aux ∈ ((I.comap U₀.ι).support : Set ↥(U₀.toScheme))
    rw [support_comap_eq_preimage]
    show U₀.ι.base scaled_C_zero_add_beta_le_C_zero_aux ∈ (I.support : Set ↥W)
    rw [hx2]
    exact hPt2I

private theorem exclude_pair_of_local_exclusion {V : ClosedSetIdealAssignment.{u}} (hV : ClosedSetIdealLaws V)
    {k : Type u} [Field k] {W : Scheme.{u}} {p : W ⟶ Spec (CommRingCat.of k)}
    {I : W.IdealSheafData} {m : ℕ} {Mem : Set ↥W} {Z : W.IdealSheafData}
    (U : ∀ z : ↥W, z ∈ Z.support → W.Opens)
    (hU : ∀ (z : ↥W) (hz : z ∈ Z.support), z ∈ U z hz)
    (ih : ∀ (z : ↥W) (hz : z ∈ Z.support),
      TowerBaseLocusFinite V (U z hz).toScheme ((U z hz).ι ≫ p) (I.comap (U z hz).ι) m
        (⇑(U z hz).ι.base ⁻¹' Mem) (Z.comap (U z hz).ι)) :
    TowerBaseLocusFinite V W p I m Mem Z := by
  intro C hm1 hS1 hS2_2 hPt1Not hPt2Not hAgree hOrderOne6 hPt2I
  have hz : C.pt ∈ Z.support := hS1 C.ptMem1
  exact false_of_pair_exclusion_on_open hV (U C.pt hz) C (hU C.pt hz) (ih C.pt hz) hm1 hS1 hS2_2
    hPt1Not hPt2Not hAgree hOrderOne6 hPt2I

private theorem false_of_subscheme_pair_exclusion {V : ClosedSetIdealAssignment.{u}} (hV : ClosedSetIdealLaws V)
    {k : Type u} [Field k] {W : Scheme.{u}} {p : W ⟶ Spec (CommRingCat.of k)}
    {N : W.IdealSheafData} {μ : ℕ} {Mem : Set ↥W} {Z : W.IdealSheafData}
    (C : IntersectingIrreduciblePair W) (U₀ : W.Opens) (H₀ : (U₀.toScheme).IdealSheafData)
    (localIdeal : (H₀.subscheme).IdealSheafData)
    (hPtMemOpen : C.pt ∈ (U₀ : Set ↥W))
    (hH : IsSmoothEffectiveCartierDivisor (U₀.ι ≫ p) H₀)
    (hSupportSub4 : ((N.comap U₀.ι).support : Set ↥(U₀.toScheme)) ⊆
      (H₀.support : Set ↥(U₀.toScheme)))
    (hSubset56 : ((Z.comap U₀.ι).support : Set ↥(U₀.toScheme)) ⊆
      (H₀.support : Set ↥(U₀.toScheme)))
    (hcomp : SupportContainsNoComponent localIdeal)
    (hloc : ∀ x : ↥(H₀.subscheme), (H₀.subschemeι ≫ U₀.ι).base x ∉ Mem →
      ∃ V' : (H₀.subscheme).Opens, x ∈ V' ∧
        localIdeal.comap V'.ι = ((N.comap U₀.ι).comap H₀.subschemeι).comap V'.ι)
    (key : TowerBaseLocusFinite V H₀.subscheme (H₀.subschemeι ≫ (U₀.ι ≫ p)) localIdeal μ
      (⇑(H₀.subschemeι ≫ U₀.ι).base ⁻¹' Mem) ((Z.comap U₀.ι).comap H₀.subschemeι))
    (hm1 : μ = 1) (hS1 : C.S1 ⊆ (Z.support : Set ↥W)) (hS2_2 : C.secondPt ∉ (Z.support : Set ↥W))
    (hPt1Not : C.pt1 ∉ Mem) (hPt2Not : C.secondPt ∉ Mem)
    (hAgree : IdealsAgreeNear N (V W ⟨C.S1, C.isOpenS1⟩) C.pt1) (hOrderOne7 : orderAt N C.pt1 = 1)
    (hPt2Mem : C.secondPt ∈ (N.support : Set ↥W)) : False := by
  have hPtZ : C.pt ∈ (Z.support : Set ↥W) := hS1 C.ptMem1
  have hOpen4 : IsOpen ((U₀ : Set ↥W)) := hV.isOpenOpens W U₀
  have hPt1U0 : C.pt1 ∈ (U₀ : Set ↥W) :=
    (C.isGeneric1.mem_open_set_iff hOpen4).mpr ⟨C.pt, C.ptMem1, hPtMemOpen⟩
  have hPt2U0 : C.secondPt ∈ (U₀ : Set ↥W) :=
    (C.isGeneric2.mem_open_set_iff hOpen4).mpr ⟨C.pt, C.ptMem2, hPtMemOpen⟩
  have hClosureSubset : ⇑U₀.ι.base ⁻¹' (Z.support : Set ↥W) ⊆ (H₀.support : Set ↥(U₀.toScheme)) := by
    rw [← support_comap_eq_preimage]
    exact hSubset56
  have hPreSub : ⇑U₀.ι.base ⁻¹' (N.support : Set ↥W) ⊆ (H₀.support : Set ↥(U₀.toScheme)) := by
    rw [← support_comap_eq_preimage]
    exact hSupportSub4
  obtain ⟨one_le_y, hy1⟩ := exists_global_lift hV W U₀ H₀ (Z.support : Set ↥W) hClosureSubset C.pt1 hPt1U0
    (hS1 C.isGeneric1.mem)
  obtain ⟨genericPt, hy0⟩ := exists_global_lift hV W U₀ H₀ (Z.support : Set ↥W) hClosureSubset C.pt hPtMemOpen hPtZ
  obtain ⟨y2, hy2⟩ := exists_global_lift hV W U₀ H₀ (N.support : Set ↥W) hPreSub C.secondPt hPt2U0
    hPt2Mem
  have hCompatAux2 : IsGenericPoint one_le_y ((H₀.subschemeι ≫ U₀.ι).base ⁻¹' C.S1) :=
    generic_point_subscheme_preimage hV W U₀ H₀ C.S1 C.pt1 C.isGeneric1 one_le_y hy1
  have hCurveAux5 : IsGenericPoint y2 ((H₀.subschemeι ≫ U₀.ι).base ⁻¹' C.locusSet) :=
    generic_point_subscheme_preimage hV W U₀ H₀ C.locusSet C.secondPt C.isGeneric2 y2 hy2
  have hConstLower : IsClosed ((H₀.subschemeι ≫ U₀.ι).base ⁻¹' C.S1) :=
    isClosed_subscheme_preimage hV W U₀ H₀ C.S1 C.isOpenS1
  have hPowUpper : IsClosed ((H₀.subschemeι ≫ U₀.ι).base ⁻¹' C.locusSet) :=
    isClosed_subscheme_preimage hV W U₀ H₀ C.locusSet C.isOpenS2
  have hA1 : IdealsAgreeNear localIdeal ((N.comap U₀.ι).comap H₀.subschemeι) one_le_y := by
    refine hloc one_le_y ?_
    rw [hy1]
    exact hPt1Not
  have hA2 : IdealsAgreeNear ((N.comap U₀.ι).comap H₀.subschemeι)
      (V H₀.subscheme ⟨(H₀.subschemeι ≫ U₀.ι).base ⁻¹' C.S1, hConstLower⟩) one_le_y := by
    refine hV.restrictIdeal W N U₀ H₀ ⟨C.S1, C.isOpenS1⟩
      ⟨(H₀.subschemeι ≫ U₀.ι).base ⁻¹' C.S1, hConstLower⟩ one_le_y rfl ?_ ?_
    · exact fun a ha => hClosureSubset (Set.preimage_mono hS1 ha)
    · rw [hy1]
      exact hAgree
  have hAuxBound3 : IdealsAgreeNear localIdeal (V H₀.subscheme ⟨(H₀.subschemeι ≫ U₀.ι).base ⁻¹' C.S1, hConstLower⟩) one_le_y :=
    hV.idealTrans H₀.subscheme localIdeal ((N.comap U₀.ι).comap H₀.subschemeι)
      (V H₀.subscheme ⟨(H₀.subschemeι ≫ U₀.ι).base ⁻¹' C.S1, hConstLower⟩) one_le_y hA1 hA2
  have hY1Supp : one_le_y ∈ (localIdeal.support : Set ↥(H₀.subscheme)) := by
    refine (mem_support_iff_of_agree_near hV hAuxBound3).2 ?_
    rw [hV.vanishingSupport]
    exact hCompatAux2.mem
  have hNotMemS1 : ((H₀.subschemeι ≫ U₀.ι).base ⁻¹' C.S1) ∉
      irreducibleComponents ↥(H₀.subscheme) := by
    intro hmem
    refine hV.supportIff H₀.subscheme localIdeal hcomp _ hmem ?_
    rw [← hCompatAux2.def]
    exact (hV.isClosed_support H₀.subscheme localIdeal).closure_subset_iff.mpr
      (Set.singleton_subset_iff.mpr hY1Supp)
  have hOrdOne : orderAt (V H₀.subscheme ⟨(H₀.subschemeι ≫ U₀.ι).base ⁻¹' C.S1, hConstLower⟩) one_le_y = 1 :=
    hV.supportProp k W p U₀ H₀ hH
      ⟨(H₀.subschemeι ≫ U₀.ι).base ⁻¹' C.S1, hConstLower⟩ one_le_y hCompatAux2 hNotMemS1
  have hOrdEqOne : orderAt localIdeal one_le_y = 1 := by
    rw [hV.supportInf H₀.subscheme localIdeal
      (V H₀.subscheme ⟨(H₀.subschemeι ≫ U₀.ι).base ⁻¹' C.S1, hConstLower⟩) one_le_y hAuxBound3]
    exact hOrdOne
  have hDvdProd2 : IdealsAgreeNear localIdeal ((N.comap U₀.ι).comap H₀.subschemeι) y2 := by
    refine hloc y2 ?_
    rw [hy2]
    exact hPt2Not
  have hY2Supp : y2 ∈ (localIdeal.support : Set ↥(H₀.subscheme)) := by
    refine (mem_support_iff_of_agree_near hV hDvdProd2).2 ?_
    rw [support_comap_eq_preimage, support_comap_eq_preimage]
    show U₀.ι.base (H₀.subschemeι.base y2) ∈ (N.support : Set ↥W)
    rw [← hV.base_comp _ _ _ H₀.subschemeι U₀.ι y2, hy2]
    exact hPt2Mem
  refine key
    { S1 := (H₀.subschemeι ≫ U₀.ι).base ⁻¹' C.S1
      locusSet := (H₀.subschemeι ≫ U₀.ι).base ⁻¹' C.locusSet
      pt1 := one_le_y
      secondPt := y2
      pt := genericPt
      isOpenS1 := hConstLower
      isOpenS2 := hPowUpper
      s1Def := by
        rw [← hCompatAux2.def]
        exact isIrreducible_singleton.closure
      s2Def := by
        rw [← hCurveAux5.def]
        exact isIrreducible_singleton.closure
      isGeneric1 := hCompatAux2
      isGeneric2 := hCurveAux5
      ptMem1 := by
        show (H₀.subschemeι ≫ U₀.ι).base genericPt ∈ C.S1
        rw [hy0]; exact C.ptMem1
      ptMem2 := by
        show (H₀.subschemeι ≫ U₀.ι).base genericPt ∈ C.locusSet
        rw [hy0]; exact C.ptMem2 }
    hm1 ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · rw [support_comap_eq_preimage, support_comap_eq_preimage]
    intro a ha
    show U₀.ι.base (H₀.subschemeι.base a) ∈ (Z.support : Set ↥W)
    rw [← hV.base_comp _ _ _ H₀.subschemeι U₀.ι a]
    exact hS1 ha
  · rw [support_comap_eq_preimage, support_comap_eq_preimage]
    intro hcon
    apply hS2_2
    have h' : U₀.ι.base (H₀.subschemeι.base y2) ∈ (Z.support : Set ↥W) := hcon
    rw [← hV.base_comp _ _ _ H₀.subschemeι U₀.ι y2, hy2] at h'
    exact h'
  · intro hcon
    apply hPt1Not
    have h' : (H₀.subschemeι ≫ U₀.ι).base one_le_y ∈ Mem := hcon
    rwa [hy1] at h'
  · intro hcon
    apply hPt2Not
    have h' : (H₀.subschemeι ≫ U₀.ι).base y2 ∈ Mem := hcon
    rwa [hy2] at h'
  · exact hAuxBound3
  · exact hOrdEqOne
  · exact hY2Supp

private theorem exclude_pair_of_local_subschemes {V : ClosedSetIdealAssignment.{u}} (hV : ClosedSetIdealLaws V)
    {k : Type u} [Field k] {W : Scheme.{u}} {p : W ⟶ Spec (CommRingCat.of k)}
    {N : W.IdealSheafData} {μ : ℕ} {Mem : Set ↥W} {Z : W.IdealSheafData}
    (U : ∀ z : ↥W, z ∈ Z.support → W.Opens)
    (hU : ∀ (z : ↥W) (hz : z ∈ Z.support), z ∈ U z hz)
    (H : ∀ (z : ↥W) (hz : z ∈ Z.support), ((U z hz).toScheme).IdealSheafData)
    (hH : ∀ (z : ↥W) (hz : z ∈ Z.support), IsSmoothEffectiveCartierDivisor ((U z hz).ι ≫ p) (H z hz))
    (hSupportSub4 : ∀ (z : ↥W) (hz : z ∈ Z.support),
      ((N.comap (U z hz).ι).support : Set ↥((U z hz).toScheme)) ⊆
        ((H z hz).support : Set ↥((U z hz).toScheme)))
    (hSubset56 : ∀ (z : ↥W) (hz : z ∈ Z.support),
      ((Z.comap (U z hz).ι).support : Set ↥((U z hz).toScheme)) ⊆
        ((H z hz).support : Set ↥((U z hz).toScheme)))
    (J : ∀ (z : ↥W) (hz : z ∈ Z.support), Option (((H z hz)).subscheme).IdealSheafData)
    (hNone : ∀ (z : ↥W) (hz : z ∈ Z.support), J z hz = none →
      IsOpen (⇑(H z hz).subschemeι.base ⁻¹'
        ((Z.comap (U z hz).ι).support : Set ↥((U z hz).toScheme))))
    (hSome : ∀ (z : ↥W) (hz : z ∈ Z.support) (localIdeal : ((H z hz).subscheme).IdealSheafData),
      J z hz = some localIdeal → SupportContainsNoComponent localIdeal)
    (hJLocal : ∀ (z : ↥W) (hz : z ∈ Z.support) (localIdeal : ((H z hz).subscheme).IdealSheafData),
      J z hz = some localIdeal → ∀ x : ↥((H z hz).subscheme),
        ((H z hz).subschemeι ≫ (U z hz).ι).base x ∉ Mem →
        ∃ V' : ((H z hz).subscheme).Opens, x ∈ V' ∧
          localIdeal.comap V'.ι = ((N.comap (U z hz).ι).comap (H z hz).subschemeι).comap V'.ι)
    (ih : ∀ (z : ↥W) (hz : z ∈ Z.support) (localIdeal : ((H z hz).subscheme).IdealSheafData),
      J z hz = some localIdeal →
      TowerBaseLocusFinite V ((H z hz).subscheme) ((H z hz).subschemeι ≫ ((U z hz).ι ≫ p)) localIdeal μ
        (⇑((H z hz).subschemeι ≫ (U z hz).ι).base ⁻¹' Mem)
        ((Z.comap (U z hz).ι).comap (H z hz).subschemeι)) :
    TowerBaseLocusFinite V W p N μ Mem Z := by
  intro C hm1 hS1 hS2_2 hPt1Not hPt2Not hAgree hOrderOne6 hPt2Mem
  have hz : C.pt ∈ Z.support := hS1 C.ptMem1
  have hPtZ : C.pt ∈ (Z.support : Set ↥W) := hS1 C.ptMem1
  rcases hChoice9 : J C.pt hz with _ | localIdeal
  · exact false_of_open_support_on_subscheme hV W N Z C (U C.pt hz) (H C.pt hz) (hU C.pt hz) hPtZ
      (hSubset56 C.pt hz) (hSupportSub4 C.pt hz) (hNone C.pt hz hChoice9) hS2_2 hPt2Mem
  · exact false_of_subscheme_pair_exclusion hV C (U C.pt hz) (H C.pt hz) localIdeal (hU C.pt hz) (hH C.pt hz)
      (hSupportSub4 C.pt hz) (hSubset56 C.pt hz) (hSome C.pt hz localIdeal hChoice9) (hJLocal C.pt hz localIdeal hChoice9)
      (ih C.pt hz localIdeal hChoice9) hm1 hS1 hS2_2 hPt1Not hPt2Not hAgree hOrderOne6 hPt2Mem

theorem exclude_pair_of_ideal_condition {V : ClosedSetIdealAssignment.{u}} (hV : ClosedSetIdealLaws V)
    {k : Type u} [Field k] {W : Scheme.{u}} {p : W ⟶ Spec (CommRingCat.of k)}
    {I : W.IdealSheafData} {m : ℕ} {Mem : Set ↥W} {Z : W.IdealSheafData}
    (h : CenterCondition W p I m Mem Z) : TowerBaseLocusFinite V W p I m Mem Z := by
  refine CenterCondition.rec
    (motive_1 := fun W' p' I' m' boundary6 Z' _ => TowerBaseLocusFinite V W' p' I' m' boundary6 Z')
    (motive_2 := fun W' p' N' μ' boundary6 Z' _ => TowerBaseLocusFinite V W' p' N' μ' boundary6 Z')
    ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ h
  · intro W' p' I' m' boundary6 Z' hmem
    exact exclude_pair_of_support_subset_mem I' m' hmem
  · intro W' p' I' m' boundary6 Z' hm
    exact exclude_pair_of_two_le_mark I' m' hm
  · intro W' p' I' m' boundary6 Z' M' N' μ' hI' hM' hSimplify3 hZ' hClosedU hInduction
    exact exclude_pair_of_product hV M' N' μ' hI' hM' hSimplify3 hZ' hInduction
  · intro W' p' I' m' boundary6 Z' U' hU' hClosedU hInduction
    exact exclude_pair_of_local_exclusion hV U' hU' hInduction
  · intro W' p' N' μ' boundary6 Z' hmem
    exact exclude_pair_of_support_subset_mem N' μ' hmem
  · intro W' p' N' μ' boundary6 Z' hMultLe3
    exact exclude_pair_of_two_le_mark N' μ' hMultLe3
  · intro W' p' N' μ' boundary6 Z' U' hU' hClosedU hInduction
    exact exclude_pair_of_local_exclusion hV U' hU' hInduction
  · intro W' p' N' μ' boundary6 Z' U' hU' H' hBaseChange20 hNLe17 hSuppComap J' hJMem3 hJSub hJCard hJDisj hInduction
    exact exclude_pair_of_local_subschemes hV U' hU' H' hBaseChange20 hNLe17 hSuppComap J' hJMem3 hJSub hJCard hInduction

theorem residual_exclusion_of_condition {V : ClosedSetIdealAssignment.{u}} (hV : ClosedSetIdealLaws V)
    {k : Type u} [Field k] {W : Scheme.{u}} {p : W ⟶ Spec (CommRingCat.of k)}
    {N : W.IdealSheafData} {μ : ℕ} {Mem : Set ↥W} {Z : W.IdealSheafData}
    (h : AuxiliaryCenterCondition W p N μ Mem Z) : ResidualPairExclusion V W p N μ Mem Z := by
  show TowerBaseLocusFinite V W p N μ Mem Z
  refine AuxiliaryCenterCondition.rec
    (motive_1 := fun W' p' I' m' boundary6 Z' _ => TowerBaseLocusFinite V W' p' I' m' boundary6 Z')
    (motive_2 := fun W' p' N' μ' boundary6 Z' _ => TowerBaseLocusFinite V W' p' N' μ' boundary6 Z')
    ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ h
  · intro W' p' I' m' boundary6 Z' hmem
    exact exclude_pair_of_support_subset_mem I' m' hmem
  · intro W' p' I' m' boundary6 Z' hm
    exact exclude_pair_of_two_le_mark I' m' hm
  · intro W' p' I' m' boundary6 Z' M' N' μ' hI' hM' hSimplify3 hZ' hClosedU hInduction
    exact exclude_pair_of_product hV M' N' μ' hI' hM' hSimplify3 hZ' hInduction
  · intro W' p' I' m' boundary6 Z' U' hU' hClosedU hInduction
    exact exclude_pair_of_local_exclusion hV U' hU' hInduction
  · intro W' p' N' μ' boundary6 Z' hmem
    exact exclude_pair_of_support_subset_mem N' μ' hmem
  · intro W' p' N' μ' boundary6 Z' hMultLe3
    exact exclude_pair_of_two_le_mark N' μ' hMultLe3
  · intro W' p' N' μ' boundary6 Z' U' hU' hClosedU hInduction
    exact exclude_pair_of_local_exclusion hV U' hU' hInduction
  · intro W' p' N' μ' boundary6 Z' U' hU' H' hBaseChange20 hNLe17 hSuppComap J' hJMem3 hJSub hJCard hJDisj hInduction
    exact exclude_pair_of_local_subschemes hV U' hU' H' hBaseChange20 hNLe17 hSuppComap J' hJMem3 hJSub hJCard hInduction

end SchemeGeometry.IdentityPullback
