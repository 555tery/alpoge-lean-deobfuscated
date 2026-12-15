/- Reading edition
Proves that blowups combine over scheme coproducts, identifies pullbacks along
complementary opens, and establishes smoothness and properness results for coproducts and
empty sources.
-/

import Mathlib
import R.AdditionalResults.B.BlowupUniversalPropertyBasics
import R.AdditionalResults.B.BlowupDescentAlongOpenCovers
import R.AdditionalResults.S.SchemeCoproductClosedImmersions
import R.AdditionalResults.I.IdealSheafPullbacksAndSupports
import R.AdditionalResults.F.FunctorialResolutionByBlowupTowers

universe u

open CategoryTheory AlgebraicGeometry CategoryTheory.Limits

namespace SchemeGeometry

theorem isBlowup.of_is_iso_top {X X' : Scheme.{u}} (f : X' ⟶ X) [IsIso f] :
    isBlowup f (⊤ : X.IdealSheafData) := by
  refine And.intro (isCartier_comap_top f) ?_
  intro W g _
  refine ExistsUnique.intro (g ≫ inv f) ?_ ?_
  · simp
  · intro a ha
    rw [← ha]
    simp

theorem identity_is_blowup_top (X : Scheme.{u}) : isBlowup (𝟙 X) (⊤ : X.IdealSheafData) :=
  isBlowup.of_is_iso_top (𝟙 X)

theorem iso_hom_is_blowup_top {X X' : Scheme.{u}} (e : X' ≅ X) :
    isBlowup e.hom (⊤ : X.IdealSheafData) :=
  isBlowup.of_is_iso_top e.hom

theorem comap_eq_top_of_avoids_support {X X' : Scheme.{u}} (f : X' ⟶ X)
    (I : X.IdealSheafData) (h : ∀ x : X', f.base x ∉ I.support) :
    I.comap f = ⊤ := by
  have hs : (I.comap f).support = ⊥ := by
    rw [Scheme.IdealSheafData.support_comap]
    refine SetLike.ext fun x => ⟨fun hx => ?_, fun hx => ?_⟩
    · exact absurd (show f.base x ∈ I.support from hx) (h x)
    · exact (show False from hx).elim
  exact (Scheme.IdealSheafData.support_eq_bot_iff _).mp hs

private theorem inl_ker_support_eq_range (X Y : Scheme.{u}) :
    ((coprod.inl : X ⟶ X ⨿ Y).ker.support : Set ↥(X ⨿ Y))
      = Set.range ⇑(coprod.inl : X ⟶ X ⨿ Y).base := by
  rw [Scheme.Hom.support_ker]
  exact (is_closed_range_inl X Y).closure_eq

theorem inl_ker_comap_inr_eq_top (X Y : Scheme.{u}) :
    (coprod.inl : X ⟶ X ⨿ Y).ker.comap (coprod.inr : Y ⟶ X ⨿ Y) = ⊤ := by
  refine comap_eq_top_of_avoids_support (coprod.inr : Y ⟶ X ⨿ Y)
    ((coprod.inl : X ⟶ X ⨿ Y).ker) ?_
  intro y hy
  have hy' : (coprod.inr : Y ⟶ X ⨿ Y).base y ∈
      ((coprod.inl : X ⟶ X ⨿ Y).ker.support : Set ↥(X ⨿ Y)) := hy
  rw [inl_ker_support_eq_range X Y] at hy'
  have h2 : (coprod.inr : Y ⟶ X ⨿ Y).base y ∈ Set.range ⇑(coprod.inr : Y ⟶ X ⨿ Y).base :=
    Set.mem_range_self y
  rw [range_inr_eq_compl_range_inl X Y] at h2
  exact h2 hy'

theorem inr_ker_comap_inl_eq_top (X Y : Scheme.{u}) :
    (coprod.inr : Y ⟶ X ⨿ Y).ker.comap (coprod.inl : X ⟶ X ⨿ Y) = ⊤ := by
  refine comap_eq_top_of_avoids_support (coprod.inl : X ⟶ X ⨿ Y)
    (coprod.inr : Y ⟶ X ⨿ Y).ker ?_
  intro x hmem
  have h := Scheme.Hom.support_ker (coprod.inr : Y ⟶ X ⨿ Y)
  rw [(is_closed_range_inr X Y).closure_eq, range_inr_eq_compl_range_inl X Y] at h
  have hx : (coprod.inl : X ⟶ X ⨿ Y).base x ∈ (Set.range ⇑(coprod.inl : X ⟶ X ⨿ Y).base)ᶜ := by
    rw [← h]
    exact hmem
  simp only [Set.mem_compl_iff] at hx
  exact hx (Set.mem_range_self x)

private theorem range_comp_inl_subset {X Y Z : Scheme.{u}} (f : Z ⟶ X) :
    Set.range ⇑(f ≫ (coprod.inl : X ⟶ X ⨿ Y)).base
      ⊆ Set.range ⇑(coprod.inl : X ⟶ X ⨿ Y).base := by
  rintro _ ⟨z, rfl⟩
  exact ⟨f.base z, by simp⟩

theorem comp_inl_ker_comap_inr_eq_top {X Y Z : Scheme.{u}} (f : Z ⟶ X)
    [QuasiCompact (f ≫ (coprod.inl : X ⟶ X ⨿ Y))] :
    (f ≫ (coprod.inl : X ⟶ X ⨿ Y)).ker.comap (coprod.inr : Y ⟶ X ⨿ Y) = ⊤ := by
  refine comap_eq_top_of_avoids_support (coprod.inr : Y ⟶ X ⨿ Y)
    ((f ≫ (coprod.inl : X ⟶ X ⨿ Y)).ker) ?_
  intro y hy
  have hy' : (coprod.inr : Y ⟶ X ⨿ Y).base y ∈
      ((f ≫ (coprod.inl : X ⟶ X ⨿ Y)).ker.support : Set ↥(X ⨿ Y)) := hy
  rw [Scheme.Hom.support_ker] at hy'
  have hsub : closure (Set.range ⇑(f ≫ (coprod.inl : X ⟶ X ⨿ Y)).base)
      ⊆ Set.range ⇑(coprod.inl : X ⟶ X ⨿ Y).base :=
    closure_minimal (range_comp_inl_subset f) (is_closed_range_inl X Y)
  have h2 : (coprod.inr : Y ⟶ X ⨿ Y).base y ∈ Set.range ⇑(coprod.inr : Y ⟶ X ⨿ Y).base :=
    Set.mem_range_self y
  rw [range_inr_eq_compl_range_inl X Y] at h2
  exact h2 (hsub hy')

theorem comp_inr_ker_comap_inl_eq_top {X Y Z : Scheme.{u}} (f : Z ⟶ Y)
    [QuasiCompact (f ≫ (coprod.inr : Y ⟶ X ⨿ Y))] :
    (f ≫ (coprod.inr : Y ⟶ X ⨿ Y)).ker.comap (coprod.inl : X ⟶ X ⨿ Y) = ⊤ := by
  refine comap_eq_top_of_avoids_support (coprod.inl : X ⟶ X ⨿ Y)
    ((f ≫ (coprod.inr : Y ⟶ X ⨿ Y)).ker) ?_
  intro x hmem
  have hMembership2 : (coprod.inl : X ⟶ X ⨿ Y).base x ∈
      ((f ≫ (coprod.inr : Y ⟶ X ⨿ Y)).ker.support : Set ↥(X ⨿ Y)) := hmem
  rw [Scheme.Hom.support_ker (f ≫ (coprod.inr : Y ⟶ X ⨿ Y))] at hMembership2
  have hsub : Set.range ⇑(f ≫ (coprod.inr : Y ⟶ X ⨿ Y)).base
      ⊆ Set.range ⇑(coprod.inr : Y ⟶ X ⨿ Y).base := by
    rintro w ⟨z, rfl⟩
    exact ⟨f.base z, by simp⟩
  have h2 : (coprod.inl : X ⟶ X ⨿ Y).base x ∈ Set.range ⇑(coprod.inr : Y ⟶ X ⨿ Y).base :=
    (IsClosed.closure_subset_iff (is_closed_range_inr X Y)).mpr hsub hMembership2
  rw [range_inr_eq_compl_range_inl X Y] at h2
  exact h2 (Set.mem_range_self x)

private theorem map_ker_comp_of_surjective {A B C : Type u} [CommRing A] [CommRing B] [CommRing C]
    (φ : A →+* B) (ψ : B →+* C) (hφ : Function.Surjective φ) :
    Ideal.map φ (RingHom.ker (ψ.comp φ)) = RingHom.ker ψ := by
  rw [RingHom.ker_eq_comap_bot (ψ.comp φ), ← Ideal.comap_comap, ← RingHom.ker_eq_comap_bot]
  exact Ideal.map_comap_of_surjective φ hφ _

private theorem surjective_of_ring_iso {A B : CommRingCat.{u}} (φ : A ⟶ B) (hφ : IsIso φ) :
    Function.Surjective (CommRingCat.Hom.hom φ) := by
  have := hφ
  intro y
  exact ⟨CommRingCat.Hom.hom (inv φ) y,
    congrArg (fun ψ : B ⟶ B => CommRingCat.Hom.hom ψ y) (IsIso.inv_hom_id φ)⟩

private theorem affine_open_image_of_open_immersion {W Z : Scheme.{u}} (g : W ⟶ Z) [IsOpenImmersion g]
    (V : W.Opens) (hV : IsAffineOpen V) : IsAffineOpen (g ''ᵁ V) :=
  hV.image_of_isOpenImmersion g

private theorem preimage_image_of_open_immersion {W Z : Scheme.{u}} (g : W ⟶ Z) [IsOpenImmersion g]
    (V : W.Opens) : g ⁻¹ᵁ (g ''ᵁ V) = V := by
  refine TopologicalSpace.Opens.ext ?_
  show ⇑g.base ⁻¹' (⇑g.base '' (V : Set ↥W)) = (V : Set ↥W)
  exact Set.preimage_image_eq _ g.isOpenEmbedding.injective

private theorem ker_ideal_eq_ker_app {T W : Scheme.{u}} (f : T ⟶ W) [QuasiCompact f]
    (U : W.affineOpens) :
    f.ker.ideal U = RingHom.ker (CommRingCat.Hom.hom (f.app (U : W.Opens))) := by
  simp

private theorem map_ker_comp_app_of_surjective {T W Z : Scheme.{u}} (f : T ⟶ W) (g : W ⟶ Z)
    (U : Z.Opens) (V : W.Opens) (hUV : g ⁻¹ᵁ U = V) (e : V ≤ g ⁻¹ᵁ U)
    (hsurj : Function.Surjective (CommRingCat.Hom.hom (g.app U))) :
    Ideal.map (CommRingCat.Hom.hom (g.appLE U V e))
        (RingHom.ker (CommRingCat.Hom.hom ((f ≫ g).app U)))
      = RingHom.ker (CommRingCat.Hom.hom (f.app V)) := by
  subst hUV
  have hAppLE : g.appLE U (g ⁻¹ᵁ U) e = g.app U := by
    show g.app U ≫ W.presheaf.map (homOfLE e).op = g.app U
    have h1 : (homOfLE e).op = 𝟙 (Opposite.op (g ⁻¹ᵁ U)) := rfl
    rw [h1, W.presheaf.map_id, Category.comp_id]
  have hcomp : CommRingCat.Hom.hom ((f ≫ g).app U)
      = RingHom.comp (CommRingCat.Hom.hom (f.app (g ⁻¹ᵁ U)))
          (CommRingCat.Hom.hom (g.app U)) := rfl
  rw [hAppLE, hcomp]
  exact map_ker_comp_of_surjective _ _ hsurj

private theorem ker_comp_comap_open_immersion {T W Z : Scheme.{u}} (f : T ⟶ W) (g : W ⟶ Z)
    [IsOpenImmersion g] [QuasiCompact f] [QuasiCompact (f ≫ g)] :
    (f ≫ g).ker.comap g = f.ker := by
  have key : ∀ V : W.affineOpens, ((f ≫ g).ker.comap g).ideal V = f.ker.ideal V := by
    intro V
    have hU : IsAffineOpen (g ''ᵁ (V : W.Opens)) := affine_open_image_of_open_immersion g (V : W.Opens) V.2
    have hpre : g ⁻¹ᵁ (g ''ᵁ (V : W.Opens)) = (V : W.Opens) :=
      preimage_image_of_open_immersion g (V : W.Opens)
    have e : (V : W.Opens) ≤ g ⁻¹ᵁ (g ''ᵁ (V : W.Opens)) := hpre.ge
    have h1 : ((f ≫ g).ker.comap g).ideal V
        = Ideal.map (CommRingCat.Hom.hom (g.appLE (g ''ᵁ (V : W.Opens)) (V : W.Opens) e))
            ((f ≫ g).ker.ideal ⟨g ''ᵁ (V : W.Opens), hU⟩) :=
      Scheme.IdealSheafData.comap_ideal_eq_map ((f ≫ g).ker) g
        ⟨g ''ᵁ (V : W.Opens), hU⟩ V e
    rw [h1, ker_ideal_eq_ker_app (f ≫ g) ⟨g ''ᵁ (V : W.Opens), hU⟩, ker_ideal_eq_ker_app f V]
    exact map_ker_comp_app_of_surjective f g (g ''ᵁ (V : W.Opens)) (V : W.Opens) hpre e
      (surjective_of_ring_iso (g.app (g ''ᵁ (V : W.Opens))) inferInstance)
  ext V
  rw [key V]

theorem comp_inl_ker_comap_inl {X Y Z : Scheme.{u}} (f : Z ⟶ X)
    [QuasiCompact f] [QuasiCompact (f ≫ (coprod.inl : X ⟶ X ⨿ Y))] :
    (f ≫ (coprod.inl : X ⟶ X ⨿ Y)).ker.comap (coprod.inl : X ⟶ X ⨿ Y) = f.ker :=
  ker_comp_comap_open_immersion f (coprod.inl : X ⟶ X ⨿ Y)

theorem comp_inr_ker_comap_inr {X Y Z : Scheme.{u}} (f : Z ⟶ Y)
    [QuasiCompact f] [QuasiCompact (f ≫ (coprod.inr : Y ⟶ X ⨿ Y))] :
    (f ≫ (coprod.inr : Y ⟶ X ⨿ Y)).ker.comap (coprod.inr : Y ⟶ X ⨿ Y) = f.ker :=
  ker_comp_comap_open_immersion f (coprod.inr : Y ⟶ X ⨿ Y)

private theorem ideal_map_injective_of_bijective {A B : Type u} [CommRing A] [CommRing B]
    (φ : A →+* B) (hφ : Function.Bijective φ) {K L : Ideal A}
    (h : Ideal.map φ K = Ideal.map φ L) : K = L := by
  have key : ∀ K' L' : Ideal A, Ideal.map φ K' = Ideal.map φ L' → K' ≤ L' := by
    intro K' L' h' x hx
    have hx' : φ x ∈ Ideal.map φ L' := by
      rw [← h']
      exact Ideal.mem_map_of_mem φ hx
    obtain ⟨y, hy, hxy⟩ := (Ideal.mem_map_iff_of_surjective φ hφ.2).mp hx'
    rwa [← hφ.1 hxy]
  exact le_antisymm (key K L h) (key L K h.symm)

private theorem bijective_of_ring_iso {A B : CommRingCat.{u}} (φ : A ⟶ B) [IsIso φ] :
    Function.Bijective (CommRingCat.Hom.hom φ) := by
  have h3 : ∀ c : A, CommRingCat.Hom.hom (inv φ) (CommRingCat.Hom.hom φ c) = c := fun c =>
    congrArg (fun ψ : A ⟶ A => CommRingCat.Hom.hom ψ c) (IsIso.hom_inv_id φ)
  constructor
  · intro a a' h
    have h2 : CommRingCat.Hom.hom (inv φ) (CommRingCat.Hom.hom φ a)
        = CommRingCat.Hom.hom (inv φ) (CommRingCat.Hom.hom φ a') := by rw [h]
    simp only [h3] at h2
    exact h2
  · intro b
    exact ⟨CommRingCat.Hom.hom (inv φ) b,
      congrArg (fun ψ : B ⟶ B => CommRingCat.Hom.hom ψ b) (IsIso.inv_hom_id φ)⟩

private theorem bijective_app_le_image {W Z : Scheme.{u}} (g : W ⟶ Z)
    [IsOpenImmersion g] (V : W.Opens) (e : V ≤ g ⁻¹ᵁ (g ''ᵁ V)) :
    Function.Bijective (CommRingCat.Hom.hom (g.appLE (g ''ᵁ V) V e)) := by
  have hpre : g ⁻¹ᵁ (g ''ᵁ V) = V := preimage_image_of_open_immersion g V
  have : IsIso (homOfLE e) := ⟨homOfLE hpre.le, rfl, rfl⟩
  have : IsIso (g.appLE (g ''ᵁ V) V e) := by
    show IsIso (g.app (g ''ᵁ V) ≫ W.presheaf.map (homOfLE e).op)
    infer_instance
  exact bijective_of_ring_iso (g.appLE (g ''ᵁ V) V e)

private theorem ideal_image_eq_of_comap_eq {W Z : Scheme.{u}} (g : W ⟶ Z) [IsOpenImmersion g]
    {I J : Z.IdealSheafData} (h : I.comap g = J.comap g) (V : ↥(W.affineOpens)) :
    I.ideal ⟨g ''ᵁ (V : W.Opens), affine_open_image_of_open_immersion g (V : W.Opens) V.2⟩
      = J.ideal ⟨g ''ᵁ (V : W.Opens), affine_open_image_of_open_immersion g (V : W.Opens) V.2⟩ := by
  have e : (V : W.Opens) ≤ g ⁻¹ᵁ (g ''ᵁ (V : W.Opens)) :=
    (preimage_image_of_open_immersion g (V : W.Opens)).ge
  have h1 := Scheme.IdealSheafData.comap_ideal_eq_map I g
    ⟨g ''ᵁ (V : W.Opens), affine_open_image_of_open_immersion g (V : W.Opens) V.2⟩ V e
  have h2 := Scheme.IdealSheafData.comap_ideal_eq_map J g
    ⟨g ''ᵁ (V : W.Opens), affine_open_image_of_open_immersion g (V : W.Opens) V.2⟩ V e
  have h3 : (I.comap g).ideal V = (J.comap g).ideal V := by rw [h]
  rw [h1, h2] at h3
  exact ideal_map_injective_of_bijective _ (bijective_app_le_image g (V : W.Opens) e) h3

private theorem exists_affine_neighborhood (X : Scheme.{u}) (x : ↥X) :
    ∃ V : ↥(X.affineOpens), x ∈ ((V : X.Opens) : Set ↥X) := by
  have h : x ∈ (⨆ V : ↥(X.affineOpens), (V : X.Opens)) := by
    rw [iSup_affineOpens_eq_top X]
    exact trivial
  obtain ⟨V, hV⟩ := TopologicalSpace.Opens.mem_iSup.mp h
  exact ⟨V, SetLike.mem_coe.mpr hV⟩

theorem coprod_ideal_ext {X Y : Scheme.{u}} (I J : (X ⨿ Y).IdealSheafData)
    (hl : I.comap (coprod.inl : X ⟶ X ⨿ Y) = J.comap (coprod.inl : X ⟶ X ⨿ Y))
    (hr : I.comap (coprod.inr : Y ⟶ X ⨿ Y) = J.comap (coprod.inr : Y ⟶ X ⨿ Y)) :
    I = J := by
  refine Scheme.IdealSheafData.ext_of_iSup_eq_top
    (Sum.elim
      (fun V : ↥(X.affineOpens) =>
        (⟨(coprod.inl : X ⟶ X ⨿ Y) ''ᵁ (V : X.Opens),
          affine_open_image_of_open_immersion (coprod.inl : X ⟶ X ⨿ Y) (V : X.Opens) V.2⟩ :
            ↥((X ⨿ Y).affineOpens)))
      (fun V : ↥(Y.affineOpens) =>
        (⟨(coprod.inr : Y ⟶ X ⨿ Y) ''ᵁ (V : Y.Opens),
          affine_open_image_of_open_immersion (coprod.inr : Y ⟶ X ⨿ Y) (V : Y.Opens) V.2⟩ :
            ↥((X ⨿ Y).affineOpens)))) ?_ ?_
  · rw [eq_top_iff]
    intro z _
    by_cases hz : z ∈ Set.range ⇑(coprod.inl : X ⟶ X ⨿ Y).base
    · obtain ⟨x, rfl⟩ := hz
      obtain ⟨V, hV⟩ := exists_affine_neighborhood X x
      refine TopologicalSpace.Opens.mem_iSup.mpr ⟨Sum.inl V, ?_⟩
      exact SetLike.mem_coe.mp (Set.mem_image_of_mem _ hV)
    · have hz' : z ∈ Set.range ⇑(coprod.inr : Y ⟶ X ⨿ Y).base := by
        rw [range_inr_eq_compl_range_inl X Y]
        exact hz
      obtain ⟨y, rfl⟩ := hz'
      obtain ⟨V, hV⟩ := exists_affine_neighborhood Y y
      refine TopologicalSpace.Opens.mem_iSup.mpr ⟨Sum.inr V, ?_⟩
      exact SetLike.mem_coe.mp (Set.mem_image_of_mem _ hV)
  · rintro (V | V)
    · exact ideal_image_eq_of_comap_eq (coprod.inl : X ⟶ X ⨿ Y) hl V
    · exact ideal_image_eq_of_comap_eq (coprod.inr : Y ⟶ X ⨿ Y) hr V

private theorem comp_base_apply {U V W : Scheme.{u}} (f : U ⟶ V) (g : V ⟶ W) (x : U) :
    (f ≫ g).base x = g.base (f.base x) := by simp

private theorem map_cone_fst_range_subset_inl {A B A' B' : Scheme.{u}} (p : A' ⟶ A) (q : B' ⟶ B)
    (s : PullbackCone (coprod.map p q) (coprod.inl : A ⟶ A ⨿ B)) :
    Set.range ⇑(PullbackCone.fst s).base ⊆ Set.range ⇑(coprod.inl : A' ⟶ A' ⨿ B').base := by
  rintro _ ⟨t, rfl⟩
  by_contra hmem
  have hy : (PullbackCone.fst s).base t ∈ Set.range ⇑(coprod.inr : B' ⟶ A' ⨿ B').base := by
    rw [range_inr_eq_compl_range_inl A' B', Set.mem_compl_iff]
    exact hmem
  obtain ⟨b, hb⟩ := hy
  have e1 : (coprod.map p q).base ((PullbackCone.fst s).base t)
      = (coprod.inl : A ⟶ A ⨿ B).base ((PullbackCone.snd s).base t) := by
    have h := congrArg (fun m : s.pt ⟶ A ⨿ B => m.base t) s.condition
    simpa using h
  have hInrComp : ((coprod.inr : B' ⟶ A' ⨿ B') ≫ coprod.map p q)
      = q ≫ (coprod.inr : B ⟶ A ⨿ B) := by simp
  have e2 : (coprod.map p q).base ((coprod.inr : B' ⟶ A' ⨿ B').base b)
      = (coprod.inr : B ⟶ A ⨿ B).base (q.base b) := by
    rw [← comp_base_apply, hInrComp, comp_base_apply]
  have key : (coprod.map p q).base ((PullbackCone.fst s).base t)
      = (coprod.map p q).base ((coprod.inr : B' ⟶ A' ⨿ B').base b) := by rw [hb]
  have hfin : (coprod.inl : A ⟶ A ⨿ B).base ((PullbackCone.snd s).base t)
      = (coprod.inr : B ⟶ A ⨿ B).base (q.base b) := by rw [← e1, key, e2]
  have hMembership2 : (coprod.inl : A ⟶ A ⨿ B).base ((PullbackCone.snd s).base t)
      ∈ Set.range ⇑(coprod.inr : B ⟶ A ⨿ B).base := ⟨q.base b, hfin.symm⟩
  rw [range_inr_eq_compl_range_inl A B] at hMembership2
  exact hMembership2 ⟨(PullbackCone.snd s).base t, rfl⟩

private theorem map_cone_fst_range_subset_inr {A B A' B' : Scheme.{u}} (p : A' ⟶ A) (q : B' ⟶ B)
    (s : PullbackCone (coprod.map p q) (coprod.inr : B ⟶ A ⨿ B)) :
    Set.range ⇑(PullbackCone.fst s).base ⊆ Set.range ⇑(coprod.inr : B' ⟶ A' ⨿ B').base := by
  rintro _ ⟨t, rfl⟩
  rw [range_inr_eq_compl_range_inl A' B', Set.mem_compl_iff]
  intro hy
  obtain ⟨a, ha⟩ := hy
  have e1 : (coprod.map p q).base ((PullbackCone.fst s).base t)
      = (coprod.inr : B ⟶ A ⨿ B).base ((PullbackCone.snd s).base t) := by
    have h := congrArg (fun m : s.pt ⟶ A ⨿ B => m.base t) s.condition
    simpa using h
  have hInlComp2 : ((coprod.inl : A' ⟶ A' ⨿ B') ≫ coprod.map p q)
      = p ≫ (coprod.inl : A ⟶ A ⨿ B) := by simp
  have e2 : (coprod.map p q).base ((coprod.inl : A' ⟶ A' ⨿ B').base a)
      = (coprod.inl : A ⟶ A ⨿ B).base (p.base a) := by
    rw [← comp_base_apply, hInlComp2, comp_base_apply]
  have key : (coprod.map p q).base ((PullbackCone.fst s).base t)
      = (coprod.map p q).base ((coprod.inl : A' ⟶ A' ⨿ B').base a) := by rw [ha]
  have hfin : (coprod.inr : B ⟶ A ⨿ B).base ((PullbackCone.snd s).base t)
      = (coprod.inl : A ⟶ A ⨿ B).base (p.base a) := by rw [← e1, key, e2]
  have hMembership2 : (coprod.inr : B ⟶ A ⨿ B).base ((PullbackCone.snd s).base t)
      ∈ Set.range ⇑(coprod.inr : B ⟶ A ⨿ B).base := ⟨(PullbackCone.snd s).base t, rfl⟩
  rw [range_inr_eq_compl_range_inl A B, hfin] at hMembership2
  exact hMembership2 ⟨p.base a, rfl⟩

private theorem is_pullback_coprod_map_inl {A B A' B' : Scheme.{u}} (p : A' ⟶ A) (q : B' ⟶ B) :
    IsPullback (coprod.inl : A' ⟶ A' ⨿ B') p (coprod.map p q) (coprod.inl : A ⟶ A ⨿ B) := by
  have hw : (coprod.inl : A' ⟶ A' ⨿ B') ≫ coprod.map p q
      = p ≫ (coprod.inl : A ⟶ A ⨿ B) := by simp
  refine IsPullback.of_isLimit' ⟨hw⟩ (PullbackCone.IsLimit.mk hw
    (fun s => IsOpenImmersion.lift (coprod.inl : A' ⟶ A' ⨿ B') (PullbackCone.fst s)
      (map_cone_fst_range_subset_inl p q s)) ?_ ?_ ?_)
  · intro s
    simp [IsOpenImmersion.lift_fac]
  · intro s
    have hl : IsOpenImmersion.lift (coprod.inl : A' ⟶ A' ⨿ B') (PullbackCone.fst s)
        (map_cone_fst_range_subset_inl p q s) ≫ (coprod.inl : A' ⟶ A' ⨿ B')
        = PullbackCone.fst s := by
      simp [IsOpenImmersion.lift_fac]
    have h2 : (IsOpenImmersion.lift (coprod.inl : A' ⟶ A' ⨿ B') (PullbackCone.fst s)
          (map_cone_fst_range_subset_inl p q s) ≫ p) ≫ (coprod.inl : A ⟶ A ⨿ B)
        = PullbackCone.snd s ≫ (coprod.inl : A ⟶ A ⨿ B) := by
      rw [Category.assoc, ← hw, ← Category.assoc, hl]
      exact s.condition
    exact (cancel_mono _).mp h2
  · intro s m hm _
    have hl : IsOpenImmersion.lift (coprod.inl : A' ⟶ A' ⨿ B') (PullbackCone.fst s)
        (map_cone_fst_range_subset_inl p q s) ≫ (coprod.inl : A' ⟶ A' ⨿ B')
        = PullbackCone.fst s := by
      simp [IsOpenImmersion.lift_fac]
    have h2 : m ≫ (coprod.inl : A' ⟶ A' ⨿ B')
        = IsOpenImmersion.lift (coprod.inl : A' ⟶ A' ⨿ B') (PullbackCone.fst s)
            (map_cone_fst_range_subset_inl p q s) ≫ (coprod.inl : A' ⟶ A' ⨿ B') := by
      rw [hm, hl]
    exact (cancel_mono _).mp h2

private theorem is_pullback_coprod_map_inr {A B A' B' : Scheme.{u}} (p : A' ⟶ A) (q : B' ⟶ B) :
    IsPullback (coprod.inr : B' ⟶ A' ⨿ B') q (coprod.map p q) (coprod.inr : B ⟶ A ⨿ B) := by
  have hw : (coprod.inr : B' ⟶ A' ⨿ B') ≫ coprod.map p q
      = q ≫ (coprod.inr : B ⟶ A ⨿ B) := by simp
  refine IsPullback.of_isLimit' ⟨hw⟩ (PullbackCone.IsLimit.mk hw
    (fun s => IsOpenImmersion.lift (coprod.inr : B' ⟶ A' ⨿ B') (PullbackCone.fst s)
      (map_cone_fst_range_subset_inr p q s)) ?_ ?_ ?_)
  · intro s
    simp [IsOpenImmersion.lift_fac]
  · intro s
    have hl : IsOpenImmersion.lift (coprod.inr : B' ⟶ A' ⨿ B') (PullbackCone.fst s)
        (map_cone_fst_range_subset_inr p q s) ≫ (coprod.inr : B' ⟶ A' ⨿ B')
        = PullbackCone.fst s := by
      simp [IsOpenImmersion.lift_fac]
    have h2 : (IsOpenImmersion.lift (coprod.inr : B' ⟶ A' ⨿ B') (PullbackCone.fst s)
          (map_cone_fst_range_subset_inr p q s) ≫ q) ≫ (coprod.inr : B ⟶ A ⨿ B)
        = PullbackCone.snd s ≫ (coprod.inr : B ⟶ A ⨿ B) := by
      rw [Category.assoc, ← hw, ← Category.assoc, hl]
      exact s.condition
    exact (cancel_mono _).mp h2
  · intro s m hm _
    have hl : IsOpenImmersion.lift (coprod.inr : B' ⟶ A' ⨿ B') (PullbackCone.fst s)
        (map_cone_fst_range_subset_inr p q s) ≫ (coprod.inr : B' ⟶ A' ⨿ B')
        = PullbackCone.fst s := by
      simp [IsOpenImmersion.lift_fac]
    have h2 : m ≫ (coprod.inr : B' ⟶ A' ⨿ B')
        = IsOpenImmersion.lift (coprod.inr : B' ⟶ A' ⨿ B') (PullbackCone.fst s)
            (map_cone_fst_range_subset_inr p q s) ≫ (coprod.inr : B' ⟶ A' ⨿ B') := by
      rw [hm, hl]
    exact (cancel_mono _).mp h2

theorem isBlowup.coprod_map {X₁ X₂ X₁' X₂' : Scheme.{u}} {π₁ : X₁' ⟶ X₁} {π₂ : X₂' ⟶ X₂}
    {I : (X₁ ⨿ X₂).IdealSheafData}
    (h₁ : isBlowup π₁ (I.comap (coprod.inl : X₁ ⟶ X₁ ⨿ X₂)))
    (h₂ : isBlowup π₂ (I.comap (coprod.inr : X₂ ⟶ X₁ ⨿ X₂))) :
    isBlowup (coprod.map π₁ π₂) I := by
  have hb₁ : isBlowup (pullback.snd (coprod.map π₁ π₂) (coprod.inl : X₁ ⟶ X₁ ⨿ X₂))
      (I.comap (coprod.inl : X₁ ⟶ X₁ ⨿ X₂)) := by
    have hpb := is_pullback_coprod_map_inl π₁ π₂
    have hfac : hpb.isoPullback.symm.hom ≫ π₁
        = pullback.snd (coprod.map π₁ π₂) (coprod.inl : X₁ ⟶ X₁ ⨿ X₂) := by
      rw [Iso.symm_hom, Iso.inv_comp_eq]
      exact hpb.isoPullback_hom_snd.symm
    have hbl := h₁.comp_iso hpb.isoPullback.symm
    rwa [hfac] at hbl
  have hb₂ : isBlowup (pullback.snd (coprod.map π₁ π₂) (coprod.inr : X₂ ⟶ X₁ ⨿ X₂))
      (I.comap (coprod.inr : X₂ ⟶ X₁ ⨿ X₂)) := by
    have hpb := is_pullback_coprod_map_inr π₁ π₂
    have hfac : hpb.isoPullback.symm.hom ≫ π₂
        = pullback.snd (coprod.map π₁ π₂) (coprod.inr : X₂ ⟶ X₁ ⨿ X₂) := by
      rw [Iso.symm_hom, Iso.inv_comp_eq]
      exact hpb.isoPullback_hom_snd.symm
    have hbl := h₂.comp_iso hpb.isoPullback.symm
    rwa [hfac] at hbl
  have hOpenImmersion : ∀ b : Bool, IsOpenImmersion
      (Bool.rec (motive := fun b : Bool => (cond b X₁ X₂) ⟶ X₁ ⨿ X₂)
        (coprod.inr : X₂ ⟶ X₁ ⨿ X₂) (coprod.inl : X₁ ⟶ X₁ ⨿ X₂) b) := by
    intro b
    cases b
    · exact (inferInstance : IsOpenImmersion (coprod.inr : X₂ ⟶ X₁ ⨿ X₂))
    · exact (inferInstance : IsOpenImmersion (coprod.inl : X₁ ⟶ X₁ ⨿ X₂))
  refine isBlowup.of_open_cover (coprod.map π₁ π₂) I
    (fun b : Bool => cond b X₁ X₂)
    (Bool.rec (motive := fun b : Bool => (cond b X₁ X₂) ⟶ X₁ ⨿ X₂)
      (coprod.inr : X₂ ⟶ X₁ ⨿ X₂) (coprod.inl : X₁ ⟶ X₁ ⨿ X₂)) ?_ ?_
  · intro x
    by_cases hx : x ∈ Set.range ⇑(coprod.inl : X₁ ⟶ X₁ ⨿ X₂).base
    · exact ⟨true, hx⟩
    · refine ⟨false, ?_⟩
      have hx' : x ∈ Set.range ⇑(coprod.inr : X₂ ⟶ X₁ ⨿ X₂).base := by
        rw [range_inr_eq_compl_range_inl X₁ X₂]
        exact hx
      exact hx'
  · intro b
    cases b
    · exact hb₂
    · exact hb₁

private theorem coprod_point_cases {A B : Scheme.{u}} (z : ↥(A ⨿ B)) :
    (∃ x, (coprod.inl : A ⟶ A ⨿ B).base x = z) ∨
      (∃ y, (coprod.inr : B ⟶ A ⨿ B).base y = z) := by
  by_cases hz : z ∈ Set.range ⇑(coprod.inl : A ⟶ A ⨿ B).base
  · exact Or.inl (Set.mem_range.mp hz)
  · refine Or.inr (Set.mem_range.mp ?_)
    rw [range_inr_eq_compl_range_inl A B]
    exact hz

private theorem coprod_desc_base_inl {X A B : Scheme.{u}} (a : A ⟶ X) (b : B ⟶ X) (x : ↥A) :
    (coprod.desc a b).base ((coprod.inl : A ⟶ A ⨿ B).base x) = a.base x := by
  rw [← comp_base_apply, coprod.inl_desc]

private theorem coprod_desc_base_inr {X A B : Scheme.{u}} (a : A ⟶ X) (b : B ⟶ X) (y : ↥B) :
    (coprod.desc a b).base ((coprod.inr : B ⟶ A ⨿ B).base y) = b.base y := by
  rw [← comp_base_apply, coprod.inr_desc]

private theorem coprod_desc_base_preimage {X A B : Scheme.{u}} (a : A ⟶ X) (b : B ⟶ X) (W : Set ↥X) :
    ⇑(coprod.desc a b).base ⁻¹' W
      = ⇑(coprod.inl : A ⟶ A ⨿ B).base '' (⇑a.base ⁻¹' W)
        ∪ ⇑(coprod.inr : B ⟶ A ⨿ B).base '' (⇑b.base ⁻¹' W) := by
  ext z
  constructor
  · intro hz
    have hz' : (coprod.desc a b).base z ∈ W := hz
    rcases coprod_point_cases z with ⟨x, hx⟩ | ⟨y, hy⟩
    · subst hx
      refine Or.inl ⟨x, ?_, rfl⟩
      refine Set.mem_preimage.mpr ?_
      rw [← coprod_desc_base_inl a b x]
      exact hz'
    · subst hy
      refine Or.inr ⟨y, ?_, rfl⟩
      refine Set.mem_preimage.mpr ?_
      rw [← coprod_desc_base_inr a b y]
      exact hz'
  · rintro (⟨x, hx, rfl⟩ | ⟨y, hy, rfl⟩)
    · refine Set.mem_preimage.mpr ?_
      rw [coprod_desc_base_inl]
      exact Set.mem_preimage.mp hx
    · refine Set.mem_preimage.mpr ?_
      rw [coprod_desc_base_inr]
      exact Set.mem_preimage.mp hy

private theorem coprod_desc_base_image {X A B : Scheme.{u}} (a : A ⟶ X) (b : B ⟶ X)
    (W : Set ↥(A ⨿ B)) :
    ⇑(coprod.desc a b).base '' W
      = ⇑a.base '' (⇑(coprod.inl : A ⟶ A ⨿ B).base ⁻¹' W)
        ∪ ⇑b.base '' (⇑(coprod.inr : B ⟶ A ⨿ B).base ⁻¹' W) := by
  ext p
  constructor
  · rintro ⟨z, hzMem2, rfl⟩
    rcases coprod_point_cases z with ⟨x, hx⟩ | ⟨y, hy⟩
    · subst hx
      exact Or.inl ⟨x, Set.mem_preimage.mpr hzMem2, (coprod_desc_base_inl a b x).symm⟩
    · subst hy
      exact Or.inr ⟨y, Set.mem_preimage.mpr hzMem2, (coprod_desc_base_inr a b y).symm⟩
  · rintro (⟨x, hx, rfl⟩ | ⟨y, hy, rfl⟩)
    · exact ⟨(coprod.inl : A ⟶ A ⨿ B).base x, Set.mem_preimage.mp hx, coprod_desc_base_inl a b x⟩
    · exact ⟨(coprod.inr : B ⟶ A ⨿ B).base y, Set.mem_preimage.mp hy, coprod_desc_base_inr a b y⟩

private theorem open_embedding_desc_of_disjoint {X A B : Scheme.{u}} (a : A ⟶ X) (b : B ⟶ X)
    [IsOpenImmersion a] [IsOpenImmersion b]
    (hd : ∀ (x : ↥A) (y : ↥B), a.base x ≠ b.base y) :
    Topology.IsOpenEmbedding ⇑(coprod.desc a b).base := by
  have hcont : Continuous ⇑(coprod.desc a b).base := by
    rw [continuous_def]
    intro W hW
    rw [coprod_desc_base_preimage a b W]
    exact ((coprod.inl : A ⟶ A ⨿ B).isOpenEmbedding.isOpenMap _
        (hW.preimage a.isOpenEmbedding.continuous)).union
      ((coprod.inr : B ⟶ A ⨿ B).isOpenEmbedding.isOpenMap _
        (hW.preimage b.isOpenEmbedding.continuous))
  have hopen : IsOpenMap ⇑(coprod.desc a b).base := by
    intro W hW
    rw [coprod_desc_base_image a b W]
    exact (a.isOpenEmbedding.isOpenMap _
        (hW.preimage (coprod.inl : A ⟶ A ⨿ B).isOpenEmbedding.continuous)).union
      (b.isOpenEmbedding.isOpenMap _
        (hW.preimage (coprod.inr : B ⟶ A ⨿ B).isOpenEmbedding.continuous))
  have hinj : Function.Injective ⇑(coprod.desc a b).base := by
    intro z z' hEq
    rcases coprod_point_cases z with ⟨x, rfl⟩ | ⟨x, rfl⟩ <;>
      rcases coprod_point_cases z' with ⟨y, rfl⟩ | ⟨y, rfl⟩
    · rw [coprod_desc_base_inl, coprod_desc_base_inl] at hEq
      rw [a.isOpenEmbedding.injective hEq]
    · rw [coprod_desc_base_inl, coprod_desc_base_inr] at hEq
      exact absurd hEq (hd x y)
    · rw [coprod_desc_base_inr, coprod_desc_base_inl] at hEq
      exact absurd hEq.symm (hd y x)
    · rw [coprod_desc_base_inr, coprod_desc_base_inr] at hEq
      rw [b.isOpenEmbedding.injective hEq]
  exact Topology.IsOpenEmbedding.of_continuous_injective_isOpenMap hcont hinj hopen

private theorem comp_stalk_map {P Q R : Scheme.{u}} (f : P ⟶ Q) (g : Q ⟶ R) (p : ↥P) :
    (f ≫ g).stalkMap p = g.stalkMap (f.base p) ≫ f.stalkMap p :=
  Scheme.Hom.stalkMap_comp f g p

private theorem is_iso_of_comp_right_iso {P Q R : CommRingCat.{u}} (φ : P ⟶ Q) (ψ : Q ⟶ R)
    (hψ : IsIso ψ) (hc : IsIso (φ ≫ ψ)) : IsIso φ := by
  have := hψ
  have := hc
  refine ⟨⟨ψ ≫ inv (φ ≫ ψ), ?_, ?_⟩⟩
  · rw [← Category.assoc, IsIso.hom_inv_id]
  · have hmono : ((ψ ≫ inv (φ ≫ ψ)) ≫ φ) ≫ ψ = 𝟙 Q ≫ ψ := by
      simp
    exact (cancel_mono ψ).mp hmono

private theorem is_iso_coprod_desc_stalk_map {X A B : Scheme.{u}} (a : A ⟶ X) (b : B ⟶ X)
    [IsOpenImmersion a] [IsOpenImmersion b] (z : ↥(A ⨿ B)) :
    IsIso ((coprod.desc a b).stalkMap z) := by
  rcases coprod_point_cases z with ⟨x, rfl⟩ | ⟨y, rfl⟩
  · have h0 : IsIso (((coprod.inl : A ⟶ A ⨿ B) ≫ coprod.desc a b).stalkMap x) := by
      rw [coprod.inl_desc]
      infer_instance
    rw [comp_stalk_map] at h0
    exact is_iso_of_comp_right_iso
      ((coprod.desc a b).stalkMap ((coprod.inl : A ⟶ A ⨿ B).base x))
      ((coprod.inl : A ⟶ A ⨿ B).stalkMap x) inferInstance h0
  · have h0 : IsIso (((coprod.inr : B ⟶ A ⨿ B) ≫ coprod.desc a b).stalkMap y) := by
      rw [coprod.inr_desc]
      infer_instance
    rw [comp_stalk_map] at h0
    exact is_iso_of_comp_right_iso
      ((coprod.desc a b).stalkMap ((coprod.inr : B ⟶ A ⨿ B).base y))
      ((coprod.inr : B ⟶ A ⨿ B).stalkMap y) inferInstance h0

private theorem open_immersion_desc_of_disjoint {X A B : Scheme.{u}} (a : A ⟶ X) (b : B ⟶ X)
    [IsOpenImmersion a] [IsOpenImmersion b]
    (hd : ∀ (x : ↥A) (y : ↥B), a.base x ≠ b.base y) :
    IsOpenImmersion (coprod.desc a b) := by
  rw [IsOpenImmersion.iff_isIso_stalkMap]
  exact ⟨open_embedding_desc_of_disjoint a b hd, is_iso_coprod_desc_stalk_map a b⟩

private theorem is_iso_desc_of_disjoint_cover {X A B : Scheme.{u}} (a : A ⟶ X) (b : B ⟶ X)
    [IsOpenImmersion a] [IsOpenImmersion b]
    (hd : ∀ (x : ↥A) (y : ↥B), a.base x ≠ b.base y)
    (hc : ∀ z : ↥X, (∃ x, a.base x = z) ∨ (∃ y, b.base y = z)) :
    IsIso (coprod.desc a b) := by
  have hOpenImmersion : IsOpenImmersion (coprod.desc a b) := open_immersion_desc_of_disjoint a b hd
  have hsurj : ∀ p : ↥X, p ∈ Set.range ⇑(coprod.desc a b).base := by
    intro p
    rcases hc p with ⟨x, rfl⟩ | ⟨y, rfl⟩
    · exact ⟨(coprod.inl : A ⟶ A ⨿ B).base x, coprod_desc_base_inl a b x⟩
    · exact ⟨(coprod.inr : B ⟶ A ⨿ B).base y, coprod_desc_base_inr a b y⟩
  obtain ⟨g, hg⟩ : ∃ g : X ⟶ A ⨿ B, g ≫ coprod.desc a b = 𝟙 X := by
    refine ⟨IsOpenImmersion.lift (coprod.desc a b) (𝟙 X) ?_, ?_⟩
    · intro p _
      exact hsurj p
    · exact IsOpenImmersion.lift_fac _ _ _
  refine ⟨⟨g, ?_, hg⟩⟩
  refine (cancel_mono (coprod.desc a b)).mp ?_
  rw [Category.assoc, hg, Category.comp_id, Category.id_comp]

theorem is_iso_desc_of_compl_opens {X : Scheme.{u}} (U V : X.Opens) (h : IsCompl U V) :
    IsIso (coprod.desc U.ι V.ι) := by
  have hRangeU : Set.range ⇑U.ι.base = (U : Set ↥X) := by simp
  have hRangeV : Set.range ⇑V.ι.base = (V : Set ↥X) := by simp
  refine is_iso_desc_of_disjoint_cover U.ι V.ι ?_ ?_
  · intro x y hxy
    have hxU : U.ι.base x ∈ (U : Set ↥X) := by
      rw [← hRangeU]
      exact Set.mem_range_self x
    have hyV : V.ι.base y ∈ (V : Set ↥X) := by
      rw [← hRangeV]
      exact Set.mem_range_self y
    rw [hxy] at hxU
    have hmem : V.ι.base y ∈ (U : Set ↥X) ∩ (V : Set ↥X) := ⟨hxU, hyV⟩
    have hMembership2 : V.ι.base y ∈ ((U ⊓ V : X.Opens) : Set ↥X) := by simpa using hmem
    rw [h.inf_eq_bot] at hMembership2
    simp at hMembership2
  · intro z
    have hz2 : z ∈ (U : Set ↥X) ∪ (V : Set ↥X) := by
      have hz : z ∈ ((U ⊔ V : X.Opens) : Set ↥X) := by
        rw [h.sup_eq_top]
        simp
      simpa using hz
    rcases hz2 with hzU | hzV
    · refine Or.inl ?_
      rw [← hRangeU] at hzU
      exact Set.mem_range.mp hzU
    · refine Or.inr ?_
      rw [← hRangeV] at hzV
      exact Set.mem_range.mp hzV

private theorem compl_open_ranges_disjoint {X : Scheme.{u}} {U V : X.Opens} (h : IsCompl U V)
    (x : ↥X) (hU : x ∈ Set.range ⇑U.ι.base) (hV : x ∈ Set.range ⇑V.ι.base) : False := by
  rw [Scheme.Opens.range_ι] at hU
  rw [Scheme.Opens.range_ι] at hV
  have h1 : U ⊓ V = ⊥ := h.inf_eq_bot
  have h2 : x ∈ ((U ⊓ V : X.Opens) : Set ↥X) := by
    simp only [TopologicalSpace.Opens.coe_inf, Set.mem_inter_iff]
    exact ⟨hU, hV⟩
  rw [h1] at h2
  simp at h2

private theorem desc_cone_fst_range_subset_inl {X A F : Scheme.{u}} (f : A ⟶ X)
    (g : F ⟶ X) {U V : X.Opens} (h : IsCompl U V)
    (hg : Set.range ⇑g.base ⊆ Set.range ⇑V.ι.base)
    (s : PullbackCone (coprod.desc f g) U.ι) :
    Set.range ⇑(PullbackCone.fst s).base ⊆ Set.range ⇑(coprod.inl : A ⟶ A ⨿ F).base := by
  rintro _ ⟨t, rfl⟩
  by_contra hmem
  have hy : (PullbackCone.fst s).base t ∈ Set.range ⇑(coprod.inr : F ⟶ A ⨿ F).base := by
    rw [range_inr_eq_compl_range_inl A F, Set.mem_compl_iff]
    exact hmem
  obtain ⟨b, hb⟩ := hy
  have e1 : (coprod.desc f g).base ((PullbackCone.fst s).base t)
      = U.ι.base ((PullbackCone.snd s).base t) := by
    have hc := congrArg (fun m : s.pt ⟶ X => m.base t) s.condition
    simpa using hc
  have e2 : (coprod.desc f g).base ((coprod.inr : F ⟶ A ⨿ F).base b) = g.base b := by
    rw [← comp_base_apply, coprod.inr_desc]
  have hfin : U.ι.base ((PullbackCone.snd s).base t) = g.base b := by
    rw [← e1, ← hb]
    exact e2
  have hRangeMem : U.ι.base ((PullbackCone.snd s).base t) ∈ Set.range ⇑V.ι.base := by
    rw [hfin]
    exact hg (Set.mem_range_self b)
  exact compl_open_ranges_disjoint h (U.ι.base ((PullbackCone.snd s).base t))
    (Set.mem_range_self _) hRangeMem

private theorem is_pullback_desc_compl_left {X A F : Scheme.{u}} (f : A ⟶ X) (g : F ⟶ X)
    {U V : X.Opens} (h : IsCompl U V)
    (hf : Set.range ⇑f.base ⊆ Set.range ⇑U.ι.base)
    (hg : Set.range ⇑g.base ⊆ Set.range ⇑V.ι.base) :
    IsPullback (coprod.inl : A ⟶ A ⨿ F) (IsOpenImmersion.lift U.ι f hf)
      (coprod.desc f g) U.ι := by
  have hw : (coprod.inl : A ⟶ A ⨿ F) ≫ coprod.desc f g
      = IsOpenImmersion.lift U.ι f hf ≫ U.ι := by
    rw [coprod.inl_desc, IsOpenImmersion.lift_fac]
  refine IsPullback.of_isLimit' ⟨hw⟩ (PullbackCone.IsLimit.mk hw
    (fun s => IsOpenImmersion.lift (coprod.inl : A ⟶ A ⨿ F) (PullbackCone.fst s)
      (desc_cone_fst_range_subset_inl f g h hg s)) ?_ ?_ ?_)
  · intro s
    simp [IsOpenImmersion.lift_fac]
  · intro s
    have hl : IsOpenImmersion.lift (coprod.inl : A ⟶ A ⨿ F) (PullbackCone.fst s)
        (desc_cone_fst_range_subset_inl f g h hg s) ≫ (coprod.inl : A ⟶ A ⨿ F)
        = PullbackCone.fst s := by
      simp [IsOpenImmersion.lift_fac]
    have h2 : (IsOpenImmersion.lift (coprod.inl : A ⟶ A ⨿ F) (PullbackCone.fst s)
          (desc_cone_fst_range_subset_inl f g h hg s) ≫
            IsOpenImmersion.lift U.ι f hf) ≫ U.ι
        = PullbackCone.snd s ≫ U.ι := by
      rw [Category.assoc, ← hw, ← Category.assoc, hl]
      exact s.condition
    exact (cancel_mono _).mp h2
  · intro s m hm _
    have hl : IsOpenImmersion.lift (coprod.inl : A ⟶ A ⨿ F) (PullbackCone.fst s)
        (desc_cone_fst_range_subset_inl f g h hg s) ≫ (coprod.inl : A ⟶ A ⨿ F)
        = PullbackCone.fst s := by
      simp [IsOpenImmersion.lift_fac]
    have h2 : m ≫ (coprod.inl : A ⟶ A ⨿ F)
        = IsOpenImmersion.lift (coprod.inl : A ⟶ A ⨿ F) (PullbackCone.fst s)
            (desc_cone_fst_range_subset_inl f g h hg s) ≫ (coprod.inl : A ⟶ A ⨿ F) := by
      rw [hm, hl]
    exact (cancel_mono _).mp h2

theorem pullback_desc_compl_left_iso {X A F : Scheme.{u}} (f : A ⟶ X) (g : F ⟶ X)
    {U V : X.Opens} (h : IsCompl U V)
    (hf : Set.range ⇑f.base ⊆ Set.range ⇑U.ι.base)
    (hg : Set.range ⇑g.base ⊆ Set.range ⇑V.ι.base) :
    ∃ e : pullback (coprod.desc f g) U.ι ≅ A,
      e.hom ≫ IsOpenImmersion.lift U.ι f hf
          = pullback.snd (coprod.desc f g) U.ι ∧
        e.inv ≫ pullback.fst (coprod.desc f g) U.ι = (coprod.inl : A ⟶ A ⨿ F) := by
  have hpb := is_pullback_desc_compl_left f g h hf hg
  refine ⟨hpb.isoPullback.symm, ?_, ?_⟩
  · rw [Iso.symm_hom, Iso.inv_comp_eq]
    exact hpb.isoPullback_hom_snd.symm
  · rw [Iso.symm_inv]
    exact hpb.isoPullback_hom_fst

private theorem range_opens_iota {X : Scheme.{u}} (U : X.Opens) :
    Set.range ⇑U.ι.base = (U : Set ↥X) := by
  simp

private theorem not_mem_both_compl_opens {X : Scheme.{u}} {U V : X.Opens} (h : IsCompl U V)
    (x : ↥X) (hU : x ∈ (U : Set ↥X)) (hV : x ∈ (V : Set ↥X)) : False := by
  have h1 : U ⊓ V = ⊥ := h.inf_eq_bot
  have h2 : ((U ⊓ V : X.Opens) : Set ↥X) = ((⊥ : X.Opens) : Set ↥X) := by rw [h1]
  have hd : (U : Set ↥X) ∩ (V : Set ↥X) = (∅ : Set ↥X) := by simpa using h2
  have hx : x ∈ (∅ : Set ↥X) := by
    rw [← hd]
    exact ⟨hU, hV⟩
  simp at hx

private theorem desc_cone_fst_range_subset_inr {X A F : Scheme.{u}} (f : A ⟶ X)
    (g : F ⟶ X) {U V : X.Opens} (h : IsCompl U V)
    (hf : Set.range ⇑f.base ⊆ Set.range ⇑U.ι.base)
    (s : PullbackCone (coprod.desc f g) V.ι) :
    Set.range ⇑(PullbackCone.fst s).base ⊆ Set.range ⇑(coprod.inr : F ⟶ A ⨿ F).base := by
  rintro _ ⟨t, rfl⟩
  rw [range_inr_eq_compl_range_inl A F, Set.mem_compl_iff]
  rintro ⟨a, ha⟩
  have hc := congrArg (fun m : s.pt ⟶ X => m.base t) s.condition
  have e1 : (coprod.desc f g).base ((PullbackCone.fst s).base t)
      = V.ι.base ((PullbackCone.snd s).base t) := by
    rw [← comp_base_apply, ← comp_base_apply]
    exact hc
  have hd : (coprod.inl : A ⟶ A ⨿ F) ≫ coprod.desc f g = f := coprod.inl_desc f g
  have e2 : (coprod.desc f g).base ((coprod.inl : A ⟶ A ⨿ F).base a) = f.base a := by
    rw [← comp_base_apply, hd]
  have hBaseEq : f.base a = V.ι.base ((PullbackCone.snd s).base t) := by
    rw [← e2, ha, e1]
  refine not_mem_both_compl_opens h (f.base a) ?_ ?_
  · rw [← range_opens_iota U]
    exact hf (Set.mem_range_self a)
  · rw [hBaseEq, ← range_opens_iota V]
    exact Set.mem_range_self _

private theorem is_pullback_desc_compl_right {X A F : Scheme.{u}} (f : A ⟶ X) (g : F ⟶ X)
    {U V : X.Opens} (h : IsCompl U V)
    (hf : Set.range ⇑f.base ⊆ Set.range ⇑U.ι.base)
    (hg : Set.range ⇑g.base ⊆ Set.range ⇑V.ι.base) :
    IsPullback (coprod.inr : F ⟶ A ⨿ F) (IsOpenImmersion.lift V.ι g hg)
      (coprod.desc f g) V.ι := by
  have hinr : (coprod.inr : F ⟶ A ⨿ F) ≫ coprod.desc f g = g := coprod.inr_desc f g
  have hLiftEq13 : IsOpenImmersion.lift V.ι g hg ≫ V.ι = g :=
    IsOpenImmersion.lift_fac V.ι g hg
  have hw : (coprod.inr : F ⟶ A ⨿ F) ≫ coprod.desc f g
      = IsOpenImmersion.lift V.ι g hg ≫ V.ι := hinr.trans hLiftEq13.symm
  refine IsPullback.of_isLimit' ⟨hw⟩ (PullbackCone.IsLimit.mk hw
    (fun s => IsOpenImmersion.lift (coprod.inr : F ⟶ A ⨿ F) (PullbackCone.fst s)
      (desc_cone_fst_range_subset_inr f g h hf s)) ?_ ?_ ?_)
  · intro s
    simp [IsOpenImmersion.lift_fac]
  · intro s
    have hl : IsOpenImmersion.lift (coprod.inr : F ⟶ A ⨿ F) (PullbackCone.fst s)
        (desc_cone_fst_range_subset_inr f g h hf s) ≫ (coprod.inr : F ⟶ A ⨿ F)
        = PullbackCone.fst s := by
      simp [IsOpenImmersion.lift_fac]
    have h2 : (IsOpenImmersion.lift (coprod.inr : F ⟶ A ⨿ F) (PullbackCone.fst s)
          (desc_cone_fst_range_subset_inr f g h hf s) ≫
            IsOpenImmersion.lift V.ι g hg) ≫ V.ι
        = PullbackCone.snd s ≫ V.ι := by
      rw [Category.assoc, ← hw, ← Category.assoc, hl]
      exact s.condition
    exact (cancel_mono _).mp h2
  · intro s m hm _
    have hl : IsOpenImmersion.lift (coprod.inr : F ⟶ A ⨿ F) (PullbackCone.fst s)
        (desc_cone_fst_range_subset_inr f g h hf s) ≫ (coprod.inr : F ⟶ A ⨿ F)
        = PullbackCone.fst s := by
      simp [IsOpenImmersion.lift_fac]
    have h2 : m ≫ (coprod.inr : F ⟶ A ⨿ F)
        = IsOpenImmersion.lift (coprod.inr : F ⟶ A ⨿ F) (PullbackCone.fst s)
            (desc_cone_fst_range_subset_inr f g h hf s) ≫ (coprod.inr : F ⟶ A ⨿ F) := by
      rw [hm, hl]
    exact (cancel_mono _).mp h2

theorem pullback_desc_compl_right_iso {X A F : Scheme.{u}} (f : A ⟶ X) (g : F ⟶ X)
    {U V : X.Opens} (h : IsCompl U V)
    (hf : Set.range ⇑f.base ⊆ Set.range ⇑U.ι.base)
    (hg : Set.range ⇑g.base ⊆ Set.range ⇑V.ι.base) :
    ∃ e : pullback (coprod.desc f g) V.ι ≅ F,
      e.hom ≫ IsOpenImmersion.lift V.ι g hg
          = pullback.snd (coprod.desc f g) V.ι ∧
        e.inv ≫ pullback.fst (coprod.desc f g) V.ι = (coprod.inr : F ⟶ A ⨿ F) := by
  have hpb := is_pullback_desc_compl_right f g h hf hg
  refine ⟨hpb.isoPullback.symm, ?_, ?_⟩
  · rw [Iso.symm_hom, Iso.inv_comp_eq]
    exact hpb.isoPullback_hom_snd.symm
  · rw [Iso.symm_inv]
    exact hpb.isoPullback_hom_fst

theorem isBlowup.comp_iso3 {X X' X'' : Scheme.{u}} {π : X'' ⟶ X'} {e : X' ⟶ X} [IsIso e]
    {I : X.IdealSheafData} (h : isBlowup π (I.comap e)) : isBlowup (π ≫ e) I := by
  refine ⟨?_, ?_⟩
  · rw [Scheme.IdealSheafData.comap_comp]
    exact h.1
  · intro W g hg
    have key : (I.comap e).comap (g ≫ inv e) = I.comap g := by
      rw [← Scheme.IdealSheafData.comap_comp, Category.assoc, IsIso.inv_hom_id,
        Category.comp_id]
    obtain ⟨k, hk, hk'⟩ := h.2 W (g ≫ inv e) (by rw [key]; exact hg)
    refine ⟨k, ?_, ?_⟩
    · show k ≫ π ≫ e = g
      rw [← Category.assoc, hk, Category.assoc, IsIso.inv_hom_id, Category.comp_id]
    · intro m hm
      have hm' : m ≫ π ≫ e = g := hm
      refine hk' m ?_
      show m ≫ π = g ≫ inv e
      rw [← hm', Category.assoc, Category.assoc, IsIso.hom_inv_id, Category.comp_id]

private theorem smooth_zariski_local_at_source : IsZariskiLocalAtSource (@Smooth.{u}) :=
  @HasRingHomProperty.instIsZariskiLocalAtSource (@Smooth.{u}) RingHom.Smooth inferInstance

theorem smooth_coprod_desc {X A B : Scheme.{u}} (f : A ⟶ X) (g : B ⟶ X)
    (hf : Smooth f) (hg : Smooth g) : Smooth (coprod.desc f g) := by
  refine smooth_zariski_local_at_source.of_openCover (coprodOpenCover.{u, u} A B) ?_
  intro i
  cases i with
  | inl _ =>
      show Smooth ((coprod.inl : A ⟶ A ⨿ B) ≫ coprod.desc f g)
      rw [coprod.inl_desc]
      exact hf
  | inr _ =>
      show Smooth ((coprod.inr : B ⟶ A ⨿ B) ≫ coprod.desc f g)
      rw [coprod.inr_desc]
      exact hg

theorem proper_coprod_desc {X A B : Scheme.{u}} (f : A ⟶ X) (g : B ⟶ X)
    [IsProper f] [IsProper g] : IsProper (coprod.desc f g) := by
  have hProper : IsProper (coprod.map f g) := by
    refine MorphismProperty.IsLocalAtTarget.of_forall_pullbackSnd
      (K := Scheme.zariskiPrecoverage)
      (R := (coprodOpenCover.{u, u} X X).presieve₀)
      ((coprodOpenCover.{u, u} X X).mem₀) ?_
    intro _ _ _ hq
    obtain ⟨i⟩ := hq
    cases i with
    | inl _ =>
        have hsq := is_pullback_coprod_map_inl f g
        have hfac : hsq.isoPullback.symm.hom ≫ f
            = pullback.snd (coprod.map f g) (coprod.inl : X ⟶ X ⨿ X) := by
          rw [Iso.symm_hom, Iso.inv_comp_eq]
          exact hsq.isoPullback_hom_snd.symm
        have hP : IsProper (hsq.isoPullback.symm.hom ≫ f) := inferInstance
        rw [hfac] at hP
        exact hP
    | inr _ =>
        have hsq := is_pullback_coprod_map_inr f g
        have hfac : hsq.isoPullback.symm.hom ≫ g
            = pullback.snd (coprod.map f g) (coprod.inr : X ⟶ X ⨿ X) := by
          rw [Iso.symm_hom, Iso.inv_comp_eq]
          exact hsq.isoPullback_hom_snd.symm
        have hP : IsProper (hsq.isoPullback.symm.hom ≫ g) := inferInstance
        rw [hfac] at hP
        exact hP
  have hfin : AlgebraicGeometry.IsFinite (coprod.desc (𝟙 X) (𝟙 X)) := inferInstance
  have hnab : IsProper (coprod.desc (𝟙 X) (𝟙 X)) := by
    constructor
  have h : coprod.desc f g = coprod.map f g ≫ coprod.desc (𝟙 X) (𝟙 X) := by
    refine coprod.hom_ext ?_ ?_ <;> simp
  rw [h]
  infer_instance

private theorem subsingleton_sections_empty_source {X : Scheme.{u}} [IsEmpty ↥X] {V : X.Opens}
    (hV : IsAffineOpen V) : Subsingleton ↥(X.presheaf.obj (Opposite.op V)) := by
  by_contra hcon
  have : Nontrivial ↥(X.presheaf.obj (Opposite.op V)) :=
    not_subsingleton_iff_nontrivial.mp hcon
  obtain ⟨p⟩ : Nonempty (PrimeSpectrum ↥(X.presheaf.obj (Opposite.op V))) := inferInstance
  exact IsEmpty.false (hV.fromSpec.base p)

private theorem smooth_algebra_of_subsingleton (R S : Type u) [CommRing R] [CommRing S]
    [Algebra R S] [Subsingleton S] : Algebra.Smooth R S := by
  have hloc : IsLocalization.Away (0 : R) S :=
    { map_units := fun y => ⟨1, Subsingleton.elim _ _⟩
      surj := fun z => ⟨⟨0, 1⟩, Subsingleton.elim _ _⟩
      exists_of_eq := fun _ => ⟨⟨0, Submonoid.mem_powers 0⟩, by simp⟩ }
  exact ⟨Algebra.FormallySmooth.of_isLocalization (Submonoid.powers (0 : R)),
    IsLocalization.Away.finitePresentation (0 : R)⟩

private theorem smooth_ring_hom_of_subsingleton {R S : Type u} [CommRing R] [CommRing S]
    (hS : Subsingleton S) (φ : R →+* S) : RingHom.Smooth φ :=
  @smooth_algebra_of_subsingleton R S _ _ φ.toAlgebra hS

theorem smooth_of_empty_source {X Y : Scheme.{u}} (f : X ⟶ Y) [IsEmpty ↥X] : Smooth f := by
  constructor
  intro U _ V hV e
  exact smooth_ring_hom_of_subsingleton (subsingleton_sections_empty_source hV)
    (CommRingCat.Hom.hom (Scheme.Hom.appLE f U V e))

private theorem closed_embedding_of_empty_source {A B : Type u} [TopologicalSpace A]
    [TopologicalSpace B] [IsEmpty A] (g : A → B) : Topology.IsClosedEmbedding g := by
  have hcont : Continuous g := by
    rw [continuous_def]
    intro s _
    rw [Set.eq_empty_of_isEmpty (g ⁻¹' s)]
    exact isOpen_empty
  have hopen : IsOpenMap g := by
    intro s _
    rw [Set.image_eq_empty.mpr (Set.eq_empty_of_isEmpty s)]
    exact isOpen_empty
  have hinj : Function.Injective g := fun a _ _ => isEmptyElim a
  have hrange : Set.range g = ∅ := by
    rw [← Set.image_univ]
    exact Set.image_eq_empty.mpr (Set.eq_empty_of_isEmpty _)
  refine ⟨(Topology.IsOpenEmbedding.of_continuous_injective_isOpenMap hcont hinj
    hopen).toIsEmbedding, ?_⟩
  rw [hrange]
  exact isClosed_empty

private theorem surjective_on_stalks_of_empty_source {X Y : Scheme.{u}} (f : X ⟶ Y) [IsEmpty ↥X] :
    SurjectiveOnStalks f := by
  constructor
  intro x
  exact isEmptyElim x

private theorem preimmersion_of_empty_source {X Y : Scheme.{u}} (f : X ⟶ Y) [IsEmpty ↥X] :
    IsPreimmersion f := by
  have := surjective_on_stalks_of_empty_source f
  constructor
  exact (closed_embedding_of_empty_source ⇑f.base).toIsEmbedding

private theorem closed_immersion_of_empty_source {X Y : Scheme.{u}} (f : X ⟶ Y) [IsEmpty ↥X] :
    IsClosedImmersion f := by
  have := surjective_on_stalks_of_empty_source f
  have := preimmersion_of_empty_source f
  constructor
  exact closed_embedding_of_empty_source ⇑f.base

private theorem separated_of_empty_source {X Y : Scheme.{u}} (f : X ⟶ Y) [IsEmpty ↥X] :
    IsSeparated f := by
  constructor
  exact closed_immersion_of_empty_source (pullback.diagonal f)

private theorem quasi_compact_of_empty_source {X Y : Scheme.{u}} (f : X ⟶ Y) [IsEmpty ↥X] :
    QuasiCompact f := by
  have hc : ∀ s : Set ↥X, IsCompact s := by
    intro s
    rw [Set.eq_empty_of_isEmpty s]
    exact isCompact_empty
  constructor
  intro _ _ _
  exact hc _

private theorem universally_closed_of_empty_source {X Y : Scheme.{u}} (f : X ⟶ Y) [IsEmpty ↥X] :
    UniversallyClosed f := by
  constructor
  intro X' _ i₁ _ f' _ s _
  have : IsEmpty ↥X' := Function.isEmpty ⇑i₁.base
  have h : ⇑f'.base '' s = ∅ := Set.image_eq_empty.mpr (Set.eq_empty_of_isEmpty s)
  rw [h]
  exact isClosed_empty

private theorem finite_type_algebra_of_subsingleton (R S : Type u) [CommRing R] [CommRing S]
    [Algebra R S] [Subsingleton S] : Algebra.FiniteType R S := by
  refine ⟨⟨∅, le_antisymm le_top (SetLike.le_def.mpr fun x _ => ?_)⟩⟩
  rw [show x = 0 from Subsingleton.elim x 0]
  exact zero_mem _

private theorem finite_type_ring_hom_of_subsingleton {R S : Type u} [CommRing R] [CommRing S]
    (hS : Subsingleton S) (φ : R →+* S) : RingHom.FiniteType φ :=
  @finite_type_algebra_of_subsingleton R S _ _ φ.toAlgebra hS

private theorem locally_finite_type_of_empty_source {X Y : Scheme.{u}} (f : X ⟶ Y) [IsEmpty ↥X] :
    LocallyOfFiniteType f := by
  constructor
  intro U _ V hV e
  exact finite_type_ring_hom_of_subsingleton (subsingleton_sections_empty_source hV)
    (CommRingCat.Hom.hom (Scheme.Hom.appLE f U V e))

theorem proper_of_empty_source {X Y : Scheme.{u}} (f : X ⟶ Y) [IsEmpty ↥X] : IsProper f := by
  have := closed_immersion_of_empty_source f
  have := quasi_compact_of_empty_source f
  have := separated_of_empty_source f
  have := universally_closed_of_empty_source f
  have := locally_finite_type_of_empty_source f
  have := smooth_of_empty_source f
  constructor

theorem smooth_from_top_subscheme {X Y : Scheme.{u}}
    (f : (⊤ : X.IdealSheafData).subscheme ⟶ Y) : Smooth f := by
  have : IsEmpty ↥((⊤ : X.IdealSheafData).subscheme) := inferInstance
  exact smooth_of_empty_source f

theorem proper_from_top_subscheme {X Y : Scheme.{u}}
    (f : (⊤ : X.IdealSheafData).subscheme ⟶ Y) : IsProper f := by
  have : IsEmpty ↥((⊤ : X.IdealSheafData).subscheme) := inferInstance
  exact proper_of_empty_source f

theorem coprod_desc_restrictions_eq {A B Z : Scheme.{u}} (f : A ⨿ B ⟶ Z) :
    coprod.desc ((coprod.inl : A ⟶ A ⨿ B) ≫ f) ((coprod.inr : B ⟶ A ⨿ B) ≫ f) = f :=
  coprod.hom_ext (coprod.inl_desc _ _) (coprod.inr_desc _ _)

theorem smooth_of_coprod_restrictions {A B Z : Scheme.{u}} (f : A ⨿ B ⟶ Z)
    (h₁ : Smooth ((coprod.inl : A ⟶ A ⨿ B) ≫ f))
    (h₂ : Smooth ((coprod.inr : B ⟶ A ⨿ B) ≫ f)) : Smooth f := by
  have h := smooth_coprod_desc _ _ h₁ h₂
  rwa [coprod_desc_restrictions_eq] at h

end SchemeGeometry
