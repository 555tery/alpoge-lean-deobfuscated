/- Reading edition
Establishes properties of coproduct morphisms of schemes, including local properties,
ranges and closed immersions with disjoint images, and uses disjoint chart points to give
the local reduction auxiliary input.
-/

import P.Curves.A.AuxiliaryNonvanishingDependencyAssembly

noncomputable section

namespace ArithmeticCore.SmoothCurveData

open MilnorWood2

namespace local_reduction_auxiliary_input

open CategoryTheory Limits AlgebraicGeometry Topology

lemma self_mem_closure2 (R : Type) {K : Type} [CommRing R] [Field K] [Algebra R K] (t : K) :
    t ∈ integralClosureAdjoin R t := by
  show t ∈ integralClosure (Algebra.adjoin R {t}) K
  rw [mem_integralClosure_iff]
  have : algebraMap (Algebra.adjoin R {t}) K ⟨t, Algebra.subset_adjoin rfl⟩ = t := rfl
  rw [← this]
  exact isIntegral_algebraMap

lemma coprod_desc_of_local_property {P : MorphismProperty Scheme.{0}} [IsZariskiLocalAtSource P]
    {X Y Z : Scheme.{0}} (f : X ⟶ Z) (g : Y ⟶ Z) (hf : P f) (hg : P g) :
    P (coprod.desc f g) := by
  rw [IsZariskiLocalAtSource.iff_of_openCover (P := P) (coprodOpenCover.{_, 0} X Y)]
  rintro (⟨⟩ | ⟨⟩)
  · simpa [coprodOpenCover] using hf
  · simpa [coprodOpenCover] using hg

lemma coprod_desc_comp_mk {X Y Z : Scheme.{0}} (f : X ⟶ Z) (g : Y ⟶ Z) :
    ⇑(coprod.desc f g) ∘ ⇑(coprodMk X Y) = Sum.elim ⇑f ⇑g := by
  funext x
  rcases x with x | x
  · simp [← Scheme.Hom.comp_apply]
  · simp [← Scheme.Hom.comp_apply]

lemma range_coprod_desc {X Y Z : Scheme.{0}} (f : X ⟶ Z) (g : Y ⟶ Z) :
    Set.range (coprod.desc f g) = Set.range f ∪ Set.range g := by
  rw [← Set.Sum.elim_range, ← coprod_desc_comp_mk, Set.range_comp,
    (coprodMk X Y).surjective.range_eq, Set.image_univ]

lemma closed_immersion_coprod_desc {X Y Z : Scheme.{0}} (f : X ⟶ Z) (g : Y ⟶ Z)
    [IsClosedImmersion f] [IsClosedImmersion g] (h : ∀ x y, f x ≠ g y) :
    IsClosedImmersion (coprod.desc f g) := by
  have hs : SurjectiveOnStalks (coprod.desc f g) := coprod_desc_of_local_property f g inferInstance inferInstance
  rw [isClosedImmersion_iff]
  refine ⟨hs, ?_⟩
  have he : IsClosedEmbedding (Sum.elim ⇑f ⇑g) :=
    f.isClosedEmbedding.sumElim g.isClosedEmbedding
      (Sum.elim_injective.mpr ⟨f.isClosedEmbedding.injective, g.isClosedEmbedding.injective, h⟩)
  rw [← coprod_desc_comp_mk] at he
  have := he.comp (coprodMk X Y).symm.isClosedEmbedding
  simpa [Function.comp_assoc] using this

lemma mem_range_spec_comp_iff {A B : Type} [CommRing A] [CommRing B] {X : Scheme.{0}} (f : A →+* B)
    (hf : Function.Surjective f) (c : Spec (.of A) ⟶ X) (y : X) :
    y ∈ Set.range (spec f ≫ c) ↔ ∃ p : PrimeSpectrum A, RingHom.ker f ≤ p.asIdeal ∧ y = c p := by
  constructor
  · rintro ⟨x, rfl⟩
    refine ⟨PrimeSpectrum.comap f x, ?_, rfl⟩
    intro a ha
    show f a ∈ x.asIdeal
    rw [RingHom.mem_ker.mp ha]
    exact zero_mem _
  · rintro ⟨p, hp, rfl⟩
    have : p ∈ Set.range (PrimeSpectrum.comap f) := by
      rw [range_comap_of_surjective _ _ hf]
      exact hp
    obtain ⟨x, hx⟩ := this
    refine ⟨show Spec (.of B) from x, ?_⟩
    rw [Scheme.Hom.comp_apply, ← hx]
    rfl

lemma chart_points_disjoint {R K : Type} [CommRing R] [Field K] [Algebra R K] {φ : K} (G : Auxiliary3 R φ)
    (hφ : φ ≠ 0) (p : PrimeSpectrum (integralClosureAdjoin R φ⁻¹)) (prodB : integralClosureAdjoin R φ⁻¹) (hNonneg6 : prodB.1 = φ⁻¹)
    (hp : prodB ∈ p.asIdeal) (x : Spec (.of (integralClosureAdjoin R φ))) : G.a x ≠ G.b p := by
  intro hx
  obtain ⟨w, -, hw⟩ := Scheme.Pullback.exists_preimage_pullback (f := G.a) (g := G.b) x
    (show Spec (.of (integralClosureAdjoin R φ⁻¹)) from p) hx
  have h2 : (spec (Subalgebra.inclusion (le_sup_right (a := integralClosureAdjoin R φ))).toRingHom)
      (G.meet.isoPullback.inv w) = p := by
    rw [← hw, ← Scheme.Hom.comp_apply, G.meet.isoPullback_inv_snd]
  rw [← h2] at hp
  change Subalgebra.inclusion (le_sup_right (a := integralClosureAdjoin R φ)) prodB ∈
    (G.meet.isoPullback.inv w : PrimeSpectrum _).asIdeal at hp
  have hunit : IsUnit (Subalgebra.inclusion (le_sup_right (a := integralClosureAdjoin R φ)) prodB) := by
    refine isUnit_iff_exists_inv.mpr ⟨⟨φ, le_sup_left (b := integralClosureAdjoin R φ⁻¹) (self_mem_closure2 R φ)⟩, ?_⟩
    apply Subtype.ext
    simp [hNonneg6, hφ]
  exact (G.meet.isoPullback.inv w : PrimeSpectrum _).isPrime.ne_top
    (Ideal.eq_top_of_isUnit_mem _ hp hunit)

end local_reduction_auxiliary_input

open CategoryTheory Limits AlgebraicGeometry Topology in
theorem local_reduction_auxiliary_input : LocalReductionAuxiliaryInput := by
  intro hb R K _ _ _ φ G J s hφ hfin het hs
  have : IsSeparated G.t := hb.hApproximationInput R K φ G
  have := G.openImmersionLeft
  have := G.openImmersionRight
  let z₁ : Spec (.of (integralClosureAdjoin R φ ⧸ J)) ⟶ G.X := spec (Ideal.Quotient.mk J) ≫ G.a
  let z₂ : Spec (.of R) ⟶ G.X := spec s.toRingHom ≫ G.b
  have h₁ : z₁ ≫ G.t = spec (algebraMap R (integralClosureAdjoin R φ ⧸ J)) := by
    simp only [z₁, Category.assoc, G.leftComp, spec, ← Spec.map_comp]
    rfl
  have h₂ : z₂ ≫ G.t = 𝟙 _ := by
    simp only [z₂, Category.assoc, G.rightComp, spec, ← Spec.map_comp]
    rw [← Spec.map_id]
    congr 1
    ext r
    exact s.commutes r
  have : IsFinite (z₁ ≫ G.t) := by
    rw [h₁, IsFinite.SpecMap_iff]
    exact RingHom.finite_algebraMap.mpr hfin
  have : UniversallyClosed z₁ := UniversallyClosed.of_comp_of_isSeparated z₁ G.t
  have : IsIso (z₂ ≫ G.t) := by rw [h₂]; infer_instance
  have : UniversallyClosed z₂ := UniversallyClosed.of_comp_of_isSeparated z₂ G.t
  have : IsClosedImmersion (spec s.toRingHom) :=
    IsClosedImmersion.spec_of_surjective _ (fun r => ⟨algebraMap R _ r, s.commutes r⟩)
  have : IsClosedImmersion (spec (Ideal.Quotient.mk J)) :=
    IsClosedImmersion.spec_of_surjective _ Ideal.Quotient.mk_surjective
  have : IsPreimmersion z₁ := by dsimp only [z₁]; infer_instance
  have : IsClosedImmersion z₁ := .of_isPreimmersion z₁ z₁.isClosedMap.isClosed_range
  have : IsClosedImmersion z₂ := .of_isPreimmersion z₂ z₂.isClosedMap.isClosed_range
  let prodB : integralClosureAdjoin R φ⁻¹ := ⟨φ⁻¹, local_reduction_auxiliary_input.self_mem_closure2 R φ⁻¹⟩
  refine ⟨_, coprod.desc z₁ z₂, ?_, ?_, ?_⟩
  · refine local_reduction_auxiliary_input.closed_immersion_coprod_desc z₁ z₂ fun x y hxy => ?_
    refine local_reduction_auxiliary_input.chart_points_disjoint G hφ (spec s.toRingHom y) prodB rfl ?_ _ hxy
    show s prodB ∈ y.asIdeal
    rw [hs prodB rfl]
    exact zero_mem _
  · rw [coprod.desc_comp]
    have : IsZariskiLocalAtSource @Etale.{0} :=
      HasRingHomProperty.instIsZariskiLocalAtSource (Q := RingHom.Etale)
    refine local_reduction_auxiliary_input.coprod_desc_of_local_property (P := @Etale) _ _ ?_ ?_
    · show Etale (z₁ ≫ G.t)
      rw [h₁]
      exact (HasRingHomProperty.Spec_iff (P := @Etale)).mpr (RingHom.etale_algebraMap.mpr het)
    · show Etale (z₂ ≫ G.t)
      rw [h₂]
      infer_instance
  · intro y
    rw [local_reduction_auxiliary_input.range_coprod_desc, Set.mem_union,
      local_reduction_auxiliary_input.mem_range_spec_comp_iff _ Ideal.Quotient.mk_surjective,
      local_reduction_auxiliary_input.mem_range_spec_comp_iff _ (fun r => ⟨algebraMap R _ r, s.commutes r⟩), Ideal.mk_ker]
    rfl

end ArithmeticCore.SmoothCurveData
