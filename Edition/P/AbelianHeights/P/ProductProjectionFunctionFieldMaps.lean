/- Reading edition
Constructs function field maps from morphisms preserving generic points and factors the
resulting generic points through intermediate fields for an argument about products of
abelian varieties.
-/

import P.AbelianHeights.E.ExplicitFamilyHeightIngredients

noncomputable section

namespace ArithmeticCore.AbelianHeights2.ArtinSchreier

open CategoryTheory AlgebraicGeometry CartesianMonoidalCategory NumberField IsDedekindDomain MeasureTheory Module
open WeierstrassCurve KaehlerDifferential
open scoped ENNReal NNReal

namespace product_function_field_of_generic_maps

open Limits

variable {K : Type} [Field K]

theorem generic_stalk_comp_structure (A : AbelianVariety2 K) :
    A.toOver.left.fromSpecStalk (genericPoint A.toOver.left) ≫ A.toOver.hom =
      Spec.map (CommRingCat.ofHom (algebraMap K A.functionField2)) := by
  rw [← cancel_mono (Spec (.of K)).toSpecΓ, Category.assoc, Scheme.toSpecΓ_naturality,
    Scheme.fromSpecStalk_toSpecΓ_assoc, ← SpecMap_ΓSpecIso_hom, ← Spec.map_comp,
    ← Spec.map_comp]
  congr 1
  rw [show CommRingCat.ofHom (algebraMap K A.functionField2) = (Scheme.ΓSpecIso (.of K)).inv ≫
    A.toOver.hom.appTop ≫ A.toOver.left.germToFunctionField ⊤ from rfl, Iso.hom_inv_id_assoc]

theorem surjective_maps_generic_point {X Y : Scheme.{0}} [IrreducibleSpace X] [IrreducibleSpace Y]
    (f : X ⟶ Y) (hf : Function.Surjective f) : f (genericPoint X) = genericPoint Y := by
  have h := (genericPoint_spec X).image f.continuous
  rw [Set.image_univ, hf.range_eq, closure_univ] at h
  exact h.eq (genericPoint_spec Y)


theorem section_maps_generic_point {A C : AbelianVariety2 K} (p : C.toOver ⟶ A.toOver)
    (s : A.toOver ⟶ C.toOver) (hs : s ≫ p = 𝟙 _) :
    p.left (genericPoint C.toOver.left) = genericPoint A.toOver.left := by
  apply surjective_maps_generic_point
  intro y
  refine ⟨s.left y, ?_⟩
  change (s.left ≫ p.left) y = y
  rw [← Over.comp_left, hs]
  rfl

def genericStalkMap {A C : AbelianVariety2 K} (p : C.toOver ⟶ A.toOver)
    (h : p.left (genericPoint C.toOver.left) = genericPoint A.toOver.left) :
    A.toOver.left.functionField ⟶ C.toOver.left.functionField :=
  A.toOver.left.presheaf.stalkSpecializes (specializes_of_eq h) ≫ p.left.stalkMap _

theorem spec_generic_stalk_map_commutes {A C : AbelianVariety2 K} (p : C.toOver ⟶ A.toOver)
    (h : p.left (genericPoint C.toOver.left) = genericPoint A.toOver.left) :
    Spec.map (genericStalkMap p h) ≫ A.toOver.left.fromSpecStalk (genericPoint A.toOver.left) =
      C.toOver.left.fromSpecStalk (genericPoint C.toOver.left) ≫ p.left := by
  rw [genericStalkMap, Spec.map_comp, Category.assoc, Scheme.SpecMap_stalkSpecializes_fromSpecStalk,
    Scheme.SpecMap_stalkMap_fromSpecStalk]

theorem generic_stalk_map_over_base {A C : AbelianVariety2 K} (p : C.toOver ⟶ A.toOver)
    (h : p.left (genericPoint C.toOver.left) = genericPoint A.toOver.left) :
    CommRingCat.ofHom (algebraMap K A.functionField2) ≫ genericStalkMap p h =
      CommRingCat.ofHom (algebraMap K C.functionField2) := by
  apply Spec.map_injective
  rw [Spec.map_comp, ← generic_stalk_comp_structure, ← generic_stalk_comp_structure, ← Category.assoc,
    spec_generic_stalk_map_commutes, Category.assoc, Over.w p]

def functionFieldAlgHom {A C : AbelianVariety2 K} (p : C.toOver ⟶ A.toOver)
    (h : p.left (genericPoint C.toOver.left) = genericPoint A.toOver.left) :
    A.functionField2 →ₐ[K] C.functionField2 where
  toRingHom := (genericStalkMap p h).hom
  commutes' r := congrArg (fun f => f.hom r) (generic_stalk_map_over_base p h)

theorem generic_point_factorization {A C : AbelianVariety2 K} (p : C.toOver ⟶ A.toOver)
    (h : p.left (genericPoint C.toOver.left) = genericPoint A.toOver.left)
    (S : IntermediateField K C.functionField2) (hS : ∀ x, (genericStalkMap p h).hom x ∈ S) :
    Spec.map (CommRingCat.ofHom (algebraMap S C.functionField2)) ≫
      Spec.map (CommRingCat.ofHom ((genericStalkMap p h).hom.codRestrict S hS)) ≫
        A.toOver.left.fromSpecStalk (genericPoint A.toOver.left) =
      C.toOver.left.fromSpecStalk (genericPoint C.toOver.left) ≫ p.left := by
  rw [← Spec.map_comp_assoc, ← spec_generic_stalk_map_commutes p h]
  rfl

def intermediateFieldPoint {A C : AbelianVariety2 K} (p : C.toOver ⟶ A.toOver)
    (h : p.left (genericPoint C.toOver.left) = genericPoint A.toOver.left)
    (S : IntermediateField K C.functionField2) (hS : ∀ x, (genericStalkMap p h).hom x ∈ S) :
    Over.mk (Spec.map (CommRingCat.ofHom (algebraMap K S))) ⟶ A.toOver :=
  Over.homMk (Spec.map (CommRingCat.ofHom
      ((genericStalkMap p h).hom.codRestrict S hS)) ≫
    A.toOver.left.fromSpecStalk (genericPoint A.toOver.left)) (by
      show _ = Spec.map (CommRingCat.ofHom (algebraMap K S))
      rw [Category.assoc, generic_stalk_comp_structure, ← Spec.map_comp]
      congr 1
      ext r
      exact (functionFieldAlgHom p h).commutes r)

end product_function_field_of_generic_maps

theorem product_function_field_of_generic_maps : ProductGenerationImplication := by
  intro hG K _ A B C p q hpq
  have hfst : inv (lift p q) ≫ p = fst A.toOver B.toOver := by
    rw [IsIso.inv_comp_eq, lift_fst]
  have hsnd : inv (lift p q) ≫ q = snd A.toOver B.toOver := by
    rw [IsIso.inv_comp_eq, lift_snd]
  have hA := product_function_field_of_generic_maps.section_maps_generic_point p
    (lift (𝟙 A.toOver) (toUnit A.toOver ≫ MonObj.one) ≫ inv (lift p q))
    (by rw [Category.assoc, hfst, lift_fst])
  have hB := product_function_field_of_generic_maps.section_maps_generic_point q
    (lift (toUnit B.toOver ≫ MonObj.one) (𝟙 B.toOver) ≫ inv (lift p q))
    (by rw [Category.assoc, hsnd, lift_snd])
  refine ⟨product_function_field_of_generic_maps.functionFieldAlgHom p hA, product_function_field_of_generic_maps.functionFieldAlgHom q hB, ?_⟩
  set S := IntermediateField.adjoin K (Set.range (product_function_field_of_generic_maps.functionFieldAlgHom p hA) ∪
    Set.range (product_function_field_of_generic_maps.functionFieldAlgHom q hB))
  have hSA : ∀ x, (product_function_field_of_generic_maps.genericStalkMap p hA).hom x ∈ S :=
    fun x => IntermediateField.subset_adjoin K _ (Or.inl ⟨x, rfl⟩)
  have hSB : ∀ x, (product_function_field_of_generic_maps.genericStalkMap q hB).hom x ∈ S :=
    fun x => IntermediateField.subset_adjoin K _ (Or.inr ⟨x, rfl⟩)
  let a := product_function_field_of_generic_maps.intermediateFieldPoint p hA S hSA
  let b := product_function_field_of_generic_maps.intermediateFieldPoint q hB S hSB
  let g : Over.mk (Spec.map (CommRingCat.ofHom (algebraMap K C.functionField2))) ⟶ C.toOver :=
    Over.homMk (C.toOver.left.fromSpecStalk (genericPoint _))
      (product_function_field_of_generic_maps.generic_stalk_comp_structure C)
  let e : Over.mk (Spec.map (CommRingCat.ofHom (algebraMap K C.functionField2))) ⟶
      Over.mk (Spec.map (CommRingCat.ofHom (algebraMap K S))) :=
    Over.homMk (Spec.map (CommRingCat.ofHom (algebraMap S C.functionField2))) (by
      exact (Spec.map_comp (CommRingCat.ofHom (algebraMap K S))
        (CommRingCat.ofHom (algebraMap S C.functionField2))).symm)
  have key : e ≫ lift a b ≫ inv (lift p q) = g := by
    rw [← cancel_mono (lift p q), Category.assoc, Category.assoc, IsIso.inv_hom_id,
      Category.comp_id]
    apply CartesianMonoidalCategory.hom_ext
    · simp only [Category.assoc, lift_fst]
      apply Over.OverMorphism.ext
      exact product_function_field_of_generic_maps.generic_point_factorization p hA S hSA
    · simp only [Category.assoc, lift_snd]
      apply Over.OverMorphism.ext
      exact product_function_field_of_generic_maps.generic_point_factorization q hB S hSB
  have hsurj := hG C.toOver.left S (algebraMap S C.functionField2)
    (lift a b ≫ inv (lift p q)).left (congrArg CommaMorphism.left key)
  rw [eq_top_iff]
  intro x _
  obtain ⟨y, rfl⟩ := hsurj x
  exact y.2

end ArithmeticCore.AbelianHeights2.ArtinSchreier
