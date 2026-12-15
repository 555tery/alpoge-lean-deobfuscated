/- Reading edition
Extends algebraic homomorphisms to points over larger fields, proves compatibility with
base change and descends Galois equivariant homomorphisms to morphisms over the base
field.
-/

import Mathlib.AlgebraicGeometry.Morphisms.WeaklyEtale
import Mathlib.AlgebraicGeometry.Sites.Fpqc
import Mathlib.CategoryTheory.ExtremalEpi
import P.ExplicitBounds.A.AlgebraicHomomorphismsOfGeometricPoints

section
open ArithBounds.Embedding6
namespace ArithBounds.AbelianVariety2

open CategoryTheory AlgebraicGeometry Limits MonObj
variable {K F : AlgebraicIntermediateField} {A : AbelianVariety4 K} {B : AbelianVariety4 F}

noncomputable abbrev geometricBaseChange (A : AbelianVariety4 K) : Scheme.{0} :=
  pullback A.X.hom (specMap3 (algebraMap K RationalAlgebraicClosure))

instance : IsIntegral (geometricBaseChange A) :=
  GeometricallyIntegral.geometrically_isIntegral _ _ _ (.of_hasPullback _ _)

variable {Ω Ω' : Type} [CommRing Ω] [CommRing Ω'] {a : K →+* Ω} {b : F →+* Ω}

def pointOfOverHom (x : specOver3 a ⟶ A.X) : Points2 A a := Additive.ofMul x

theorem id_comp_algebraMap (K : AlgebraicIntermediateField) :
    (RingHom.id RationalAlgebraicClosure).comp (algebraMap K RationalAlgebraicClosure) = algebraMap K RationalAlgebraicClosure := rfl

noncomputable def baseChangePoint (e : RationalAlgebraicClosure →+* Ω) (ha : e.comp (algebraMap K RationalAlgebraicClosure) = a)
    (P : Points2 A a) :
    Spec (.of Ω) ⟶ geometricBaseChange A :=
  pullback.lift P.toSchemeHom (specMap3 e) (by
    rw [point_comp_structure_map2, specMap_comp4, ha])

@[reassoc] theorem quotient_local_point_fst (e : RationalAlgebraicClosure →+* Ω) (ha : e.comp (algebraMap K RationalAlgebraicClosure) = a)
    (P : Points2 A a) :
    baseChangePoint e ha P ≫ pullback.fst _ _ = P.toSchemeHom := pullback.lift_fst _ _ _

@[reassoc] theorem quotient_local_point_snd (e : RationalAlgebraicClosure →+* Ω) (ha : e.comp (algebraMap K RationalAlgebraicClosure) = a)
    (P : Points2 A a) :
    baseChangePoint e ha P ≫ pullback.snd _ _ = specMap3 e := pullback.lift_snd _ _ _

theorem specMap_id (R : Type) [CommRing R] : specMap3 (RingHom.id R) = 𝟙 _ := by
  simp [specMap3]

variable {φ φ' : AlgebraicPoints2 A →+ AlgebraicPoints2 B}
section Add
variable {T : Scheme.{0}} (t : T ⟶ Spec (.of RationalAlgebraicClosure))

noncomputable def overPointOfBaseChange {e : RationalAlgebraicClosure →+* Ω} (ha : e.comp (algebraMap K RationalAlgebraicClosure) = a)
    (s : Spec (.of Ω) ⟶ T) (hs : s ≫ t = specMap3 e) :
    specOver3 a ⟶ Over.mk (t ≫ specMap3 (algebraMap K RationalAlgebraicClosure)) :=
  Over.homMk s (by
    change s ≫ t ≫ _ = specMap3 a
    rw [reassoc_of% hs, specMap_comp4, ha])

end Add

end ArithBounds.AbelianVariety2

end

section
open ArithBounds.Embedding6
namespace ArithBounds.AbelianVariety2

open CategoryTheory AlgebraicGeometry Limits MonObj
variable {K F : AlgebraicIntermediateField} {A : AbelianVariety4 K} {B : AbelianVariety4 F}

theorem hom_ext_of_closed_points {W Y S : Scheme.{0}} (t : W ⟶ Spec (.of RationalAlgebraicClosure))
    [LocallyOfFiniteType t]
    [IsReduced W] (i : Y ⟶ S) [IsSeparated i] {f g : W ⟶ Y} (h : f ≫ i = g ≫ i)
    (H : ∀ s : Spec (.of RationalAlgebraicClosure) ⟶ W, s ≫ t = 𝟙 _ → s ≫ f = s ≫ g) : f = g := by
  have : JacobsonSpace W := LocallyOfFiniteType.jacobsonSpace t
  refine ext_of_fromSpecResidueField_eq f g i (closedPoints W) ?_ (fun x hx => ?_) h
  · rw [dense_iff_closure_eq, closure_closedPoints]
  · rw [← cancel_epi (Spec.map (residueFieldIsoBase t x hx).hom), ← Category.assoc,
      ← Category.assoc]
    exact H (pointOfClosedPoint t x hx) (pointOfClosedPoint_comp t x hx)

variable {Ω Ω' : Type} [CommRing Ω] [CommRing Ω'] {a : K →+* Ω} {b : F →+* Ω}

noncomputable def pointOfSchemeHom (m : Spec (.of Ω) ⟶ A.X.left)
    (h : m ≫ A.X.hom = specMap3 a) : Points2 A a :=
  pointOfOverHom (Over.homMk m h)

theorem base_change_hom_ext {f g : geometricBaseChange A ⟶ B.X.left} (h : f ≫ B.X.hom = g ≫ B.X.hom)
    (H : ∀ P : AlgebraicPoints2 A,
      baseChangePoint (RingHom.id RationalAlgebraicClosure) (id_comp_algebraMap K) P ≫ f = baseChangePoint
      (RingHom.id RationalAlgebraicClosure) (id_comp_algebraMap K) P ≫ g) : f = g := by
  refine hom_ext_of_closed_points (pullback.snd _ _) B.X.hom h fun s hs => ?_
  have e : s = baseChangePoint (RingHom.id RationalAlgebraicClosure) (id_comp_algebraMap K)
    (pointOfSchemeHom (s ≫ pullback.fst _ _)
      (by rw [Category.assoc, pullback.condition, reassoc_of% hs])) :=
    pullback.hom_ext (by rw [quotient_local_point_fst]; rfl) (by rw [quotient_local_point_snd, specMap_id, hs])
  rw [e]
  exact H _

variable {φ φ' : AlgebraicPoints2 A →+ AlgebraicPoints2 B}

noncomputable def representingMorphism (h : IsAlgebraicHom φ) : geometricBaseChange A ⟶ B.X.left := h.choose

@[reassoc] theorem representing_morphism_over_base (h : IsAlgebraicHom φ) :
    representingMorphism h ≫ B.X.hom = pullback.snd _ _ ≫ specMap3 (algebraMap F RationalAlgebraicClosure) :=
      h.choose_spec.1

theorem representing_morphism_on_points (h : IsAlgebraicHom φ) (P : AlgebraicPoints2 A) :
    baseChangePoint (RingHom.id RationalAlgebraicClosure) (id_comp_algebraMap K) P ≫ representingMorphism h =
    (φ P).toSchemeHom :=
  (h.choose_spec.2 P _ (quotient_local_point_fst _ _ _) (by rw [quotient_local_point_snd, specMap_id])).symm

noncomputable def extendPointMap (h : IsAlgebraicHom φ) (e : RationalAlgebraicClosure →+* Ω)
    (ha : e.comp (algebraMap K RationalAlgebraicClosure) = a)
    (hb : e.comp (algebraMap F RationalAlgebraicClosure) = b) (P : Points2 A a) : Points2 B b :=
  pointOfSchemeHom (baseChangePoint e ha P ≫ representingMorphism h) (by
    rw [Category.assoc, representing_morphism_over_base, quotient_local_point_snd_assoc, specMap_comp4,
      hb])

theorem extend_point_map_id (h : IsAlgebraicHom φ) (P : AlgebraicPoints2 A) :
    extendPointMap h (RingHom.id RationalAlgebraicClosure) (id_comp_algebraMap K)
    (id_comp_algebraMap F) P = φ P :=
  Points2.ext (representing_morphism_on_points h P)

section Add
variable {T : Scheme.{0}} (t : T ⟶ Spec (.of RationalAlgebraicClosure))

noncomputable def mapOverHom (h : IsAlgebraicHom φ)
    (x : Over.mk (t ≫ specMap3 (algebraMap K RationalAlgebraicClosure)) ⟶ A.X) :
    Over.mk (t ≫ specMap3 (algebraMap F RationalAlgebraicClosure)) ⟶ B.X :=
  Over.homMk (pullback.lift x.left t (Over.w x) ≫ representingMorphism h) ((Category.assoc _ _ _).trans (by
    rw [representing_morphism_over_base, pullback.lift_snd_assoc]; rfl))

theorem map_over_hom_eval (h : IsAlgebraicHom φ) {e : RationalAlgebraicClosure →+* Ω}
    (ha : e.comp (algebraMap K RationalAlgebraicClosure) = a)
    (hb : e.comp (algebraMap F RationalAlgebraicClosure) = b) (s : Spec (.of Ω) ⟶ T) (hs : s ≫ t = specMap3 e)
    (x : Over.mk (t ≫ specMap3 (algebraMap K RationalAlgebraicClosure)) ⟶ A.X) :
    overPointOfBaseChange t hb s hs ≫ mapOverHom t h x =
      (extendPointMap h e ha hb (pointOfOverHom (overPointOfBaseChange t ha s hs ≫ x))).toOverHom := by
  apply Over.OverMorphism.ext
  change s ≫ pullback.lift _ _ _ ≫ representingMorphism h = baseChangePoint _ _ _ ≫ representingMorphism h
  rw [← Category.assoc]
  congr 1
  refine pullback.hom_ext ?_ ?_
  · rw [Category.assoc, pullback.lift_fst, quotient_local_point_fst]; rfl
  · rw [Category.assoc, pullback.lift_snd, quotient_local_point_snd, hs]

theorem map_over_hom_mul [LocallyOfFiniteType t] [IsReduced T] (h : IsAlgebraicHom φ)
    (x y : Over.mk (t ≫ specMap3 (algebraMap K RationalAlgebraicClosure)) ⟶ A.X) :
    mapOverHom t h (x * y) = mapOverHom t h x * mapOverHom t h y := by
  apply Over.OverMorphism.ext
  refine hom_ext_of_closed_points t B.X.hom ((Over.w _).trans (Over.w _).symm) fun s hs => ?_
  have hs' : s ≫ t = specMap3 (RingHom.id RationalAlgebraicClosure) := by rw [hs, specMap_id]
  have k : overPointOfBaseChange t (id_comp_algebraMap F) s hs' ≫ mapOverHom t h (x * y) =
      overPointOfBaseChange t (id_comp_algebraMap F) s hs' ≫
        (mapOverHom t h x * mapOverHom t h y) := by
    rw [MonObj.comp_mul, map_over_hom_eval t h (id_comp_algebraMap K),
      map_over_hom_eval t h (id_comp_algebraMap K),
      map_over_hom_eval t h (id_comp_algebraMap K), extend_point_map_id,
        extend_point_map_id, extend_point_map_id, MonObj.comp_mul]
    exact congrArg Points2.toOverHom (φ.map_add _ _)
  exact congrArg CommaMorphism.left k

end Add

theorem extend_point_map_add (h : IsAlgebraicHom φ) (e : RationalAlgebraicClosure →+* Ω)
    (ha : e.comp (algebraMap K RationalAlgebraicClosure) = a)
    (hb : e.comp (algebraMap F RationalAlgebraicClosure) = b) (P Q : Points2 A a) :
    extendPointMap h e ha hb (P + Q) = extendPointMap h e ha hb P + extendPointMap h e ha hb Q := by
  let u : geometricBaseChange A ⟶ Spec (.of RationalAlgebraicClosure) := pullback.snd _ _
  let t : pullback u u ⟶ Spec (.of RationalAlgebraicClosure) := pullback.fst u u ≫ u
  have : IsLocallyNoetherian (geometricBaseChange A) := LocallyOfFiniteType.isLocallyNoetherian u
  have : IsIntegral (pullback u u) := inferInstance
  let x : Over.mk (t ≫ specMap3 (algebraMap K RationalAlgebraicClosure)) ⟶ A.X :=
    Over.homMk (pullback.fst u u ≫ pullback.fst _ _) ((Category.assoc _ _ _).trans (by
      rw [pullback.condition]; exact (Category.assoc _ _ _).symm))
  let y : Over.mk (t ≫ specMap3 (algebraMap K RationalAlgebraicClosure)) ⟶ A.X :=
    Over.homMk (pullback.snd u u ≫ pullback.fst _ _) ((Category.assoc _ _ _).trans (by
      rw [pullback.condition, ← Category.assoc]
      exact congrArg (· ≫ _) pullback.condition.symm))
  let s : Spec (.of Ω) ⟶ pullback u u := pullback.lift (baseChangePoint e ha P) (baseChangePoint e ha Q)
    ((quotient_local_point_snd _ _ _).trans (quotient_local_point_snd _ _ _).symm)
  have hs : s ≫ t = specMap3 e := (pullback.lift_fst_assoc _ _ _ _).trans (quotient_local_point_snd _ _ _)
  have hx : overPointOfBaseChange t ha s hs ≫ x = P.toOverHom :=
    Over.OverMorphism.ext ((pullback.lift_fst_assoc _ _ _ _).trans (quotient_local_point_fst _ _ _))
  have hy : overPointOfBaseChange t ha s hs ≫ y = Q.toOverHom :=
    Over.OverMorphism.ext ((pullback.lift_snd_assoc _ _ _ _).trans (quotient_local_point_fst _ _ _))
  have k := congrArg (overPointOfBaseChange t hb s hs ≫ ·) (map_over_hom_mul t h x y)
  simp only [MonObj.comp_mul, map_over_hom_eval t h ha] at k
  rw [hx, hy] at k
  exact k

noncomputable def valuation_controlled_extension (h : IsAlgebraicHom φ) (e : RationalAlgebraicClosure →+* Ω)
    (ha : e.comp (algebraMap K RationalAlgebraicClosure) = a)
    (hb : e.comp (algebraMap F RationalAlgebraicClosure) = b) : Points2 A a →+ Points2 B b :=
  AddMonoidHom.mk' (extendPointMap h e ha hb) (extend_point_map_add h e ha hb)

theorem extended_hom_naturality (h : IsAlgebraicHom φ) {e : RationalAlgebraicClosure →+* Ω}
    (ha : e.comp (algebraMap K RationalAlgebraicClosure) = a)
    (hb : e.comp (algebraMap F RationalAlgebraicClosure) = b) {a' : K →+* Ω'} {b' : F →+* Ω'} (ψ : Ω →+* Ω')
    (ha' : ψ.comp a = a') (hb' : ψ.comp b = b') {e' : RationalAlgebraicClosure →+* Ω'} (he : ψ.comp e = e')
    (ha'' : e'.comp (algebraMap K RationalAlgebraicClosure) = a') (hZeroEq : e'.comp (algebraMap F RationalAlgebraicClosure) = b')
      (P : Points2 A a) :
    Points2.mapPoints B ψ hb' (valuation_controlled_extension h e ha hb P) = valuation_controlled_extension h e' ha'' hZeroEq
      (Points2.mapPoints A ψ ha' P) := by
  apply Points2.ext
  change specMap3 ψ ≫ baseChangePoint _ _ _ ≫ representingMorphism h = baseChangePoint _ _ _ ≫ representingMorphism h
  rw [← Category.assoc]
  congr 1
  refine pullback.hom_ext ?_ ?_
  · rw [Category.assoc, quotient_local_point_fst, quotient_local_point_fst]; rfl
  · rw [Category.assoc, quotient_local_point_snd, quotient_local_point_snd, specMap_comp4, he]

theorem extended_hom_on_geometric_points (h : IsAlgebraicHom φ) {e : RationalAlgebraicClosure →+* Ω}
    (ha : e.comp (algebraMap K RationalAlgebraicClosure) = a)
    (hb : e.comp (algebraMap F RationalAlgebraicClosure) = b) (P : AlgebraicPoints2 A) :
    valuation_controlled_extension h e ha hb (Points2.mapPoints A e ha P) = Points2.mapPoints B e hb (φ P) := by
  rw [← extend_point_map_id h P]
  exact (extended_hom_naturality h (id_comp_algebraMap K) (id_comp_algebraMap F) e ha hb
    rfl ha hb P).symm

noncomputable def galoisBaseChangeMap (A : AbelianVariety4 K) (g : absoluteFixingGroup K) :
    geometricBaseChange A ⟶ geometricBaseChange A :=
  pullback.lift (pullback.fst _ _) (pullback.snd _ _ ≫ specMap3
    (g.1 : RationalAlgebraicClosure →+* RationalAlgebraicClosure)) (by
    rw [Category.assoc, specMap_comp4, fixing_aut_comp_algebraMap, pullback.condition])

theorem quotient_local_point_galois_map (g : absoluteFixingGroup K) {e e' : RationalAlgebraicClosure →+* Ω}
    (he : e.comp (g.1 : RationalAlgebraicClosure →+* RationalAlgebraicClosure) = e')
    (ha : e.comp (algebraMap K RationalAlgebraicClosure) = a) (ha' : e'.comp (algebraMap K RationalAlgebraicClosure) = a)
      (P : Points2 A a) :
    baseChangePoint e ha P ≫ galoisBaseChangeMap A g = baseChangePoint e' ha' P := by
  refine pullback.hom_ext ?_ ?_
  · rw [galoisBaseChangeMap, Category.assoc, pullback.lift_fst, quotient_local_point_fst, quotient_local_point_fst]
  · rw [galoisBaseChangeMap, Category.assoc, pullback.lift_snd, quotient_local_point_snd_assoc, quotient_local_point_snd,
      specMap_comp4, he]

theorem galois_twist_on_geometric_points (h : IsAlgebraicHom φ) {g : absoluteFixingGroup K} {g' : absoluteFixingGroup F}
    (hg : g.1 = g'.1) (P : AlgebraicPoints2 A) :
    baseChangePoint (RingHom.id RationalAlgebraicClosure) (id_comp_algebraMap K)
      (g • P) ≫ galoisBaseChangeMap A g ≫ representingMorphism h = (g' • φ P).toSchemeHom := by
  rw [← Category.assoc, quotient_local_point_galois_map g (e' :=
    g.1) rfl (id_comp_algebraMap K) (fixing_aut_comp_algebraMap g)]
  exact congrArg Points2.toSchemeHom ((extended_hom_on_geometric_points h (fixing_aut_comp_algebraMap g)
    (hg ▸ fixing_aut_comp_algebraMap g') P).trans (by
    apply Points2.ext
    change specMap3 _ ≫ _ = specMap3 _ ≫ _
    rw [hg]))

theorem galois_twist_over_base (h : IsAlgebraicHom φ) {g : absoluteFixingGroup K}
    {g' : absoluteFixingGroup F} (hg : g.1 = g'.1) :
    (galoisBaseChangeMap A g ≫ representingMorphism h) ≫ B.X.hom = pullback.snd _ _ ≫ specMap3
      (algebraMap F RationalAlgebraicClosure) := by
  rw [Category.assoc, representing_morphism_over_base, galoisBaseChangeMap, pullback.lift_snd_assoc,
    Category.assoc, specMap_comp4, hg,
    fixing_aut_comp_algebraMap]

end ArithBounds.AbelianVariety2

end

section
open ArithBounds.Embedding6
namespace ArithBounds.AbelianVariety2

open CategoryTheory AlgebraicGeometry Limits MonObj MonoidalCategory CartesianMonoidalCategory
section
variable {K : AlgebraicIntermediateField}

theorem isReduced_tensor_algebraic_closure (L : Type) [Field L] [Algebra K L] :
    IsReduced (TensorProduct K L RationalAlgebraicClosure) := by
  refine IsReduced.tensorProduct_of_flat_of_forall_fg fun B hB => ?_
  have := (Subalgebra.fg_iff_finiteType B).1 hB
  let _ : Field B := (Subalgebra.isField_of_algebraic B).toField
  have : Algebra.IsAlgebraic K B := .of_injective B.val Subtype.val_injective
  have : Algebra.FormallyUnramified K B := .of_isSeparable K B
  exact Algebra.FormallyUnramified.isReduced_of_field L _

instance : GeometricallyReduced (specMap3 (algebraMap K RationalAlgebraicClosure)) := by
  refine ⟨geometrically_iff_of_commRing_of_isClosedUnderIsomorphisms.2 fun L _ _ => ?_⟩
  have := isReduced_tensor_algebraic_closure (K := K) L
  exact isReduced_of_isOpenImmersion (pullbackSymmetry _ _ ≪≫ pullbackSpecIso K L RationalAlgebraicClosure).hom

instance : Flat (specMap3 (algebraMap K RationalAlgebraicClosure)) := inferInstance

instance : Surjective (specMap3 (algebraMap K RationalAlgebraicClosure)) := inferInstance

theorem exists_fixing_aut_of_comp_eq {Ω : Type} [Field Ω] {e e' : RationalAlgebraicClosure →+* Ω}
    (h : e.comp (algebraMap K RationalAlgebraicClosure) = e'.comp (algebraMap K RationalAlgebraicClosure)) :
    ∃ g : absoluteFixingGroup K, e.comp (g.1 : RationalAlgebraicClosure →+* RationalAlgebraicClosure) = e' := by
  let _ : Algebra RationalAlgebraicClosure Ω := e.toAlgebra
  let φ : RationalAlgebraicClosure →ₐ[K] Ω := ⟨e', fun x => (RingHom.congr_fun h x).symm⟩
  exact ⟨⟨(φ.restrictNormal' RationalAlgebraicClosure).toRingEquiv, fun z hz =>
    (φ.restrictNormal' RationalAlgebraicClosure).commutes ⟨z, hz⟩⟩,
    RingHom.ext fun x => φ.restrictNormal_commutes RationalAlgebraicClosure x⟩

variable {A B : AbelianVariety4 K} {φ : AlgebraicPoints2 A →+ AlgebraicPoints2 B}

theorem representing_morphism_invariant (h : IsEquivariantAlgebraicHom φ) (g : absoluteFixingGroup K) :
    galoisBaseChangeMap A g ≫ representingMorphism h.alg = representingMorphism h.alg :=
  base_change_hom_ext ((galois_twist_over_base h.alg rfl).trans
    (representing_morphism_over_base h.alg).symm) fun P => by
    rw [← smul_inv_smul g P, galois_twist_on_geometric_points h.alg rfl,
      representing_morphism_on_points, smul_inv_smul, ← h.smul,
      smul_inv_smul]

theorem representing_morphism_eq_on_fibres (h : IsEquivariantAlgebraicHom φ) {Ω : Type} [Field Ω]
    {a b : Spec (.of Ω) ⟶ geometricBaseChange A}
    (e : a ≫ pullback.fst _ _ = b ≫ pullback.fst _ _) :
      a ≫ representingMorphism h.alg = b ≫ representingMorphism h.alg := by
  obtain ⟨⟨e₁⟩, h₁⟩ := Spec.map_surjective (a ≫ pullback.snd _ _)
  obtain ⟨⟨e₂⟩, h₂⟩ := Spec.map_surjective (b ≫ pullback.snd _ _)
  change specMap3 e₁ = _ at h₁
  change specMap3 e₂ = _ at h₂
  obtain ⟨g, rfl⟩ := exists_fixing_aut_of_comp_eq (K := K) (e := e₁) (e' := e₂) (by
    have : specMap3 (e₁.comp (algebraMap K RationalAlgebraicClosure)) = specMap3
      (e₂.comp (algebraMap K RationalAlgebraicClosure)) := by
      rw [← specMap_comp4, ← specMap_comp4, h₁, h₂, Category.assoc, Category.assoc,
        ← pullback.condition, reassoc_of% e]
    exact congrArg CommRingCat.Hom.hom (Spec.map_injective this))
  have : b = a ≫ galoisBaseChangeMap A g := pullback.hom_ext
    (by rw [galoisBaseChangeMap, Category.assoc, pullback.lift_fst, e])
    (by rw [galoisBaseChangeMap, Category.assoc, pullback.lift_snd, ← h₂, ← Category.assoc, ← h₁,
      specMap_comp4])
  rw [this, Category.assoc, representing_morphism_invariant h]

theorem over_hom_ext_geometric_points {u v : A.X ⟶ B.X} (h : ∀ P : AlgebraicPoints2 A,
    P.toOverHom ≫ u = P.toOverHom ≫ v) : u = v := by
  apply Over.OverMorphism.ext
  rw [← cancel_epi (pullback.fst A.X.hom (specMap3 (algebraMap K RationalAlgebraicClosure)))]
  refine base_change_hom_ext (by rw [Category.assoc, Category.assoc, Over.w, Over.w]) fun P => ?_
  rw [quotient_local_point_fst_assoc, quotient_local_point_fst_assoc]
  exact congrArg CommaMorphism.left (h P)

theorem exists_descended_morphism (h : IsEquivariantAlgebraicHom φ) :
    ∃ f : A.X ⟶ B.X, ∀ P, (φ P).toOverHom = P.toOverHom ≫ f := by
  let p := pullback.fst A.X.hom (specMap3 (algebraMap K RationalAlgebraicClosure))
  have : IsLocallyNoetherian (geometricBaseChange A) :=
    LocallyOfFiniteType.isLocallyNoetherian (pullback.snd A.X.hom
      (specMap3 (algebraMap K RationalAlgebraicClosure)))
  have k : pullback.fst p p ≫ representingMorphism h.alg = pullback.snd p p ≫ representingMorphism h.alg :=
    ext_of_fromSpecResidueField_eq _ _ B.X.hom Set.univ dense_univ
      (fun x _ => by
        rw [← Category.assoc, ← Category.assoc]
        exact representing_morphism_eq_on_fibres h (Ω := (pullback p p).residueField x) (by
          rw [Category.assoc, Category.assoc, pullback.condition]))
      (by rw [Category.assoc, Category.assoc, representing_morphism_over_base, ← pullback.condition,
        pullback.condition_assoc])
  let f := EffectiveEpi.desc p (representingMorphism h.alg) fun a b e => by
    rw [← pullback.lift_fst a b e, Category.assoc, k, pullback.lift_snd_assoc]
  have hf : p ≫ f = representingMorphism h.alg := EffectiveEpi.fac _ _ _
  refine ⟨Over.homMk f (by
    rw [← cancel_epi p, reassoc_of% hf, representing_morphism_over_base, pullback.condition]),
    fun P => Over.OverMorphism.ext ?_⟩
  change (φ P).toSchemeHom = P.toSchemeHom ≫ f
  rw [← representing_morphism_on_points h.alg, ← hf, quotient_local_point_fst_assoc]

end

end ArithBounds.AbelianVariety2

end

section
open ArithBounds.Embedding6
namespace ArithBounds.AbelianVariety2

open CategoryTheory AlgebraicGeometry Limits
open scoped TensorProduct
variable {K : AlgebraicIntermediateField} {A B : AbelianVariety4 K}

theorem specMap_fixing_aut_comp (g : absoluteFixingGroup K) :
    specMap3 (g.1 : RationalAlgebraicClosure →+* RationalAlgebraicClosure) ≫ specMap3
      (algebraMap K RationalAlgebraicClosure) = specMap3 (algebraMap K RationalAlgebraicClosure) := by
  rw [specMap_comp4, fixing_aut_comp_algebraMap]

noncomputable def galoisPullbackMap (A : AbelianVariety4 K) (g : absoluteFixingGroup K) :
    pullback A.X.hom (specMap3 (algebraMap K RationalAlgebraicClosure)) ⟶ pullback A.X.hom
      (specMap3 (algebraMap K RationalAlgebraicClosure)) :=
  pullback.lift (pullback.fst _ _) (pullback.snd _ _ ≫ specMap3
    (g.1 : RationalAlgebraicClosure →+* RationalAlgebraicClosure)) (by
    rw [Category.assoc, specMap_fixing_aut_comp, pullback.condition])

noncomputable def geometricPointLift (P : AlgebraicPoints2 A) :
    Spec (.of RationalAlgebraicClosure) ⟶ pullback A.X.hom (specMap3 (algebraMap K RationalAlgebraicClosure)) :=
  pullback.lift P.toSchemeHom (𝟙 _) ((point_comp_structure_map2 P).trans (Category.id_comp _).symm)

theorem geometric_point_lift_smul (g : absoluteFixingGroup K) (P : AlgebraicPoints2 A) :
    geometricPointLift (g • P) ≫ galoisPullbackMap A g = specMap3 (g.1 : RationalAlgebraicClosure →+* RationalAlgebraicClosure) ≫
      geometricPointLift P := by
  apply pullback.hom_ext
  · simp only [galoisPullbackMap, geometricPointLift, Category.assoc, pullback.lift_fst]
    rfl
  · simp only [galoisPullbackMap, geometricPointLift, Category.assoc, pullback.lift_snd,
      pullback.lift_snd_assoc,
      Category.id_comp, Category.comp_id]

theorem is_algebraic_hom_galois_conjugate {φ : AlgebraicPoints2 A →+ AlgebraicPoints2 B} (h : IsAlgebraicHom φ)
    (g : absoluteFixingGroup K) :
    IsAlgebraicHom ((DistribSMul.toAddMonoidHom (AlgebraicPoints2 B) g).comp
      (φ.comp (DistribSMul.toAddMonoidHom (AlgebraicPoints2 A) g⁻¹))) := by
  obtain ⟨f, hf, h⟩ := h
  refine ⟨galoisPullbackMap A g ≫ f, ?_, fun P s h₁ h₂ => ?_⟩
  · rw [Category.assoc, hf, galoisPullbackMap, pullback.lift_snd_assoc, Category.assoc,
      specMap_fixing_aut_comp]
  · obtain rfl : s = geometricPointLift (g • g⁻¹ • P) := pullback.hom_ext
      (by rw [h₁, smul_inv_smul, geometricPointLift, pullback.lift_fst]) (by
        rw [h₂, geometricPointLift, pullback.lift_snd])
    rw [← Category.assoc, geometric_point_lift_smul, Category.assoc,
      ← h _ (geometricPointLift (g⁻¹ • P)) (pullback.lift_fst _ _ _) (pullback.lift_snd _ _ _)]
    rfl

end ArithBounds.AbelianVariety2

end
