/- Reading edition
Relates global sections to their germs in the function field and verifies compatibility of
constant evaluation and the generic point with the curve structure morphism.
-/

import P.Curves.W.WeightedCopyIngredientChain

noncomputable section

namespace ArithmeticCore.SmoothCurveData.WeightedCopyFamily



section
open CategoryTheory AlgebraicGeometry

theorem germ_stalk_closed_point_to_id (R : CommRingCat.{0}) [IsLocalRing R] (g : Spec R ⟶ Spec R)
    (hg : g = 𝟙 _) :
    (Spec R).presheaf.germ ⊤ (g (IsLocalRing.closedPoint R)) trivial ≫
      Scheme.stalkClosedPointTo g = (Scheme.ΓSpecIso R).hom := by
  rw [← Spec.map_id] at hg
  subst hg
  rw [Scheme.germ_stalkClosedPointTo_Spec, Category.comp_id]

theorem algebra_map_germ_eq_generic_germ (X : Scheme.{0}) [IsIntegral X] (y : X) (s : Γ(X, ⊤)) :
    algebraMap (X.presheaf.stalk y) X.functionField (X.presheaf.germ ⊤ y trivial s) =
      X.presheaf.germ ⊤ (genericPoint X) trivial s :=
  congrArg (fun φ => φ.hom s)
    (X.presheaf.germ_stalkSpecializes (U := ⊤) trivial ((genericPoint_spec X).specializes trivial))

theorem constant_has_value_at_point {F : Type} [Field F] (C : SmoothCurveData F) (x : C.RationalPoint2) (a : F) :
    HasValueAt x.1 (algebraMap F C.field a) a := by
  refine ⟨C.X.presheaf.germ ⊤ x.centre2 trivial (C.hom.appTop ((Scheme.ΓSpecIso (.of F)).inv a)),
    (algebra_map_germ_eq_generic_germ C.X _ _).trans rfl, ?_⟩
  have h1 := congrArg (fun φ => φ.hom ((Scheme.ΓSpecIso (.of F)).inv a))
    (germ_stalk_closed_point_to_id (.of F) (x.1 ≫ C.hom) x.2)
  have h3 := congrArg (fun φ => (φ ≫ Scheme.stalkClosedPointTo x.1).hom
    ((Scheme.ΓSpecIso (.of F)).inv a)) (C.hom.germ_stalkMap ⊤ x.centre2 trivial)
  simp only [Scheme.stalkClosedPointTo_comp] at h1 h3
  exact (h3.symm.trans h1).trans (by simp)

theorem generic_point_comp_curve_hom {F : Type} [Field F] (C : SmoothCurveData F) :
    genericFieldPoint C.X ≫ C.hom = spec (algebraMap F C.field) := by
  rw [← cancel_mono (Spec.map (Scheme.ΓSpecIso (.of F)).hom), Category.assoc,
    SpecMap_ΓSpecIso_hom, Scheme.toSpecΓ_naturality C.hom, genericFieldPoint,
    Scheme.fromSpecStalk_toSpecΓ_assoc, spec, ← SpecMap_ΓSpecIso_hom, ← Spec.map_comp,
    ← Spec.map_comp,
    show CommRingCat.ofHom (algebraMap F C.field) = (Scheme.ΓSpecIso (.of F)).inv ≫
      C.hom.appTop ≫ C.X.presheaf.germ ⊤ _ trivial from rfl, Iso.hom_inv_id_assoc]

end


theorem curve_local_facts_of_germ_properties : PointEvaluationStep := by
  intro _ hU hV F _ C
  have hc : ∀ a z, algebraMap F C.field a ∈ localRing2 z := fun a z =>
    ((hU C.X).2.2 ⊤ trivial
      (C.hom.appTop ((AlgebraicGeometry.Scheme.ΓSpecIso (.of F)).inv a)) z trivial).1
  refine ⟨generic_point_comp_curve_hom C, hc, fun x f a => ?_⟩
  obtain ⟨φ, hφ, hKer4⟩ := (hV C.X F x.1).1
  have hca : φ ⟨_, hc a (pointImage x.1)⟩ = a := by
    obtain ⟨_, e⟩ := (hφ _ a).1 (constant_has_value_at_point C x a)
    exact e
  have hEvalZero : ∀ g, VanishesAt2 x.centre2 g ↔ ∃ h : g ∈ localRing2 (pointImage x.1), φ ⟨g, h⟩ = 0 := by
    intro g
    constructor
    · rintro ⟨b, hb, rfl⟩
      have hg : algebraMap _ C.field b ∈ localRing2 (pointImage x.1) := ⟨b, rfl⟩
      refine ⟨hg, not_not.1 fun hNonzero => ?_⟩
      exact ((hU C.X).1 _ |>.2.2 _ hg).1 ((hKer4 ⟨_, hg⟩).1 hNonzero) ⟨b, hb, rfl⟩
    · rintro ⟨hg, e⟩
      by_contra hn
      exact ((hKer4 ⟨g, hg⟩).2 (((hU C.X).1 g).2.2 _ hg |>.2 hn)) e
  rw [hφ, hEvalZero]
  constructor
  · rintro ⟨h, e⟩
    refine ⟨sub_mem h (hc a _), ?_⟩
    have : (⟨f - algebraMap F C.field a, sub_mem h (hc a _)⟩ : localRing2 (pointImage x.1)) =
      ⟨f, h⟩ - ⟨_, hc a _⟩ := rfl
    rw [this, map_sub, e, hca, sub_self]
  · rintro ⟨h, e⟩
    have hf : f ∈ localRing2 (pointImage x.1) := by simpa using add_mem h (hc a (pointImage x.1))
    refine ⟨hf, ?_⟩
    have : (⟨f - algebraMap F C.field a, h⟩ : localRing2 (pointImage x.1)) =
      ⟨f, hf⟩ - ⟨_, hc a _⟩ := rfl
    rw [this, map_sub, hca, sub_eq_zero] at e
    exact e

end ArithmeticCore.SmoothCurveData.WeightedCopyFamily
