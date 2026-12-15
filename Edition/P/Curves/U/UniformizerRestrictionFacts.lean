/- Reading edition
Establishes the uniformizer and restriction facts for integral schemes by identifying the
generic field point's closed image with the generic point and tracking values through
stalk specializations.
-/

import P.Curves.W.WeightedCopyIngredientChain

noncomputable section

namespace ArithmeticCore.SmoothCurveData.WeightedCopyFamily



namespace generic_field_point_properties
open CategoryTheory AlgebraicGeometry

lemma closedPoint_genericFieldPoint2 (Y : Scheme.{0}) [IsIntegral Y] : pointImage (genericFieldPoint Y) = genericPoint Y :=
  Scheme.fromSpecStalk_closedPoint

lemma isUnitAt_algebraMap_iff2 {X : Scheme.{0}} [IsIntegral X] (y : X) (a : X.presheaf.stalk y) :
    IsUnitAt2 y (algebraMap _ X.functionField a) ↔ IsUnit a := by
  have hinj := IsFractionRing.injective (X.presheaf.stalk y) X.functionField
  constructor
  · rintro ⟨h0, -, hb⟩
    obtain ⟨b, hb⟩ := RingHom.mem_range.mp hb
    refine isUnit_iff_exists_inv'.mpr ⟨b, hinj ?_⟩
    rw [map_mul, hb, map_one, inv_mul_cancel₀ h0]
  · rintro ⟨u, rfl⟩
    have h1 : algebraMap _ X.functionField (↑u⁻¹ : X.presheaf.stalk y) *
        algebraMap _ X.functionField (u : X.presheaf.stalk y) = 1 := by
      rw [← map_mul, Units.inv_mul, map_one]
    refine ⟨right_ne_zero_of_mul_eq_one h1,
      RingHom.mem_range.mpr ⟨_, rfl⟩,
      RingHom.mem_range.mpr ⟨(↑u⁻¹ : X.presheaf.stalk y), ?_⟩⟩
    exact eq_inv_of_mul_eq_one_left h1

lemma hasValueAt_comp_of_specializes {Y X : Scheme.{0}} [IsIntegral X] {L : Type} [Field L] (i : Y ⟶ X)
    (p : Spec (.of L) ⟶ Y) (z : Y) (h : pointImage p ⤳ z) (a : X.presheaf.stalk (i z)) :
    HasValueAt (p ≫ i) (algebraMap _ X.functionField a)
      (Scheme.stalkClosedPointTo p (Y.presheaf.stalkSpecializes h (i.stalkMap z a))) := by
  refine ⟨X.presheaf.stalkSpecializes (i.base.hom.map_specializes h) a, ?_, ?_⟩
  · simp only [RingHom.algebraMap_toAlgebra]
    exact DFunLike.congr_fun
      (CommRingCat.hom_ext_iff.mp (TopCat.Presheaf.stalkSpecializes_comp X.presheaf _ _)) a
  · rw [Scheme.stalkClosedPointTo_comp]
    exact congrArg (Scheme.stalkClosedPointTo p).hom
      (Scheme.Hom.stalkSpecializes_stalkMap_apply i _ z h a)

lemma stalkClosedPointTo_generic_specializes {Y : Scheme.{0}} [IsIntegral Y] (z : Y) (h : pointImage (genericFieldPoint Y) ⤳ z)
    (b : Y.presheaf.stalk z) :
    Scheme.stalkClosedPointTo (genericFieldPoint Y) (Y.presheaf.stalkSpecializes h b) =
      algebraMap _ Y.functionField b := by
  simp only [genericFieldPoint, Scheme.stalkClosedPointTo_fromSpecStalk,
    TopCat.Presheaf.stalkCongr_hom, RingHom.algebraMap_toAlgebra]
  exact DFunLike.congr_fun
    (CommRingCat.hom_ext_iff.mp (TopCat.Presheaf.stalkSpecializes_comp Y.presheaf _ _)) b

end generic_field_point_properties

theorem generic_field_point_properties : UniformizerRestrictionStep := by
  intro _ _ _ Y X _ _ i
  have hη : pointImage (genericFieldPoint Y) = genericPoint Y := generic_field_point_properties.closedPoint_genericFieldPoint2 Y
  refine ⟨?_, ?_⟩
  · show i (pointImage (genericFieldPoint Y)) = _
    rw [hη]
  · intro z f hf
    obtain ⟨a, rfl⟩ := RingHom.mem_range.mp hf
    have hz : pointImage (genericFieldPoint Y) ⤳ z := hη ▸ (genericPoint_spec Y).specializes trivial
    refine ⟨algebraMap _ Y.functionField (i.stalkMap z a), ?_, RingHom.mem_range.mpr ⟨_, rfl⟩,
      ?_, ?_⟩
    · have := generic_field_point_properties.hasValueAt_comp_of_specializes i (genericFieldPoint Y) z hz a
      rwa [generic_field_point_properties.stalkClosedPointTo_generic_specializes] at this
    · rw [generic_field_point_properties.isUnitAt_algebraMap_iff2, generic_field_point_properties.isUnitAt_algebraMap_iff2]
      exact isUnit_map_iff (i.stalkMap z).hom a
    · intro L _ p c hp
      subst hp
      constructor
      · rintro ⟨a', ha', rfl⟩
        have := IsFractionRing.injective (X.presheaf.stalk (i (pointImage p))) X.functionField ha'
        subst this
        refine ⟨i.stalkMap _ a', rfl, ?_⟩
        rw [AlgebraicGeometry.Scheme.stalkClosedPointTo_comp]
        rfl
      · rintro ⟨b', hb', rfl⟩
        have := IsFractionRing.injective (Y.presheaf.stalk (pointImage p)) Y.functionField hb'
        subst this
        exact ⟨a, rfl, by rw [AlgebraicGeometry.Scheme.stalkClosedPointTo_comp]; rfl⟩

end ArithmeticCore.SmoothCurveData.WeightedCopyFamily
