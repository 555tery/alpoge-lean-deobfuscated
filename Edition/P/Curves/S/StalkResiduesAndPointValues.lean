/- Reading edition
Identifies stalks with local subrings of the function field and describes point values,
units and extension of the residue field through these identifications.
-/

import P.Curves.W.WeightedCopyIngredientChain

noncomputable section

namespace ArithmeticCore.SmoothCurveData.WeightedCopyFamily



namespace PointEvaluationProperties

open CategoryTheory AlgebraicGeometry

variable {X : Scheme.{0}} [IsIntegral X]

theorem inj (x : X) : Function.Injective (algebraMap (X.presheaf.stalk x) X.functionField) :=
  IsFractionRing.injective _ _

theorem is_unit_iff_is_unit_at_algebra_map (x : X) (a : X.presheaf.stalk x) :
    IsUnit a ↔ IsUnitAt2 x (algebraMap (X.presheaf.stalk x) X.functionField a) := by
  constructor
  · intro ha
    obtain ⟨b, hb⟩ := ha.exists_right_inv
    have h1 : algebraMap (X.presheaf.stalk x) X.functionField a *
        algebraMap (X.presheaf.stalk x) X.functionField b = 1 := by
      rw [← map_mul, hb, map_one]
    refine ⟨left_ne_zero_of_mul_eq_one h1, ⟨a, rfl⟩, ⟨b, ?_⟩⟩
    exact (eq_inv_of_mul_eq_one_right h1).symm ▸ rfl
  · rintro ⟨hNonzero, -, ⟨b, hb⟩⟩
    refine IsUnit.of_mul_eq_one b (inj x ?_)
    rw [map_mul, map_one, hb, mul_inv_cancel₀ hNonzero]

noncomputable def stalkEquivLocalRing2 (x : X) : X.presheaf.stalk x ≃+* localRing2 x :=
  RingEquiv.ofBijective (algebraMap (X.presheaf.stalk x) X.functionField).rangeRestrict
    ⟨fun _ _ h => inj x (congrArg Subtype.val h), RingHom.rangeRestrict_surjective _⟩

theorem coe_stalkEquiv_apply (x : X) (a : X.presheaf.stalk x) :
    (stalkEquivLocalRing2 x a : X.functionField) = algebraMap (X.presheaf.stalk x) X.functionField a := rfl

theorem field_hom_is_local_hom {K K' : Type} [Field K] [Field K'] (σ : K →+* K') : IsLocalHom σ :=
  ⟨fun a ha => isUnit_iff_ne_zero.mpr fun h => by simp [h] at ha⟩

theorem algebraMap_germ_eq_generic_germ (U : X.Opens) (h : genericPoint X ∈ U) (x : X) (hx : x ∈ U)
    (a : Γ(X, U)) : algebraMap (X.presheaf.stalk x) X.functionField (X.presheaf.germ U x hx a) =
      X.presheaf.germ U _ h a := by
  rw [RingHom.algebraMap_toAlgebra]
  exact TopCat.Presheaf.germ_stalkSpecializes_apply X.presheaf hx _ a

omit [IsIntegral X] in
theorem germ_comp_stalkClosedPointTo_congr {L : Type} [Field L] (q₁ q₂ : Spec (.of L) ⟶ X) (e : q₁ = q₂) (U : X.Opens)
    (h₁ : pointImage q₁ ∈ U) (h₂ : pointImage q₂ ∈ U) :
    X.presheaf.germ U _ h₁ ≫ Scheme.stalkClosedPointTo q₁ =
      X.presheaf.germ U _ h₂ ≫ Scheme.stalkClosedPointTo q₂ := by
  subst e; rfl

theorem hasValueAt_iff_exists_stalk_lift {L : Type} [Field L] (q : Spec (.of L) ⟶ X) (x : X)
    (ψ : X.presheaf.stalk x ⟶ CommRingCat.of L) (hx : pointImage q = x)
    (hψ : ∀ (U : X.Opens) (hU : pointImage q ∈ U),
      X.presheaf.germ U _ hU ≫ Scheme.stalkClosedPointTo q = X.presheaf.germ U x (hx ▸ hU) ≫ ψ)
    (f : X.functionField) (z : L) :
    HasValueAt q f z ↔ ∃ a, algebraMap (X.presheaf.stalk x) X.functionField a = f ∧ ψ a = z := by
  subst hx
  have : Scheme.stalkClosedPointTo q = ψ :=
    TopCat.Presheaf.stalk_hom_ext _ fun U hU => hψ U hU
  simp only [HasValueAt, this]

theorem point_evaluation_properties : PointEvaluationProperties := by
  intro X _ L _ p
  have hVal2 : ∀ f z, HasValueAt p f z ↔ ∃ a : X.presheaf.stalk (pointImage p),
      algebraMap _ X.functionField a = f ∧ Scheme.stalkClosedPointTo p a = z := fun _ _ => Iff.rfl
  refine ⟨?_, ?_, ?_⟩
  · let e := stalkEquivLocalRing2 (pointImage p)
    refine ⟨(Scheme.stalkClosedPointTo p).hom.comp e.symm.toRingHom, ?_, ?_⟩
    · intro f z
      rw [hVal2]
      constructor
      · rintro ⟨a, rfl, rfl⟩
        refine ⟨⟨a, rfl⟩, ?_⟩
        have : (⟨_, ⟨a, rfl⟩⟩ : localRing2 (pointImage p)) = e a := rfl
        simp [this]
      · rintro ⟨h, rfl⟩
        refine ⟨e.symm ⟨f, h⟩, ?_, rfl⟩
        rw [← coe_stalkEquiv_apply, RingEquiv.apply_symm_apply]
    · intro f
      have hf : f.1 = algebraMap _ X.functionField (e.symm f) := by
        rw [← coe_stalkEquiv_apply, RingEquiv.apply_symm_apply]
      rw [hf, ← is_unit_iff_is_unit_at_algebra_map, RingHom.comp_apply, ← isUnit_iff_ne_zero]
      exact isUnit_map_iff _ _
  · intro U h a z hx
    rw [hVal2]
    constructor
    · rintro ⟨b, hb, rfl⟩
      refine ⟨hx, congrArg _ (inj _ ?_)⟩
      rw [hb, algebraMap_germ_eq_generic_germ U h _ hx]
    · rintro ⟨hx', rfl⟩
      exact ⟨_, algebraMap_germ_eq_generic_germ U h _ hx' a, rfl⟩
  · intro L' _ σ
    have : IsLocalHom σ := field_hom_is_local_hom σ
    have : IsLocalHom (CommRingCat.ofHom σ).hom := field_hom_is_local_hom σ
    have hPoint4 : pointImage (spec σ ≫ p) = pointImage p :=
      (Scheme.Hom.comp_apply (spec σ) p _).trans (congrArg p Spec_closedPoint)
    refine ⟨hPoint4, fun f z' => ?_⟩
    have : IsLocalHom (Scheme.stalkClosedPointTo p ≫ CommRingCat.ofHom σ).hom :=
      CommRingCat.isLocalHom_comp _ _
    have heq : spec σ ≫ p =
        Spec.map (Scheme.stalkClosedPointTo p ≫ CommRingCat.ofHom σ) ≫
          X.fromSpecStalk (pointImage p) := by
      rw [Spec.map_comp, Category.assoc, Scheme.Spec_stalkClosedPointTo_fromSpecStalk]
    rw [hasValueAt_iff_exists_stalk_lift (spec σ ≫ p) (pointImage p)
      (Scheme.stalkClosedPointTo p ≫ CommRingCat.ofHom σ) hPoint4
      (fun U hU => (germ_comp_stalkClosedPointTo_congr _ _ heq U hU (heq ▸ hU)).trans
        (Scheme.germ_stalkClosedPointTo_Spec_fromSpecStalk _ U _))]
    simp only [hVal2]
    constructor
    · rintro ⟨a, rfl, rfl⟩
      exact ⟨_, ⟨a, rfl, rfl⟩, rfl⟩
    · rintro ⟨_, ⟨a, rfl, rfl⟩, rfl⟩
      exact ⟨a, rfl, rfl⟩

end PointEvaluationProperties


theorem point_evaluation_of_local_ring_properties : PointEvaluationOfLocalRingProperties := by
  exact fun _ _ => PointEvaluationProperties.point_evaluation_properties

end ArithmeticCore.SmoothCurveData.WeightedCopyFamily
