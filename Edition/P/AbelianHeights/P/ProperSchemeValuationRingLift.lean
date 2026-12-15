/- Reading edition
Constructs the commutative square associated with a field-valued point and applies the
valuative criterion of properness to extend it over the valuation ring.
-/

import P.AbelianHeights.T.TorsionFinitenessReductions

noncomputable section

namespace ArithmeticCore.AbelianHeights2.ArtinSchreier

open CategoryTheory AlgebraicGeometry Limits MonObj Function NumberField Neron2

namespace valuation_lift_of_proper

theorem valuation_square_of_field_point {k O K : Type} [CommRing k] [CommRing O] [Field K] [Algebra k O] [Algebra k K]
    [Algebra O K] [IsScalarTower k O K] (X : Over (Spec (.of k))) (Q : Spec (.of K) ⟶ X.left)
    (hQ : Q ≫ X.hom = (spec k K).hom) :
    CommSq Q (Spec.map (CommRingCat.ofHom (algebraMap O K))) X.hom (spec k O).hom := by
  refine ⟨?_⟩
  rw [hQ]
  simp only [spec, Over.mk_hom, ← Spec.map_comp, ← CommRingCat.ofHom_comp,
    ← IsScalarTower.algebraMap_eq]

end valuation_lift_of_proper

theorem valuation_lift_of_proper : Lift := by
  intro k O K _ _ _ _ _ _ _ _ _ _ X hX
  have hV : ValuativeCriterion X.hom := by
    rw [IsProper.eq_valuativeCriterion] at hX
    exact hX.1.1.1
  have hl : (specMap2 (IsScalarTower.toAlgHom k O K)).left =
      Spec.map (CommRingCat.ofHom (algebraMap O K)) := rfl
  constructor
  · intro P₁ P₂ h
    let S : ValuativeCommSq X.hom :=
      { R := O, K := K, i₁ := (specMap2 (IsScalarTower.toAlgHom k O K) ≫ P₁).left,
        i₂ := (spec k O).hom, commSq := valuation_lift_of_proper.valuation_square_of_field_point X _ (Over.w _) }
    have := hV.uniqueness S
    let L₁ : S.commSq.LiftStruct :=
      { l := P₁.left, fac_left := by simp [S, Over.comp_left, hl], fac_right := Over.w P₁ }
    let L₂ : S.commSq.LiftStruct :=
      { l := P₂.left, fac_left := by simp [S, h, Over.comp_left, hl], fac_right := Over.w P₂ }
    have e := congrArg CommSq.LiftStruct.l (Subsingleton.elim L₁ L₂)
    exact Over.OverMorphism.ext e
  · intro Q
    let S : ValuativeCommSq X.hom :=
      { R := O, K := K, i₁ := Q.left, i₂ := (spec k O).hom,
        commSq := valuation_lift_of_proper.valuation_square_of_field_point X _ (Over.w _) }
    obtain ⟨L⟩ := (hV.existence S).exists_lift
    refine ⟨Over.homMk L.l L.fac_right, ?_⟩
    ext1
    simp only [Over.comp_left, Over.homMk_left, hl]
    exact L.fac_left

end ArithmeticCore.AbelianHeights2.ArtinSchreier
