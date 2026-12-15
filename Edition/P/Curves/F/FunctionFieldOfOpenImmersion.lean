/- Reading edition
Constructs the isomorphism of function fields induced by an open immersion of integral
schemes and proves its compatibility with stalk maps, germs and specializations.
-/

import P.Curves.A.AuxiliaryNonvanishingDependencyAssembly

noncomputable section

namespace ArithmeticCore.SmoothCurveData

open MilnorWood2

namespace open_immersion_function_field_input
open CategoryTheory AlgebraicGeometry

variable {X Y : Scheme.{0}} (f : X ⟶ Y) [IsOpenImmersion f] [IsIntegral X] [IsIntegral Y]

def functionFieldIso : Y.functionField ≅ X.functionField :=
  (Y.presheaf.stalkCongr (.of_eq (genericPoint_eq_of_isOpenImmersion f))).symm ≪≫
    asIso (f.stalkMap (genericPoint X))

theorem stalkSpecializes_comp_iso (y : X) :
    Y.presheaf.stalkSpecializes ((genericPoint_spec Y).specializes trivial) ≫ (functionFieldIso f).hom =
      f.stalkMap y ≫ X.presheaf.stalkSpecializes ((genericPoint_spec X).specializes trivial) := by
  rw [← Scheme.Hom.stalkSpecializes_stalkMap]
  simp only [functionFieldIso, Iso.trans_hom, Iso.symm_hom, TopCat.Presheaf.stalkCongr_inv, asIso_hom]
  exact TopCat.Presheaf.stalkSpecializes_comp_assoc ..

theorem iso_algebraMap_stalk (y : X) (s : Y.presheaf.stalk (f y)) :
    (functionFieldIso f).hom (algebraMap (Y.presheaf.stalk (f y)) Y.functionField s) =
      algebraMap (X.presheaf.stalk y) X.functionField (f.stalkMap y s) :=
  DFunLike.congr_fun (CommRingCat.hom_ext_iff.mp (stalkSpecializes_comp_iso f y)) s

theorem germ_top_comp_iso :
    Y.presheaf.germ ⊤ (genericPoint Y) trivial ≫ (functionFieldIso f).hom =
      f.appTop ≫ X.presheaf.germ ⊤ (genericPoint X) trivial := by
  simp only [functionFieldIso, Iso.trans_hom, Iso.symm_hom, TopCat.Presheaf.stalkCongr_inv, asIso_hom]
  erw [TopCat.Presheaf.germ_stalkSpecializes_assoc, Scheme.Hom.germ_stalkMap]
  rfl

end open_immersion_function_field_input

theorem open_immersion_function_field_input : NormalizedChartAuxiliaryInput := by
  intro hb F _ C O _ 𝒳 t i hs hp
  obtain ⟨hi, hX, -⟩ := hb.hChartInput2 F C O 𝒳 t i hs hp
  have := hX
  have := hi
  refine ⟨hX, (open_immersion_function_field_input.functionFieldIso i).commRingCatIsoToRingEquiv, ?_, ?_⟩
  · intro a
    have h1 := DFunLike.congr_fun (CommRingCat.hom_ext_iff.mp (open_immersion_function_field_input.germ_top_comp_iso i))
      (t.appTop ((AlgebraicGeometry.Scheme.ΓSpecIso (.of O)).inv a))
    have e1 := DFunLike.congr_fun
      (CommRingCat.hom_ext_iff.mp (congrArg AlgebraicGeometry.Scheme.Hom.appTop hp.w))
      ((AlgebraicGeometry.Scheme.ΓSpecIso (.of O)).inv a)
    have e2 := DFunLike.congr_fun (CommRingCat.hom_ext_iff.mp
      (AlgebraicGeometry.Scheme.ΓSpecIso_inv_naturality (CommRingCat.ofHom O.subtype))) a
    simp only [CommRingCat.hom_comp, RingHom.comp_apply,
      CommRingCat.hom_ofHom] at h1 e1 e2
    have h2 : i.appTop (t.appTop ((AlgebraicGeometry.Scheme.ΓSpecIso (.of O)).inv a)) =
        C.hom.appTop ((AlgebraicGeometry.Scheme.ΓSpecIso (.of F)).inv (a : F)) := by
      exact e1.trans
        (congrArg (fun z => (AlgebraicGeometry.Scheme.Hom.appTop C.hom).hom z) e2.symm)
    show (open_immersion_function_field_input.functionFieldIso i).hom (constants2 t a) = constants2 C.hom (a : F)
    simp only [constants2, CommRingCat.hom_comp, RingHom.comp_apply]
    rw [h1, h2]
  · intro y
    ext g
    simp only [localRing2, Set.mem_image, SetLike.mem_coe, RingHom.mem_range]
    constructor
    · rintro ⟨_, ⟨s, rfl⟩, rfl⟩
      exact ⟨i.stalkMap y s, (open_immersion_function_field_input.iso_algebraMap_stalk i y s).symm⟩
    · rintro ⟨s, rfl⟩
      obtain ⟨s', rfl⟩ :=
        (CategoryTheory.asIso (i.stalkMap y)).commRingCatIsoToRingEquiv.surjective s
      exact ⟨_, ⟨s', rfl⟩, open_immersion_function_field_input.iso_algebraMap_stalk i y s'⟩

end ArithmeticCore.SmoothCurveData
