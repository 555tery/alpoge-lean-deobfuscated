/- Reading edition
Proves integrality and genericity from a model chart cover and identifies each stalk with
a chart localization compatibly with its embedding into the field.
-/

import P.Hyperbolicity.M.ModelChartCoversAndStalkEvaluation
import P.Hyperbolicity.M.ModelSchemeRealization

noncomputable section

open CategoryTheory AlgebraicGeometry ArithmeticCore.V.SchemeSetting2

namespace ArithmeticCore.Hyperbolic2.Log2.LocalMonomialGenerators

variable {k K : Type} [Field k] [Field K] [Algebra k K]

theorem field_point_specializes_to_prime (A : Subalgebra k K) (q : PrimeSpectrum A) :
    (Spec.map (CommRingCat.ofHom A.val.toRingHom)).base (specClosedPoint K) ⤳ q := by
  refine (PrimeSpectrum.le_iff_specializes (R := A) _ q).mp ?_
  intro a ha
  have ha' : A.val.toRingHom a ∈ IsLocalRing.maximalIdeal K := ha
  rw [IsLocalRing.mem_maximalIdeal, mem_nonunits_iff, isUnit_iff_ne_zero, not_not] at ha'
  have : a = 0 := Subtype.ext ha'
  rw [this]
  exact q.asIdeal.zero_mem

theorem isGenericFieldPoint_subalgebra (A : Subalgebra k K) :
    IsGenericFieldPoint (Spec.map (CommRingCat.ofHom A.val.toRingHom)) :=
  fun q => field_point_specializes_to_prime A q

theorem stalkSpecializes_injective {X : Scheme.{0}} [IsIntegral X] {x y : X} (h : y ⤳ x) :
    Function.Injective (X.presheaf.stalkSpecializes h).hom := by
  rw [injective_iff_map_eq_zero]
  intro s hs
  obtain ⟨U, hxU, a, rfl⟩ := X.presheaf.exists_germ_eq s
  rw [← CommRingCat.comp_apply, TopCat.Presheaf.germ_stalkSpecializes] at hs
  have ha : a = 0 :=
    germ_injective_of_isIntegral X y (h.mem_open U.isOpen hxU) (by rw [hs, map_zero])
  rw [ha, map_zero]

theorem generic_field_point_closure {X : Scheme.{0}} {η : Spec (CommRingCat.of K) ⟶ X}
    (hη : IsGenericFieldPoint η) : closure {η.base (specClosedPoint K)} = (Set.univ : Set X) :=
  Set.eq_univ_of_forall fun x => specializes_iff_mem_closure.mp (hη x)

theorem fieldLocalizationToField_algebraMap (y : K) :
    fieldLocalizationToField (algebraMap K (Localization.AtPrime (specClosedPoint K).asIdeal) y) = y :=
  IsLocalization.lift_eq _ _

theorem localizationToField_stalkIso (A : Subalgebra k K) (q : PrimeSpectrum A)
    (s : (Spec (CommRingCat.of A)).presheaf.stalk q) :
    localizationToField A q ((Spec.stalkIso (CommRingCat.of A) q).hom s) =
      stalkToField (Spec.map (CommRingCat.ofHom A.val.toRingHom)) (isGenericFieldPoint_subalgebra A) q s := by
  suffices H : localizationToField A q = (stalkToField (Spec.map (CommRingCat.ofHom A.val.toRingHom))
      (isGenericFieldPoint_subalgebra A) q).comp (Spec.stalkIso (CommRingCat.of A) q).inv.hom by
    rw [H, RingHom.comp_apply, ← CommRingCat.comp_apply, Iso.hom_inv_id, CommRingCat.id_apply]
  refine IsLocalization.ringHom_ext q.asIdeal.primeCompl (RingHom.ext fun a => ?_)
  rw [RingHom.comp_apply, localizationToField_algebraMap, RingHom.comp_apply, RingHom.comp_apply]
  set φ := CommRingCat.ofHom A.val.toRingHom
  set u := (Scheme.ΓSpecIso (CommRingCat.of A)).inv.hom a
  have h1 : (Spec.stalkIso (CommRingCat.of A) q).inv.hom (algebraMap A _ a) =
      ((Spec (CommRingCat.of A)).presheaf.germ ⊤ q trivial).hom u :=
    congrArg (fun g => g.hom a) (Spec.algebraMap_stalkIso_inv (R := CommRingCat.of A) (x := q))
  have h2 : ((Spec (CommRingCat.of A)).presheaf.stalkSpecializes (isGenericFieldPoint_subalgebra A q)).hom
      (((Spec (CommRingCat.of A)).presheaf.germ ⊤ q trivial).hom u) =
      ((Spec (CommRingCat.of A)).presheaf.germ ⊤ ((Spec.map φ).base (specClosedPoint K)) trivial).hom u :=
    congrArg (fun g => g.hom u)
      (TopCat.Presheaf.germ_stalkSpecializes (Spec (CommRingCat.of A)).presheaf (U := ⊤)
        (show q ∈ (⊤ : (Spec (CommRingCat.of A)).Opens) from trivial) (isGenericFieldPoint_subalgebra A q))
  have h3 := Scheme.localRingHom_comp_stalkIso_apply φ (specClosedPoint K)
    (((Spec (CommRingCat.of A)).presheaf.germ ⊤ ((Spec.map φ).base (specClosedPoint K)) trivial).hom u)
  have h4 : (Spec.stalkIso (CommRingCat.of A) (PrimeSpectrum.comap φ.hom (specClosedPoint K))).hom
      (((Spec (CommRingCat.of A)).presheaf.germ ⊤ ((Spec.map φ).base (specClosedPoint K)) trivial).hom u) =
      algebraMap A _ ((Scheme.ΓSpecIso (CommRingCat.of A)).hom.hom u) :=
    congrArg (fun g => g.hom u) (Spec.germ_stalkMapIso_hom (R := CommRingCat.of A)
      (x := PrimeSpectrum.comap φ.hom (specClosedPoint K)))
  have h5 : (Scheme.ΓSpecIso (CommRingCat.of A)).hom.hom u = a :=
    congrArg (fun g => g.hom a) (Scheme.ΓSpecIso (CommRingCat.of A)).inv_hom_id
  change (a : K) = fieldLocalizationToField ((Spec.stalkIso (CommRingCat.of K) (specClosedPoint K)).hom.hom
    (((Spec.map φ).stalkMap (specClosedPoint K)).hom
      (((Spec (CommRingCat.of A)).presheaf.stalkSpecializes (isGenericFieldPoint_subalgebra A q)).hom
        ((Spec.stalkIso (CommRingCat.of A) q).inv.hom (algebraMap A _ a)))))
  erw [h1, h2, ← h3, Iso.inv_hom_id_apply, h4, h5, Localization.localRingHom_to_map]
  exact (fieldLocalizationToField_algebraMap _).symm

theorem generic_of_model_chart_cover {Y : ImportedModel k K} {X : Scheme.{0}} {f : X ⟶ Spec (CommRingCat.of k)}
    {η : Spec (CommRingCat.of K) ⟶ X} {ι : ∀ b, Spec (CommRingCat.of (Y.chart2 b)) ⟶ X}
    (hι : IsModelChartCover Y f η ι) : IsGenericFieldPoint η := by
  obtain ⟨hb, hcov, -⟩ := hι
  intro x
  obtain ⟨b, q, rfl⟩ := hcov x
  rw [← (hb b).2.2, Scheme.Hom.comp_apply]
  exact (ι b).base.hom.map_specializes (field_point_specializes_to_prime (Y.chart2 b) q)

theorem isIntegral_of_model_chart_cover {Y : ImportedModel k K} {X : Scheme.{0}}
    {f : X ⟶ Spec (CommRingCat.of k)} {η : Spec (CommRingCat.of K) ⟶ X}
    {ι : ∀ b, Spec (CommRingCat.of (Y.chart2 b)) ⟶ X} (hι : IsModelChartCover Y f η ι) : IsIntegral X := by
  have hgen := generic_of_model_chart_cover hι
  obtain ⟨-, -, hSpec, -⟩ := ModelScheme.realizesModelCharts_finiteType_reduced (Y := Y) (f := f) ⟨ι, η, hι⟩
  have : IrreducibleSpace X := by
    rw [irreducibleSpace_def, Set.top_eq_univ, ← generic_field_point_closure hgen]
    exact isIrreducible_singleton.closure
  exact isIntegral_of_irreducibleSpace_of_isReduced X

theorem stalkToField_injective2 {X : Scheme.{0}} [IsIntegral X] (η : Spec (CommRingCat.of K) ⟶ X)
    (hη : IsGenericFieldPoint η) (x : X) : Function.Injective (stalkToField η hη x) := by
  have hStalkField : IsField (X.presheaf.stalk (η.base (specClosedPoint K))) :=
    isField_stalk_of_closure_mem_irreducibleComponents X _ (by
      simp [generic_field_point_closure hη, irreducibleComponents_eq_singleton])
  let _ := hStalkField.toField
  have h1 : Function.Injective
      (fieldLocalizationToField.comp (η.stalkMap (specClosedPoint K) ≫ (Spec.stalkIso _ _).hom).hom) :=
    RingHom.injective _
  exact h1.comp (stalkSpecializes_injective (hη x))

theorem stalkToField_stalkMap {X X' : Scheme.{0}} (π : X' ⟶ X) {η : Spec (CommRingCat.of K) ⟶ X}
    {η' : Spec (CommRingCat.of K) ⟶ X'} (hη : IsGenericFieldPoint η) (hGeneric5 : IsGenericFieldPoint η') (h : η' ≫ π = η)
    (x' : X') (r : X.presheaf.stalk (π.base x')) :
    stalkToField η' hGeneric5 x' ((π.stalkMap x').hom r) = stalkToField η hη (π.base x') r := by
  subst h
  have key : X.presheaf.stalkSpecializes (hη (π.base x')) ≫ (η' ≫ π).stalkMap (specClosedPoint K) =
      π.stalkMap x' ≫ X'.presheaf.stalkSpecializes (hGeneric5 x') ≫ η'.stalkMap (specClosedPoint K) := by
    rw [Scheme.Hom.stalkMap_comp, ← Category.assoc]
    exact (congrArg (· ≫ η'.stalkMap (specClosedPoint K))
      (Scheme.Hom.stalkSpecializes_stalkMap π _ _ (hGeneric5 x'))).trans (Category.assoc _ _ _)
  change fieldLocalizationToField ((π.stalkMap x' ≫ X'.presheaf.stalkSpecializes (hGeneric5 x') ≫
      η'.stalkMap (specClosedPoint K) ≫ (Spec.stalkIso _ _).hom).hom r) =
    fieldLocalizationToField ((X.presheaf.stalkSpecializes (hη (π.base x')) ≫ (η' ≫ π).stalkMap (specClosedPoint K) ≫
      (Spec.stalkIso _ _).hom).hom r)
  rw [← Category.assoc (X.presheaf.stalkSpecializes _), key]
  simp only [Category.assoc]

theorem exists_stalk_equiv_chart_localization {Y : ImportedModel k K} {X : Scheme.{0}} {f : X ⟶ Spec (CommRingCat.of k)}
    {η : Spec (CommRingCat.of K) ⟶ X} {ι : ∀ b, Spec (CommRingCat.of (Y.chart2 b)) ⟶ X}
    (hι : IsModelChartCover Y f η ι) (hη : IsGenericFieldPoint η) (b : Fin (Y.M + 1)) (q : PrimeSpectrum (Y.chart2 b))
    (x : X) (hx : (ι b).base q = x) : ∃ e : X.presheaf.stalk x ≃+* Localization.AtPrime q.asIdeal,
      ∀ r, localizationToField (Y.chart2 b) q (e r) = stalkToField η hη x r := by
  subst hx
  obtain ⟨hb, -, -⟩ := hι
  have := (hb b).1
  have : IsIso ((ι b).stalkMap q) :=
    (fun y => (inferInstance : IsIso ((ι b).stalkMap y))) q
  refine ⟨(asIso ((ι b).stalkMap q) ≪≫
    Spec.stalkIso (CommRingCat.of (Y.chart2 b)) q).commRingCatIsoToRingEquiv, fun r => ?_⟩
  rw [← stalkToField_stalkMap (ι b) hη (isGenericFieldPoint_subalgebra (Y.chart2 b)) (hb b).2.2 q r]
  exact localizationToField_stalkIso (Y.chart2 b) q _

end ArithmeticCore.Hyperbolic2.Log2.LocalMonomialGenerators
