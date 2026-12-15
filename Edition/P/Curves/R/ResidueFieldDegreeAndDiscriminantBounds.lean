/- Reading edition
Relates curve points to residue field extensions, constructs finite formally unramified
orders under local hypotheses, and bounds degrees and discriminants of containing number
fields.
-/

import P.Curves.P.PlaneModelBaseChangeAndResidueHeights
import P.GeometricBounds.R.ReducedQuotientGaloisSplitting
import P.GeometricBounds.U.UnramifiedQuotientPointSeparation
import P.GeometricBounds.U.UnramifiednessFromSeparatedPoints
import P.GeometricBounds.M.MainConclusionsAssembly

noncomputable section
namespace ArithmeticCore.SmoothCurveData.MainAssembly.MarkedModelsOfPlanePointHeight
open CategoryTheory Limits AlgebraicGeometry Module NumberField CommRingCat

theorem exists_lift_of_mem_closed_immersion {Ω : Type} [Field Ω] {Z Y : Scheme.{0}} (z : Z ⟶ Y) [IsClosedImmersion z] (q : Spec (.of Ω) ⟶ Y)
    (h : q default ∈ Set.range z) : ∃ r, r ≫ z = q := by
  have : Surjective (pullback.snd z q) := ⟨fun x => (Scheme.Pullback.range_snd z q).ge (Subsingleton.elim default x ▸ h)⟩
  have := isIso_of_isClosedImmersion_of_surjective (pullback.snd z q)
  exact ⟨inv (pullback.snd z q) ≫ pullback.fst z q, by simp [pullback.condition]⟩

theorem surjective_to_field {Y : Scheme.{0}} {c : Y} {R : Type} [Field R] (i : R →+* Y.residueField c) (Q : Spec (.of R) ⟶ Y)
    (h : Spec.map (ofHom i) ≫ Q = Y.fromSpecResidueField c) : Function.Surjective i := by
  obtain ⟨⟨x, φ⟩, rfl⟩ := (Scheme.SpecToEquivOfField R Y).symm.surjective Q
  obtain rfl : x = c := (Y.fromSpecResidueField_apply x _).symm.trans
    ((congrArg (· default) h).trans (Y.fromSpecResidueField_apply c _))
  change _ ≫ Spec.map φ ≫ Y.fromSpecResidueField x = _ at h
  rw [← Category.assoc, cancel_mono_id, ← Spec.map_comp, ← Spec.map_id] at h
  exact fun f => ⟨φ f, ConcreteCategory.congr_hom (Spec.map_injective h) f⟩

variable {F κ : Type} [Field F] [Field κ] [Algebra F κ] {C : SmoothCurveData F}

theorem exists_base_to_stalk_compatible (h : WeightedCopyFamily.CurvePointEvaluationProperties) (c : C.X) : ∃ j : F →+* C.X.presheaf.stalk c,
    (∀ a, algebraMap _ C.field (j a) = algebraMap F C.field a) ∧ C.X.fromSpecStalk c ≫ C.hom = Spec.map (ofHom j) := by
  obtain ⟨j, e⟩ := Spec.map_surjective (C.X.fromSpecStalk c ≫ C.hom)
  have : Spec.map (j ≫ C.X.presheaf.stalkSpecializes (genericPoint_specializes c)) = _ := Eq.trans (by
    rw [Spec.map_comp, e, Scheme.SpecMap_stalkSpecializes_fromSpecStalk_assoc]
    rfl) (h F C).1
  exact ⟨j.hom, ConcreteCategory.congr_hom (Spec.map_injective this), e.symm⟩

variable {q : Spec (.of κ) ⟶ C.X} (base : q ≫ C.hom = Spec.map (ofHom (algebraMap F κ))) [FiniteDimensional F κ]
include base

theorem order (min : ∀ (R : IntermediateField F κ) Q, Spec.map (ofHom (algebraMap R κ)) ≫ Q = q → R = ⊤) {T : Set C.X}
    (m : q default ∈ T) {O : ValuationSubring F} (h : C.HasEtaleReduction2 T O) : ∃ B : Subalgebra O.toSubring κ,
      Submodule.span F (B : Set κ) = ⊤ ∧ Module.Finite O.toSubring B ∧ Algebra.FormallyUnramified O.toSubring B := by
  obtain ⟨Y, Z, t, i, z, -, _, pb, _, _, rfl⟩ := h
  obtain ⟨r, hr⟩ := exists_lift_of_mem_closed_immersion z (q ≫ i) m
  have : LocallyQuasiFinite (z ≫ t) := ⟨fun {U} hU {V} hV e => by
    have := (z ≫ t).finiteType_appLE hU hV e
    have := (z ≫ t).formallyUnramified_appLE hU hV e
    algebraize [((z ≫ t).appLE U V e).hom]
    exact inferInstanceAs (Algebra.QuasiFinite _ _)⟩
  have : IsFinite (z ≫ t) := .of_isProper_of_locallyQuasiFinite _
  have := isAffine_of_isAffineHom (z ≫ t)
  obtain ⟨φ, hφ⟩ := Spec.map_surjective (Z.isoSpec.inv ≫ z ≫ t)
  obtain ⟨ψ, hψ⟩ := Spec.map_surjective (r ≫ Z.isoSpec.hom)
  have e : φ ≫ ψ = ofHom O.subtype ≫ ofHom (algebraMap F κ) := Spec.map_injective (by
    rw [Spec.map_comp, Spec.map_comp, hφ, hψ, ← base, Category.assoc, Iso.hom_inv_id_assoc, reassoc_of% hr, pb.w,
      Category.assoc])
  let : Algebra O.toSubring Γ(Z, ⊤) := φ.hom.toAlgebra
  have : Module.Finite O.toSubring Γ(Z, ⊤) := (IsFinite.SpecMap_iff φ).1 (hφ ▸ inferInstance)
  have : Algebra.FormallyUnramified O.toSubring Γ(Z, ⊤) :=
    (HasRingHomProperty.Spec_iff (P := @FormallyUnramified) (φ := φ)).1 (hφ ▸ inferInstance)
  let f : Γ(Z, ⊤) →ₐ[O.toSubring] κ := ⟨ψ.hom, ConcreteCategory.congr_hom e⟩
  refine ⟨f.range, ?_, .of_surjective f.rangeRestrict.toLinearMap f.rangeRestrict_surjective,
    .of_surjective _ f.rangeRestrict_surjective⟩
  let R := IntermediateField.adjoin F (f.range : Set κ)
  let g : Γ(Z, ⊤) ⟶ .of R := ofHom (ψ.hom.codRestrict R fun b => IntermediateField.subset_adjoin _ _ ⟨b, rfl⟩)
  have := min R (pb.lift (Spec.map g ≫ Z.isoSpec.inv ≫ z) (Spec.map (ofHom (algebraMap F R))) (by
    rw [Category.assoc, Category.assoc, ← hφ, ← Spec.map_comp, ← Spec.map_comp]
    congr 1
    ext a
    exact ConcreteCategory.congr_hom e a)) (pb.hom_ext (by
      rw [Category.assoc, pb.lift_fst, ← Spec.map_comp_assoc, show g ≫ ofHom (algebraMap R κ) = ψ from rfl, hψ,
        Category.assoc, Iso.hom_inv_id_assoc, hr]) (by rw [Category.assoc, pb.lift_snd, base, ← Spec.map_comp]; rfl))
  have top : Algebra.adjoin F (f.range : Set κ) = ⊤ := by
    rw [← IntermediateField.adjoin_toSubalgebra_of_isAlgebraic fun x _ => .of_finite F x]
    exact congrArg IntermediateField.toSubalgebra this
  rw [← Algebra.top_toSubmodule, ← top, Algebra.adjoin_eq_span]
  exact congrArg (fun S : Submonoid κ => Submodule.span F (S : Set κ)) f.range.toSubmonoid.closure_eq.symm

theorem degree3 [CharZero F] [Mono q] {E : Type} [Field E] [Algebra F E] {D : SmoothCurveData E} {p : D.X ⟶ C.X}
    (pb : IsBaseChange2 p) {n : ℕ} (y : Fin n → D.RationalPoint2) (h : ∀ w, p w = q default → ∃ j, (y j).centre2 = w) :
    finrank F κ ≤ n := by
  let Ω := AlgebraicClosure E
  let l (τ : κ →ₐ[F] Ω) : Spec (.of Ω) ⟶ D.X := pb.lift (Spec.map (ofHom τ.toRingHom) ≫ q)
    (Spec.map (ofHom (algebraMap E Ω))) (by
      rw [Category.assoc, base, ← Spec.map_comp, ← Spec.map_comp]
      congr 1
      ext a
      exact τ.commutes a)
  have l1 (τ) : l τ ≫ p = Spec.map (ofHom τ.toRingHom) ≫ q := pb.lift_fst ..
  have k (τ) : ∃ j, l τ = Spec.map (ofHom (algebraMap E Ω)) ≫ (y j).1 := by
    obtain ⟨j, e⟩ := h (l τ default) ((congrArg (· default) (l1 τ)).trans (congrArg q (Subsingleton.elim _ _)))
    have := isClosedImmersion_of_comp_eq_id _ _ (y j).2
    obtain ⟨r, hr⟩ := exists_lift_of_mem_closed_immersion (y j).1 (l τ) ⟨_, e⟩
    have w : l τ ≫ D.hom = _ := pb.lift_snd ..
    exact ⟨j, by rw [← w, ← hr, Category.assoc r, (y j).2, Category.comp_id]⟩
  choose j hj using k
  rw [← AlgHom.card F κ Ω]
  refine (Fintype.card_le_of_injective j fun τ τ' e => AlgHom.ext (ConcreteCategory.congr_hom (Spec.map_injective
    ((cancel_mono q).1 ((l1 τ).symm.trans (.trans ?_ (l1 τ'))))))).trans_eq (Fintype.card_fin n)
  rw [hj, hj, e]

open MilnorWood2 StepBounds.Divisor2 in
omit base in
theorem field [NumberField F] (ring : FinitePlaceValuationMembership) (S : Finset (IsDedekindDomain.HeightOneSpectrum (𝓞 F)))
    (h : ∀ l ∉ S, ∃ B : Subalgebra (l.valuation F).valuationSubring.toSubring κ, Submodule.span F (B : Set κ) = ⊤ ∧
      Module.Finite (l.valuation F).valuationSubring.toSubring B ∧
        Algebra.FormallyUnramified (l.valuation F).valuationSubring.toSubring B) :
    ∃ (L : Type) (_ : Field L) (_ : NumberField L) (_ : Algebra F L) (_ : κ →ₐ[F] L), finrank F L ≤ (finrank F κ).factorial ∧
      Real.log |(discr L : ℝ)| ≤ finrank F L * (Real.log |(discr F : ℝ)| + ∑ v ∈ S, Real.log (Ideal.absNorm v.asIdeal) +
        finrank ℚ F * Real.log (finrank F L)) := by
  obtain ⟨L, _, _, _, χ, _, deg, inj, transfer_coefficient_sum_vanishing, act⟩ := exists_galois_splitting_factorial F κ ⊥ Ideal.isRadical_bot inferInstance
  have e := (AlgEquiv.quotientBot F κ).toLinearEquiv.finrank_eq
  let T := S.map FinitePlace.equivHeightOneSpectrum.symm.toEmbedding
  have key := ArithmeticModel.discriminant_ramification_bound ArithmeticModel.not_dvd_different_of_not_mem ArithmeticModel.finite_place_facts F L T T.finite_toSet fun w n => by
    obtain ⟨l, rfl⟩ := FinitePlace.equivHeightOneSpectrum.symm.surjective w
    obtain ⟨B, a, _, _⟩ := h l fun m => n (Finset.mem_map_of_mem _ m)
    exact unramified_of_galois_separation F L κ _ χ B _ act fun v m => separation_of_unramified_quotient F L κ _ ⊥ χ v _ B
      (fun x o => (ArithmeticModel.place_over_le_one_iff _ v m x).1.2 ((ring F l x).1 o)) a inferInstance inferInstance inj transfer_coefficient_sum_vanishing
  have sum : primeSum2 (T : Set (FinitePlace F)) = ∑ v ∈ S, Real.log (Ideal.absNorm v.asIdeal) := by
    rw [primeSum2, finsum_mem_coe_finset, Finset.sum_map]
    exact Finset.sum_congr rfl fun l _ => congrArg (fun t : IsDedekindDomain.HeightOneSpectrum (𝓞 F) =>
      Real.log (Ideal.absNorm t.asIdeal)) (FinitePlace.maximalIdeal_mk l)
  rw [sum, ← finrank_mul_finrank ℚ F L, Nat.cast_mul] at key
  exact ⟨L, ‹_›, ‹_›, ‹_›, χ ⟨0, finrank_pos.trans_eq e.symm⟩, e ▸ deg, by
    linarith [(ArithmeticModel.finite_place_facts.1 L (ArithmeticModel.four_point_height_bound L (T : Set (FinitePlace F))) ∅).1]⟩

end ArithmeticCore.SmoothCurveData.MainAssembly.MarkedModelsOfPlanePointHeight
