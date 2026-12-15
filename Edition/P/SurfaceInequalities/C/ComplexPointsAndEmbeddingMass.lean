/- Reading edition
Relates complex points of a curve to field embeddings of its function field, showing
points with transcendental coordinate value are generic, so the point-counting mass equals
a scaled embedding-integral norm.
-/

import P.SurfaceInequalities.A.ArithmeticCurveInputPropositions

noncomputable section

namespace ArithmeticCore.BogomolovMiyaokaYauTheory.SchemeSetting2



namespace CurvePointMass

open CategoryTheory AlgebraicGeometry MeasureTheory Polynomial IntermediateField SmoothCurveData

variable {F : Type} [Field F] (C : SmoothCurveData F)

def baseToStalk2 (x : C.X) : F →+* C.X.presheaf.stalk x :=
  ((Scheme.ΓSpecIso (.of F)).inv ≫ C.hom.appTop ≫ C.X.presheaf.germ ⊤ x trivial).hom

lemma algebraMap_constantLift (x : C.X) (c : F) :
    algebraMap (C.X.presheaf.stalk x) C.field (baseToStalk2 C x c) =
      algebraMap F C.field c := by
  have h : ((Scheme.ΓSpecIso (.of F)).inv ≫ C.hom.appTop ≫ C.X.presheaf.germ ⊤ x trivial) ≫
      C.X.presheaf.stalkSpecializes ((genericPoint_spec C.X).specializes trivial) =
      (Scheme.ΓSpecIso (.of F)).inv ≫ C.hom.appTop ≫
        C.X.presheaf.germ ⊤ (genericPoint C.X) trivial := by
    simp only [Category.assoc]
    congr 2
    exact TopCat.Presheaf.germ_stalkSpecializes _ _ _
  exact congrArg (fun f => f.hom c) h

lemma algebraMap_generic_stalk_eq2 (a : C.X.presheaf.stalk (genericPoint C.X)) :
    @algebraMap _ C.field _ _ (stalkFunctionFieldAlgebra C.X (genericPoint C.X)) a = a := by
  change (C.X.presheaf.stalkSpecializes _).hom a = a
  rw [TopCat.Presheaf.stalkSpecializes_refl]
  rfl

lemma appTop_comp_complex_point (x : C.X) (φ : C.X.presheaf.stalk x ⟶ CommRingCat.of ℂ) :
    ((Spec.map φ ≫ C.X.fromSpecStalk x) ≫ C.hom).appTop =
      C.hom.appTop ≫ C.X.presheaf.germ ⊤ x trivial ≫ φ ≫ (Scheme.ΓSpecIso _).inv := by
  rw [Scheme.Hom.comp_appTop, Scheme.Hom.comp_appTop, Scheme.fromSpecStalk_appTop]
  have : (Spec (C.X.presheaf.stalk x)).presheaf.map (homOfLE (le_top (a := ⊤))).op = 𝟙 _ := by
    rw [← (Spec (C.X.presheaf.stalk x)).presheaf.map_id]; rfl
  simp only [Category.assoc]
  rw [Scheme.ΓSpecIso_inv_naturality, this, Category.id_comp]

lemma spec_stalk_over_iff_comp_base_eq (σ : F →+* ℂ) (x : C.X)
    (φ : C.X.presheaf.stalk x ⟶ CommRingCat.of ℂ) :
    (Spec.map φ ≫ C.X.fromSpecStalk x) ≫ C.hom = Spec.map (CommRingCat.ofHom σ) ↔
      φ.hom.comp (baseToStalk2 C x) = σ := by
  have hRatioLe5 : (Spec.map (CommRingCat.ofHom σ)).appTop =
      (Scheme.ΓSpecIso _).hom ≫ CommRingCat.ofHom σ ≫ (Scheme.ΓSpecIso _).inv := by
    rw [← Category.assoc, ← Scheme.ΓSpecIso_naturality, Category.assoc, Iso.hom_inv_id,
      Category.comp_id]
  constructor
  · intro h
    have h2 := congrArg (fun f => f.appTop) h
    simp only [appTop_comp_complex_point, hRatioLe5] at h2
    ext c
    have h3 := congrArg (fun f => ((Scheme.ΓSpecIso (.of F)).inv ≫ f ≫
      (Scheme.ΓSpecIso (.of ℂ)).hom).hom c) h2
    simpa [baseToStalk2] using h3
  · intro h
    apply ext_of_isAffine
    rw [appTop_comp_complex_point, hRatioLe5]
    rw [← h]
    have e : CommRingCat.ofHom (φ.hom.comp (baseToStalk2 C x)) =
        (Scheme.ΓSpecIso (.of F)).inv ≫
        C.hom.appTop ≫ C.X.presheaf.germ ⊤ x trivial ≫ φ := by
      ext c; rfl
    rw [e]
    simp only [Category.assoc, Iso.hom_inv_id_assoc]

lemma eq_generic_of_transcendental_value (g : CurveFoundationInputs) [NumberField F] (σ : F →+* ℂ) (x : C.X)
    (φ : C.X.presheaf.stalk x ⟶ CommRingCat.of ℂ) [IsLocalHom φ.hom]
    (hσ : φ.hom.comp (baseToStalk2 C x) = σ) (t : C.field) (T : ℂ)
    (hT : ∀ p : F[X], p.eval₂ σ T = 0 → p = 0)
    (a : C.X.presheaf.stalk x) (ha : algebraMap _ C.field a = t) (hPhiEq20 : φ a = T) :
    x = genericPoint C.X := by
  have hunit : ∀ p : F[X], p ≠ 0 → IsUnit (p.eval₂ (baseToStalk2 C x) a) := by
    intro p hp
    apply isUnit_of_map_unit φ.hom
    rw [Polynomial.hom_eval₂, hσ, hPhiEq20]
    exact IsUnit.mk0 _ (fun h => hp (hT p h))
  have hRealization : ∀ p : F[X], algebraMap _ C.field (p.eval₂ (baseToStalk2 C x) a) = aeval t p := by
    intro p
    rw [Polynomial.hom_eval₂, ha, aeval_def]
    congr 1
    ext c
    exact algebraMap_constantLift C x c
  have hStepError : Transcendental F t := by
    rintro ⟨p, hp, hStalkEq4⟩
    have h1 := (hunit p hp).map (algebraMap (C.X.presheaf.stalk x) C.field)
    rw [hRealization, hStalkEq4] at h1
    exact not_isUnit_zero h1
  obtain ⟨hBase4, e, he⟩ := g.baseData13 F C
  have hfin : FiniteDimensional F⟮t⟯ C.field := (g.separable2 F C.field hBase4).1 t hStepError
  have hmem : ∀ y : C.field, (∃ b : C.X.presheaf.stalk x, algebraMap _ C.field b = y) →
      y ∈ (e x).1 := by
    intro y hy
    rw [← ValuationSubring.mem_toSubring, (he x).1]
    exact hy
  have hsub : ∀ y ∈ F⟮t⟯, y ∈ (e x).1 := by
    intro y hy
    obtain ⟨r, s, rfl⟩ := (IntermediateField.mem_adjoin_simple_iff F y).1 hy
    by_cases hs : s = 0
    · simp [hs]
    · obtain ⟨u, hu⟩ := hunit s hs
      apply hmem
      refine ⟨r.eval₂ (baseToStalk2 C x) a * ↑u⁻¹, ?_⟩
      rw [map_mul, hRealization, div_eq_mul_inv, map_units_inv, hu, hRealization]
  have htop : (e x).1 = ⊤ := by
    ext y
    simp only [ValuationSubring.mem_top, iff_true]
    have hint : IsIntegral F⟮t⟯ y := IsIntegral.of_finite F⟮t⟯ y
    let ψ : F⟮t⟯ →+* (e x).1 :=
      (algebraMap F⟮t⟯ C.field).codRestrict (e x).1 (fun z => hsub z z.2)
    have hW : IsIntegral (e x).1 y := by
      obtain ⟨p, hpPow, hp⟩ := hint
      refine ⟨p.map ψ, hpPow.map ψ, ?_⟩
      rw [eval₂_map]
      exact hp
    obtain ⟨w, hw⟩ := IsIntegrallyClosed.isIntegral_iff.mp hW
    rw [← hw]
    exact w.2
  have hWeightSpan : (e (genericPoint C.X)).1 = ⊤ := by
    by_contra h
    exact ((he _).2 h).2 rfl
  exact e.injective (Subtype.ext (htop.trans hWeightSpan.symm))

lemma isLocalHom_of_field3 (K : Type) [Field K] (χ : K →+* ℂ) : IsLocalHom χ :=
  ⟨fun a h => isUnit_iff_ne_zero.2 (fun h0 => by simp [h0] at h)⟩

lemma hasValue_generic_point
    (χ : C.X.presheaf.stalk (genericPoint C.X) ⟶ CommRingCat.of ℂ)
    [IsLocalHom χ.hom] (f : C.field) :
    HasComplexValue (Spec.map χ ≫ C.X.fromSpecStalk (genericPoint C.X)) f (χ f) := by
  obtain ⟨U, hU, u, hu⟩ := C.X.presheaf.exists_germ_eq f
  have hStalkEq4 := congrArg Sigma.fst ((SpecToEquivOfLocalRing C.X (CommRingCat.of ℂ)).apply_symm_apply
    ⟨genericPoint C.X, χ, inferInstance⟩)
  refine ⟨C.X.presheaf.germ U _ ?_ u, ?_, ?_⟩
  · convert hU using 1
    exact hStalkEq4
  · change (C.X.presheaf.germ U _ _ ≫ C.X.presheaf.stalkSpecializes _).hom u = f
    rw [TopCat.Presheaf.germ_stalkSpecializes]
    exact hu
  · rw [← CommRingCat.comp_apply, Scheme.germ_stalkClosedPointTo_Spec_fromSpecStalk,
      CommRingCat.comp_apply, hu]

lemma exists_generic_factorization2 (x : C.X) (φ : C.X.presheaf.stalk x ⟶ CommRingCat.of ℂ)
    (hx : x = genericPoint C.X) :
    ∃ χ : C.X.presheaf.stalk (genericPoint C.X) ⟶ CommRingCat.of ℂ,
      Spec.map φ ≫ C.X.fromSpecStalk x = Spec.map χ ≫ C.X.fromSpecStalk (genericPoint C.X) ∧
      ∀ a, φ a = χ (algebraMap _ C.field a) := by
  subst hx
  exact ⟨φ, rfl, fun a => by rw [algebraMap_generic_stalk_eq2]⟩

lemma point_sum_eq_embedding_sum (g : CurveFoundationInputs) [NumberField F] (σ : F →+* ℂ) (m : ℕ)
    {n : ℕ} (s : Fin n → C.field) (t : C.field) (w : Fin n → ℂ) (T : ℂ)
    (hT : ∀ p : F[X], p.eval₂ σ T = 0 → p = 0) :
    ∑' q : {q : (Spec (.of ℂ) ⟶ C.X) × (Fin n → ℂ) // q.1 ≫ C.hom = Spec.map (CommRingCat.ofHom σ) ∧
      HasComplexValue q.1 t T ∧ ∀ j, HasComplexValue q.1 (s j) (q.2 j)}, ‖∑ j, w j * q.1.2 j‖ₑ ^ (2 / m : ℝ) =
    ∑' χ : {χ : embeddingsOver C.field σ // χ.1 t = T}, ‖∑ j, w j * χ.1.1 (s j)‖ₑ ^ (2 / m : ℝ) := by
  have loc : ∀ χ : embeddingsOver C.field σ,
      IsLocalHom (CommRingCat.ofHom (R := C.field) χ.1 :
        C.X.presheaf.stalk (genericPoint C.X) ⟶ CommRingCat.of ℂ).hom :=
    fun χ => isLocalHom_of_field3 C.field χ.1
  let f : {χ : embeddingsOver C.field σ // χ.1 t = T} → {q : (Spec (.of ℂ) ⟶ C.X) × (Fin n → ℂ) //
      q.1 ≫ C.hom = Spec.map (CommRingCat.ofHom σ) ∧ HasComplexValue q.1 t T ∧ ∀ j, HasComplexValue q.1 (s j) (q.2 j)} :=
    fun χ => ⟨(Spec.map (CommRingCat.ofHom (R := C.field) χ.1.1 :
        C.X.presheaf.stalk (genericPoint C.X) ⟶ CommRingCat.of ℂ) ≫
          C.X.fromSpecStalk (genericPoint C.X), fun j => χ.1.1 (s j)),
      (spec_stalk_over_iff_comp_base_eq C σ _ _).2 χ.1.2,
      by
        have := loc χ.1
        obtain ⟨χ, hχ⟩ := χ
        subst hχ
        exact hasValue_generic_point C _ t,
      fun j => by have := loc χ.1; exact hasValue_generic_point C _ (s j)⟩
  have hf : Function.Bijective f := by
    constructor
    · rintro ⟨⟨χ₁, h₁⟩, _⟩ ⟨⟨χ₂, h₂⟩, _⟩ h
      have h1 := congrArg (fun q => q.1.1) h
      have h2 : (⟨genericPoint C.X, (CommRingCat.ofHom (R := C.field) χ₁ :
            C.X.presheaf.stalk (genericPoint C.X) ⟶ CommRingCat.of ℂ), loc ⟨χ₁, h₁⟩⟩ :
            Σ x, {f : C.X.presheaf.stalk x ⟶ CommRingCat.of ℂ // IsLocalHom f.hom}) =
          ⟨genericPoint C.X, (CommRingCat.ofHom (R := C.field) χ₂ :
            C.X.presheaf.stalk (genericPoint C.X) ⟶ CommRingCat.of ℂ), loc ⟨χ₂, h₂⟩⟩ :=
        (SpecToEquivOfLocalRing C.X (CommRingCat.of ℂ)).symm.injective h1
      simp only [Sigma.mk.inj_iff, heq_eq_eq, Subtype.mk.injEq, true_and] at h2
      have h3 : χ₁ = χ₂ := congrArg CommRingCat.Hom.hom h2
      subst h3
      rfl
    · rintro ⟨⟨q₀, c⟩, hOver, hvt, hvs⟩
      obtain ⟨a, ha, hPhiEq20⟩ := hvt
      have hq := Scheme.Spec_stalkClosedPointTo_fromSpecStalk q₀
      have hOverQ := hOver
      rw [← hq] at hOverQ
      have hx := eq_generic_of_transcendental_value C g σ _ (Scheme.stalkClosedPointTo q₀)
        ((spec_stalk_over_iff_comp_base_eq C σ _ _).1 hOverQ)
        t T hT a ha hPhiEq20
      obtain ⟨χ, hChiSpec7, hχ⟩ := exists_generic_factorization2 C _ (Scheme.stalkClosedPointTo q₀) hx
      rw [hChiSpec7] at hOverQ
      have hEmbedding := (spec_stalk_over_iff_comp_base_eq C σ _ _).1 hOverQ
      refine ⟨⟨⟨χ.hom, hEmbedding⟩, ?_⟩, ?_⟩
      · change χ t = T
        rw [← ha, ← hχ, hPhiEq20]
      · apply Subtype.ext
        apply Prod.ext
        · exact hChiSpec7.symm.trans hq
        · funext j
          obtain ⟨b, hb, hbc⟩ := hvs j
          change χ (s j) = c j
          rw [← hb, ← hχ, hbc]
  calc _ = ∑' χ : {χ : embeddingsOver C.field σ // χ.1 t = T},
        (fun q : {q : (Spec (.of ℂ) ⟶ C.X) × (Fin n → ℂ) // q.1 ≫ C.hom = Spec.map (CommRingCat.ofHom σ) ∧
          HasComplexValue q.1 t T ∧ ∀ j, HasComplexValue q.1 (s j) (q.2 j)} => ‖∑ j, w j * q.1.2 j‖ₑ ^ (2 / m : ℝ)) (f χ) :=
        (Equiv.tsum_eq (Equiv.ofBijective f hf) _).symm
    _ = _ := rfl

theorem embedding_mass_scaling (g : CurveFoundationInputs) : EmbeddingMassScaling := by
  intro F _ _ C a σ m n s t w _
  unfold curve_coordinates_integral_over_x embeddingNormIntegral
  rw [lintegral_smul_measure, ENNReal.smul_def, smul_eq_mul]
  congr 1
  apply lintegral_congr_ae
  have hA : {T : ℂ | ∃ p : F[X], p ≠ 0 ∧ p.eval₂ σ T = 0}.Countable := by
    refine (Algebraic.countable ℚ ℂ).mono ?_
    rintro T ⟨p, hp, hpT⟩
    let _ : Algebra F ℂ := σ.toAlgebra
    have : IsScalarTower ℚ F ℂ :=
      IsScalarTower.of_algebraMap_eq fun q => by simp [RingHom.algebraMap_toAlgebra]
    have h1 : IsAlgebraic F T := ⟨p, hp, hpT⟩
    exact h1.restrictScalars (R := ℚ)
  have hae : ∀ᵐ T ∂(volume : Measure ℂ), T ∉ {T : ℂ | ∃ p : F[X], p ≠ 0 ∧ p.eval₂ σ T = 0} :=
    measure_eq_zero_iff_ae_notMem.1 (hA.measure_zero volume)
  filter_upwards [hae] with T hT
  exact point_sum_eq_embedding_sum C g σ m s t w T (fun p hp => by_contra fun h => hT ⟨p, h, hp⟩)

end CurvePointMass

theorem CurvePointMass : PointMassFromInputs := CurvePointMass.embedding_mass_scaling

end ArithmeticCore.BogomolovMiyaokaYauTheory.SchemeSetting2
