/- Reading edition
Shows tensor products with subalgebras stay domains, spectra of fields are singletons, and
schemes covered by two overlapping integral opens are integral. Together these prove that
models are geometrically integral.
-/

import P.Curves.C.CurveArithmeticDependencyAssembly

noncomputable section

namespace ArithmeticCore.SmoothCurveData

open MilnorWood2

namespace ModelGeometricallyIntegral

open CategoryTheory Limits AlgebraicGeometry TensorProduct

lemma isDomain_subalgebra_tensor {F K Ω : Type} [Field F] [Field K] [Algebra F K] [Field Ω] [Algebra F Ω]
    [IsDomain (Ω ⊗[F] K)] (A : Subalgebra F K) : IsDomain (A ⊗[F] Ω) := by
  have hinj : Function.Injective (Algebra.TensorProduct.map A.val (AlgHom.id F Ω)) :=
    TensorProduct.map_injective_of_flat_flat (R := F) A.val.toLinearMap
      (LinearMap.id : Ω →ₗ[F] Ω) Subtype.val_injective Function.injective_id
  let f : A ⊗[F] Ω →ₐ[F] Ω ⊗[F] K :=
    (Algebra.TensorProduct.comm F K Ω).toAlgHom.comp
      (Algebra.TensorProduct.map A.val (AlgHom.id F Ω))
  exact Function.Injective.isDomain f ((Algebra.TensorProduct.comm F K Ω).injective.comp hinj)

lemma spec_field_subsingleton (F : Type) [Field F] : Subsingleton (Spec (.of F)) :=
  ⟨fun p q => PrimeSpectrum.ext (by
    have := p.isPrime
    have := q.isPrime
    rw [Ideal.eq_bot_of_prime p.asIdeal, Ideal.eq_bot_of_prime q.asIdeal])⟩

lemma isIntegral_pullback_chart {F Ω A : Type} [Field F] [Field Ω] [Algebra F Ω] [CommRing A]
    [Algebra F A] [IsDomain (A ⊗[F] Ω)] {X Z : Scheme.{0}} (t : X ⟶ Spec (.of F))
    (c : Spec (.of A) ⟶ X) (hc : c ≫ t = Spec.map (CommRingCat.ofHom (algebraMap F A)))
    (fst : Z ⟶ X) (snd : Z ⟶ Spec (.of Ω))
    (h : IsPullback fst snd t (Spec.map (CommRingCat.ofHom (algebraMap F Ω)))) :
    IsIntegral (pullback fst c) := by
  have h2 : IsPullback (pullback.snd fst c) (pullback.fst fst c ≫ snd)
      (Spec.map (CommRingCat.ofHom (algebraMap F A)))
      (Spec.map (CommRingCat.ofHom (algebraMap F Ω))) := by
    rw [← hc]
    exact (IsPullback.paste_horiz (IsPullback.of_hasPullback fst c) h.flip).flip
  let e := h2.isoPullback ≪≫ pullbackSpecIso F A Ω
  have : Nonempty ↥(pullback fst c) := ⟨e.inv (Nonempty.some inferInstance)⟩
  exact isIntegral_of_isOpenImmersion e.hom

lemma isIntegral_of_two_open_cover {Z U V : Scheme.{0}} (f : U ⟶ Z) (g : V ⟶ Z) [IsOpenImmersion f]
    [IsOpenImmersion g] [IsIntegral U] [IsIntegral V]
    (hcov : Set.range f ∪ Set.range g = Set.univ) (hInf : (Set.range f ∩ Set.range g).Nonempty) :
    IsIntegral Z := by
  have hst : ∀ z : Z, _root_.IsReduced (Z.presheaf.stalk z) := by
    intro z
    have hz : z ∈ Set.range f ∪ Set.range g := hcov ▸ Set.mem_univ z
    rcases hz with ⟨u, rfl⟩ | ⟨v, rfl⟩
    · exact isReduced_of_injective (asIso (f.stalkMap u)).commRingCatIsoToRingEquiv
        (asIso (f.stalkMap u)).commRingCatIsoToRingEquiv.injective
    · exact isReduced_of_injective (asIso (g.stalkMap v)).commRingCatIsoToRingEquiv
        (asIso (g.stalkMap v)).commRingCatIsoToRingEquiv.injective
  have : IsReduced Z := isReduced_of_isReduced_stalk Z
  have exists_torsion_mul_eval_ne_zero : ∀ {W : Scheme.{0}} (k : W ⟶ Z) [IsIntegral W], IsIrreducible (Set.range k) := by
    intro W k _
    rw [← Set.image_univ]
    exact (irreducibleSpace_def W |>.1 inferInstance).image k k.continuous.continuousOn
  have hsub : Set.range g ⊆ _root_.closure (Set.range f) := by
    intro x hx
    rw [mem_closure_iff]
    intro N hN hxFamily
    obtain ⟨w, hw⟩ := (exists_torsion_mul_eval_ne_zero g).2 N (Set.range f) hN f.isOpenEmbedding.isOpen_range ⟨x, hx, hxFamily⟩
      ⟨hInf.some, hInf.some_mem.2, hInf.some_mem.1⟩
    exact ⟨w, hw.2⟩
  have huniv : _root_.closure (Set.range f) = Set.univ := by
    refine Set.eq_univ_of_univ_subset ?_
    rw [← hcov]
    exact Set.union_subset subset_closure hsub
  have : IrreducibleSpace Z := by
    rw [irreducibleSpace_def]
    have := isIrreducible_iff_closure.2 (exists_torsion_mul_eval_ne_zero f)
    rw [huniv] at this
    exact this
  exact isIntegral_of_irreducibleSpace_of_isReduced Z

end ModelGeometricallyIntegral

open CategoryTheory Limits AlgebraicGeometry TensorProduct in
theorem model_geometrically_integral : ModelTensorDataOfTensorDomain := by
  intro interp F K _ _ _ _ φ G hK _
  rw [geometricallyIntegral_iff, geometrically_iff_of_commRing]
  intro Ω _ _ Z fst snd h
  have : IsDomain (Ω ⊗[F] K) := interp F K hK.1 hK Ω
  have := ModelGeometricallyIntegral.isDomain_subalgebra_tensor (Ω := Ω) (integralClosureAdjoin F φ)
  have := ModelGeometricallyIntegral.isDomain_subalgebra_tensor (Ω := Ω) (integralClosureAdjoin F φ⁻¹)
  have := G.openImmersionLeft
  have := G.openImmersionRight
  have := ModelGeometricallyIntegral.isIntegral_pullback_chart G.t G.a G.leftComp fst snd h
  have := ModelGeometricallyIntegral.isIntegral_pullback_chart G.t G.b G.rightComp fst snd h
  have := ModelGeometricallyIntegral.spec_field_subsingleton F
  have hy : Surjective (Spec.map (CommRingCat.ofHom (algebraMap F Ω))) :=
    ⟨fun x => ⟨Nonempty.some inferInstance, Subsingleton.elim _ _⟩⟩
  have hfst : Surjective fst := MorphismProperty.of_isPullback h.flip hy
  refine ModelGeometricallyIntegral.isIntegral_of_two_open_cover (pullback.fst fst G.a) (pullback.fst fst G.b) ?_ ?_
  · rw [Scheme.Pullback.range_fst, Scheme.Pullback.range_fst, ← Set.preimage_union, G.cover,
      Set.preimage_univ]
  · obtain ⟨p⟩ : Nonempty (Spec (.of ↥(integralClosureAdjoin F φ ⊔ integralClosureAdjoin F φ⁻¹))) := inferInstance
    obtain ⟨z, hz⟩ := hfst.surj (G.a (spec (Subalgebra.inclusion
      (le_sup_left (b := integralClosureAdjoin F φ⁻¹))).toRingHom p))
    refine ⟨z, ?_, ?_⟩
    · rw [Scheme.Pullback.range_fst]
      exact ⟨_, hz.symm⟩
    · rw [Scheme.Pullback.range_fst]
      refine ⟨spec (Subalgebra.inclusion (le_sup_right (a := integralClosureAdjoin F φ))).toRingHom p, ?_⟩
      rw [hz, ← Scheme.Hom.comp_apply, ← Scheme.Hom.comp_apply, G.meet.w]

end ArithmeticCore.SmoothCurveData
