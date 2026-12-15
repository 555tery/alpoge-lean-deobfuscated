/- Reading edition
Deduces geometric integrality for geometrically connected smooth families of relative
dimension one from a domain criterion for localizations of standard smooth algebras.
-/

import P.Curves.W.WeightedCopyIngredientChain

noncomputable section

namespace ArithmeticCore.SmoothCurveData.WeightedCopyFamily



namespace geometric_integrality
open CategoryTheory AlgebraicGeometry Topology TopologicalSpace

theorem irreducible_of_connected_locally_irred {X : Type} [TopologicalSpace X] [ConnectedSpace X]
    (h : ∀ x : X, ∃ V : Set X, IsOpen V ∧ x ∈ V ∧ IsIrreducible V) :
    IrreducibleSpace X := by
  obtain ⟨x₀⟩ := ‹ConnectedSpace X›.toNonempty
  obtain ⟨V₀, hVZero2, hx₀, hVAux3⟩ := h x₀
  have hopen : IsOpen (_root_.closure V₀) := by
    rw [isOpen_iff_forall_mem_open]
    intro y hy
    obtain ⟨V, hVo, hyV, hV⟩ := h y
    refine ⟨V, ?_, hVo, hyV⟩
    have hNonzero : (V ∩ V₀).Nonempty := mem_closure_iff.mp hy V hVo hyV
    exact (subset_closure_inter_of_isPreirreducible_of_isOpen hV.isPreirreducible hVZero2
      hNonzero).trans
      (closure_mono Set.inter_subset_right)
  have huniv : _root_.closure V₀ = Set.univ :=
    (isClopen_iff.mp ⟨isClosed_closure, hopen⟩).resolve_left
      (Set.Nonempty.ne_empty ⟨x₀, subset_closure hx₀⟩)
  have h2 : IsIrreducible (Set.univ : Set X) := huniv ▸ hVAux3.closure
  exact (irreducibleSpace_def X).mpr h2

theorem irreducible_generalizations_of_domain {X : Scheme.{0}} (x : X)
    [IsDomain (X.presheaf.stalk x)] : IsIrreducible {y : X | y ⤳ x} := by
  rw [← Scheme.range_fromSpecStalk, ← Set.image_univ]
  exact (IrreducibleSpace.isIrreducible_univ _).image _
    (X.fromSpecStalk x).continuous.continuousOn

theorem component_eq_closure_generalizations {X : Scheme.{0}} (x : X) (hx : IsIrreducible {y : X | y ⤳ x})
    {Z : Set X} (hDataZ : Z ∈ irreducibleComponents X) (hXBound4 : x ∈ Z) :
    Z = _root_.closure {y : X | y ⤳ x} := by
  obtain ⟨ζ, hζ⟩ := QuasiSober.sober hDataZ.prop (isClosed_of_mem_irreducibleComponents Z hDataZ)
  have hζ' : _root_.closure ({ζ} : Set X) = Z := hζ
  have hSpecializes5 : ζ ⤳ x := by rw [specializes_iff_mem_closure, hζ']; exact hXBound4
  have hsub : Z ⊆ _root_.closure {y : X | y ⤳ x} := by
    rw [← hζ']
    exact closure_mono (Set.singleton_subset_iff.mpr hSpecializes5)
  exact hDataZ.eq_of_subset hx.closure hsub

theorem irred_open_nhds_of_noetherian {Y : Scheme.{0}} [IsNoetherian Y]
    (hY : ∀ y : Y, IsDomain (Y.presheaf.stalk y)) (y : Y) :
    ∃ V : Set Y, IsOpen V ∧ y ∈ V ∧ IsIrreducible V := by
  have hG := fun z : Y => @irreducible_generalizations_of_domain Y z (hY z)
  let V : Set Y := (⋃₀ (irreducibleComponents Y \ {irreducibleComponent y}))ᶜ
  have hVo : IsOpen V := by
    show IsOpen (⋃₀ (irreducibleComponents Y \ {irreducibleComponent y}))ᶜ
    rw [Set.sUnion_eq_biUnion, isOpen_compl_iff]
    exact NoetherianSpace.finite_irreducibleComponents.sdiff.isClosed_biUnion
      fun W hW ↦ isClosed_of_mem_irreducibleComponents W hW.1
  have hClosed4 : _root_.closure V = irreducibleComponent y :=
    closure_sUnion_irreducibleComponents_sdiff_singleton
      NoetherianSpace.finite_irreducibleComponents
      _ (irreducibleComponent_mem_irreducibleComponents y)
  refine ⟨V, hVo, ?_, isIrreducible_iff_closure.mp (hClosed4 ▸ isIrreducible_irreducibleComponent)⟩
  simp only [V, Set.mem_compl_iff, Set.mem_sUnion, not_exists, not_and]
  intro W hW hyAux8
  refine hW.2 ?_
  rw [Set.mem_singleton_iff, component_eq_closure_generalizations y (hG y) hW.1 hyAux8,
    component_eq_closure_generalizations y (hG y) (irreducibleComponent_mem_irreducibleComponents y)
      mem_irreducibleComponent]

theorem irred_open_nhds_of_stalk_domains {X : Scheme.{0}} [IsLocallyNoetherian X]
    (hX : ∀ x : X, IsDomain (X.presheaf.stalk x)) (x : X) :
    ∃ V : Set X, IsOpen V ∧ x ∈ V ∧ IsIrreducible V := by
  obtain ⟨_, ⟨U₀, hU, rfl⟩, hxU, -⟩ :=
    X.isBasis_affineOpens.exists_subset_of_mem_open (Set.mem_univ x) isOpen_univ
  let U : X.Opens := U₀
  have : IsAffine U := hU
  have : IsNoetherian U := { }
  have hdom : ∀ y : U, IsDomain (U.toScheme.presheaf.stalk y) := fun y =>
    have := hX y.1
    Function.Injective.isDomain (U.stalkIso y).commRingCatIsoToRingEquiv.toRingHom
      (U.stalkIso y).commRingCatIsoToRingEquiv.injective
  obtain ⟨V, hVo, hxV, hV⟩ :=
    irred_open_nhds_of_noetherian (Y := Scheme.Opens.toScheme U) hdom ⟨x, hxU⟩
  refine ⟨U.ι '' V, U.ι.isOpenEmbedding.isOpenMap V hVo, ⟨_, hxV, rfl⟩, ?_⟩
  exact hV.image _ U.ι.continuous.continuousOn

theorem stalk_domain_of_smooth_curve (hL : StandardSmoothCurveLocalDomain) {Z : Scheme.{0}} {K : Type} [Field K]
    (g : Z ⟶ Spec (.of K)) [SmoothOfRelativeDimension 1 g] (z : Z) :
    IsDomain (Z.presheaf.stalk z) := by
  obtain ⟨U, -, V, hV, hzV, e, hs⟩ :=
    SmoothOfRelativeDimension.exists_isStandardSmoothOfRelativeDimension (n := 1) (f := g) z
  have hCoverTop : U = ⊤ := by
    refine eq_top_iff.mpr fun p _ => ?_
    have : g z ∈ U := e hzV
    rwa [Subsingleton.elim p (g z)]
  subst hCoverTop
  have hField : IsField Γ(Spec (.of K), ⊤) :=
    MulEquiv.isField (Field.toIsField K)
      (Scheme.ΓSpecIso (.of K)).commRingCatIsoToRingEquiv.toMulEquiv
  let : Field Γ(Spec (.of K), ⊤) := hField.toField
  let : Algebra Γ(Spec (.of K), ⊤) Γ(Z, V) := (g.appLE ⊤ V e).hom.toAlgebra
  have h1 : Algebra.IsStandardSmoothOfRelativeDimension 1 Γ(Spec (.of K), ⊤) Γ(Z, V) := hs
  set p := (hV.primeIdealOf ⟨z, hzV⟩).asIdeal
  have := hL Γ(Spec (.of K), ⊤) Γ(Z, V) h1 p
  let := TopCat.Presheaf.algebra_section_stalk Z.presheaf (U := V) ⟨z, hzV⟩
  have := hV.isLocalization_stalk ⟨z, hzV⟩
  let φ := IsLocalization.algEquiv p.primeCompl (Z.presheaf.stalk z) (Localization.AtPrime p)
  exact Function.Injective.isDomain φ.toRingEquiv.toRingHom φ.injective

theorem geometrically_integral_of_local_domain (hL : StandardSmoothCurveLocalDomain) : SmoothConnectedGeometricallyIntegral := by
  intro X T π _ _
  refine ⟨fun K _ y Z fst snd h => ?_⟩
  have : ConnectedSpace Z :=
    GeometricallyConnected.geometrically_connectedSpace (f := π) y fst snd h
  have : SmoothOfRelativeDimension 1 snd :=
    MorphismProperty.IsStableUnderBaseChange.of_isPullback h ‹_›
  have : Smooth snd := SmoothOfRelativeDimension.smooth (n := 1) (f := snd)
  have : IsLocallyNoetherian Z := LocallyOfFiniteType.isLocallyNoetherian snd
  have hdom := fun z => stalk_domain_of_smooth_curve hL snd z
  have : ∀ z : Z, _root_.IsReduced (Z.presheaf.stalk z) := fun z =>
    have := hdom z; inferInstance
  have : IsReduced Z := isReduced_of_isReduced_stalk Z
  have : IrreducibleSpace Z := irreducible_of_connected_locally_irred (irred_open_nhds_of_stalk_domains hdom)
  exact isIntegral_of_irreducibleSpace_of_isReduced Z

end geometric_integrality


theorem geometric_integrality : GeometricIntegralityStep := by
  exact fun _ hL => geometric_integrality.geometrically_integral_of_local_domain hL

end ArithmeticCore.SmoothCurveData.WeightedCopyFamily
