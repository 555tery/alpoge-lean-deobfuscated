/- Reading edition
Uses finite group actions and evenly covered neighborhoods to construct continuous
sections over convex open sets and compare sections on preconnected sets.
-/

import P.Hypersurfaces.A.ArithmeticOrbitFinitenessAssembly

set_option autoImplicit false

noncomputable section

open Set Topology

namespace SmoothHypersurfaces2
namespace AffineCoverSections

theorem locally_constant_of_closed_fibers {X G : Type} [TopologicalSpace X] [Finite G] (γ : X → G) (h : ∀ g, IsClosed (γ ⁻¹' {g})) :
    IsLocallyConstant γ := by
  intro s
  rw [← isClosed_compl_iff, ← preimage_compl, ← biUnion_preimage_singleton]
  exact (toFinite _).isClosed_biUnion fun g _ => h g

theorem evenly_covered_of_finite_sections {E X G : Type} [TopologicalSpace E] [TopologicalSpace X] [T2Space E] [Finite G] {p : E → X}
    (hp : Continuous p) {W : Set X} (hW : IsOpen W) {x : X} (hx : x ∈ W) (s : G → W → E)
    (hs : ∀ g, Continuous (s g)) (hps : ∀ g t, p (s g t) = t)
    (hu : ∀ e (he : p e ∈ W), ∃ g, e = s g ⟨p e, he⟩ ∧ ∀ g', e = s g' ⟨p e, he⟩ → g' = g) :
    IsEvenlyCovered p x (p ⁻¹' {x}) := by
  letI : TopologicalSpace G := ⊥
  haveI : DiscreteTopology G := ⟨rfl⟩
  choose γ hγ hγ' using hu
  have hq : Continuous fun e : p ⁻¹' W => (⟨p e, e.2⟩ : W) := (hp.comp continuous_subtype_val).subtype_mk _
  have hc : IsLocallyConstant (fun e : p ⁻¹' W => γ e e.2) := locally_constant_of_closed_fibers _ fun g => by
    have h0 : (fun e : p ⁻¹' W => γ e e.2) ⁻¹' {g} = {e : p ⁻¹' W | (e : E) = s g ⟨p e, e.2⟩} := by
      ext e
      constructor
      · intro h
        have h1 : γ e e.2 = g := h
        show (e : E) = s g ⟨p e, e.2⟩
        rw [← h1]
        exact hγ e e.2
      · intro h
        exact (hγ' e e.2 g h).symm
    rw [h0]
    exact isClosed_eq continuous_subtype_val ((hs g).comp hq)
  have hm : ∀ z : W × G, s z.2 z.1 ∈ p ⁻¹' W := fun z => by
    show p _ ∈ W
    rw [hps]
    exact z.1.2
  have hi : Continuous fun z : W × G => s z.2 z.1 := continuous_prod_of_discrete_right.2 fun g => hs g
  exact IsEvenlyCovered.to_isEvenlyCovered_preimage (I := G) ⟨inferInstance, W, hx, hW, hW.preimage hp,
    { toFun := fun e => (⟨p e, e.2⟩, γ e e.2)
      invFun := fun z => ⟨s z.2 z.1, hm z⟩
      left_inv := fun e => Subtype.ext (hγ e e.2).symm
      right_inv := fun z => Prod.ext (Subtype.ext (hps _ _))
        (hγ' _ (hm z) z.2 (congrArg (s z.2) (Subtype.ext (hps z.2 z.1).symm))).symm
      continuous_toFun := hq.prodMk hc.continuous
      continuous_invFun := hi.subtype_mk _ }, fun _ => rfl⟩

variable {k B G : Type} [Field k] [Algebra k ℂ] [CommRing B] [Algebra k B] [Group G]
  {ρ : G →* B ≃ₐ[k] B} {x : B} {V : Set ℂ}

theorem exists_unique_group_element_in_fiber (hc : IsFreeAffineCover k ρ x V)
    (hConn : ∀ φ ψ : B →ₐ[k] ℂ, φ x ∈ V → ψ x = φ x → ∃ g, ∀ b, ψ b = φ (ρ g b))
    (φ ψ : B →ₐ[k] ℂ) (h : φ x ∈ V) (h' : ψ x = φ x) :
    ∃ g, (∀ b, ψ b = φ (ρ g b)) ∧ ∀ g', (∀ b, ψ b = φ (ρ g' b)) → g' = g := by
  obtain ⟨g, hg⟩ := hConn φ ψ h h'
  refine ⟨g, hg, fun g' hg' => mul_inv_eq_one.1 (hc.free φ _ h fun b => ?_)⟩
  rw [map_mul, AlgEquiv.mul_apply, ← hg', hg, ← AlgEquiv.mul_apply, ← map_mul, mul_inv_cancel, map_one,
    AlgEquiv.one_apply]

theorem exists_group_element_relating_sections [Finite G] (hc : IsFreeAffineCover k ρ x V)
    (hConn : ∀ φ ψ : B →ₐ[k] ℂ, φ x ∈ V → ψ x = φ x → ∃ g, ∀ b, ψ b = φ (ρ g b))
    {W : Set ℂ} (hW : IsPreconnected W) (hWV : W ⊆ V) (Φ Ψ : ℂ → B →ₐ[k] ℂ)
    (hΦ : ∀ t ∈ W, Φ t x = t) (hΨ : ∀ t ∈ W, Ψ t x = t) (hContOn3 : ∀ b, ContinuousOn (fun t => Φ t b) W)
    (hPsi6 : ∀ b, ContinuousOn (fun t => Ψ t b) W) : ∃ g, ∀ t ∈ W, ∀ b, Ψ t b = Φ t (ρ g b) := by
  have hu : ∀ t : W, ∃ g, (∀ b, Ψ t b = Φ t (ρ g b)) ∧ ∀ g', (∀ b, Ψ t b = Φ t (ρ g' b)) → g' = g := fun t =>
    exists_unique_group_element_in_fiber hc hConn _ _ (by rw [hΦ t t.2]; exact hWV t.2) (by rw [hΦ t t.2, hΨ t t.2])
  choose γ hγ hγ' using hu
  have hl : IsLocallyConstant γ := locally_constant_of_closed_fibers _ fun g => by
    have h0 : γ ⁻¹' {g} = ⋂ b, {t : W | Ψ t b = Φ t (ρ g b)} := by
      ext t
      rw [mem_iInter]
      constructor
      · intro h b
        have h1 : γ t = g := h
        show Ψ t b = Φ t (ρ g b)
        rw [← h1]
        exact hγ t b
      · intro h
        exact (hγ' t g h).symm
    rw [h0]
    exact isClosed_iInter fun b => isClosed_eq ((hPsi6 b).comp_continuous continuous_subtype_val fun t => t.2)
      ((hContOn3 _).comp_continuous continuous_subtype_val fun t => t.2)
  haveI : PreconnectedSpace W := Subtype.preconnectedSpace hW
  obtain ⟨g, hg⟩ := hl.exists_eq_const
  refine ⟨g, fun t ht b => ?_⟩
  have h1 := hγ ⟨t, ht⟩ b
  rw [hg] at h1
  exact h1

theorem exists_section_on_convex_open [Finite G] (hc : IsFreeAffineCover k ρ x V)
    (hloc : ∀ t ∈ V, ∃ (U : Set ℂ) (Φ : ℂ → B →ₐ[k] ℂ), IsOpen U ∧ t ∈ U ∧ IsHolomorphicSection x U Φ)
    (hConn : ∀ φ ψ : B →ₐ[k] ℂ, φ x ∈ V → ψ x = φ x → ∃ g, ∀ b, ψ b = φ (ρ g b))
    {U : Set ℂ} (hU : IsOpen U) (hconv : Convex ℝ U) (hUV : U ⊆ V) (hNonzero : U.Nonempty) :
    ∃ Ψ : ℂ → B →ₐ[k] ℂ, (∀ t ∈ U, Ψ t x = t) ∧ ∀ b, ContinuousOn (fun t => Ψ t b) U := by
  classical
  letI : TopologicalSpace (B →ₐ[k] ℂ) :=
    TopologicalSpace.induced (fun (φ : B →ₐ[k] ℂ) (b : B) => φ b) inferInstance
  have hcoe : Continuous fun (φ : B →ₐ[k] ℂ) (b : B) => φ b := continuous_induced_dom
  haveI : T2Space (B →ₐ[k] ℂ) :=
    T2Space.of_injective_continuous (fun φ ψ h => AlgHom.ext fun b => congrFun h b) hcoe
  have hRealization : ∀ b, Continuous fun φ : B →ₐ[k] ℂ => φ b := fun b => (continuous_apply b).comp hcoe
  have hx : ∀ g, ρ g x = x := (hc.fixed x).2 (Algebra.subset_adjoin rfl)
  have cast_val_of_dvd : IsCoveringMapOn (fun φ : B →ₐ[k] ℂ => φ x) U := fun t ht => by
    obtain ⟨W, Φ, hW, htW2, hΦ⟩ := hloc t (hUV ht)
    refine evenly_covered_of_finite_sections (G := G) (hRealization x) (hW.inter hU) ⟨htW2, ht⟩
      (fun g τ => (Φ τ).comp (ρ g : B ≃ₐ[k] B).toAlgHom) (fun g => ?_) (fun g τ => ?_) fun e he => ?_
    · exact continuous_induced_rng.2 (continuous_pi fun b =>
        (hΦ.2 (ρ g b)).continuousOn.comp_continuous continuous_subtype_val fun τ => τ.2.1)
    · show Φ τ (ρ g x) = τ
      rw [hx, hΦ.1 _ τ.2.1]
    · obtain ⟨g, hg, hg'⟩ := exists_unique_group_element_in_fiber hc hConn (Φ (e x)) e (by rw [hΦ.1 _ he.1]; exact hUV he.2) (hΦ.1 _ he.1).symm
      exact ⟨g, AlgHom.ext hg, fun g' h => hg' g' fun b => AlgHom.congr_fun h b⟩
  haveI : ContractibleSpace U := hconv.contractibleSpace hNonzero
  haveI : LocallyPathConnectedSpace U := hU.locallyPathConnectedSpace
  obtain ⟨t₀, ht₀⟩ := hNonzero
  obtain ⟨W, Φ, -, htW2, hΦ⟩ := hloc t₀ (hUV ht₀)
  obtain ⟨F, ⟨-, hF⟩, -⟩ := cast_val_of_dvd.existsUnique_continuousMap_lifts (⟨Subtype.val, continuous_subtype_val⟩ : C(U, ℂ))
    (a₀ := ⟨t₀, ht₀⟩) (e₀ := Φ t₀) (hΦ.1 _ htW2) fun a => a.2
  refine ⟨fun t => if h : t ∈ U then F ⟨t, h⟩ else Φ t₀, fun t ht => ?_, fun b => ?_⟩
  · simp only [dif_pos ht]
    exact congrFun hF ⟨t, ht⟩
  · refine continuousOn_iff_continuous_domRestrict.2 (((hRealization b).comp F.continuous).congr fun t => ?_)
    show F t b = (if h : (t : ℂ) ∈ U then F ⟨t, h⟩ else Φ t₀) b
    rw [dif_pos t.2]

end AffineCoverSections

theorem convex_sections_of_local_sections : LocalHolomorphicSections → ConvexHolomorphicSections := by
  intro hL k B G _ _ _ _ _ _ ρ x V U hc hU hconv hUV
  obtain ⟨hloc, hConn⟩ := hL k B G ρ x V hc
  refine ⟨fun hNonzero => ?_, fun Φ Ψ hΦ hΨ => AffineCoverSections.exists_group_element_relating_sections hc hConn hconv.isPreconnected hUV Φ Ψ hΦ.1 hΨ.1
    (fun b => (hΦ.2 b).continuousOn) fun b => (hΨ.2 b).continuousOn⟩
  obtain ⟨Ψ, hΨ, hPsi6⟩ := AffineCoverSections.exists_section_on_convex_open hc hloc hConn hU hconv hUV hNonzero
  refine ⟨Ψ, hΨ, fun b t ht => ?_⟩
  obtain ⟨W, Φ, hW, htW2, hΦ⟩ := hloc t (hUV ht)
  obtain ⟨ε, hε, hb⟩ := Metric.isOpen_iff.1 (hW.inter hU) t ⟨htW2, ht⟩
  obtain ⟨g, hg⟩ := AffineCoverSections.exists_group_element_relating_sections hc hConn (convex_ball t ε).isPreconnected (fun τ h => hUV (hb h).2) Φ Ψ
    (fun τ h => hΦ.1 τ (hb h).1) (fun τ h => hΨ τ (hb h).2)
    (fun b => (hΦ.2 b).continuousOn.mono fun τ h => (hb h).1) fun b => (hPsi6 b).mono fun τ h => (hb h).2
  have hd : DifferentiableAt ℂ (fun τ => Φ τ (ρ g b)) t := (hΦ.2 (ρ g b)).differentiableAt (hW.mem_nhds htW2)
  refine (hd.congr_of_eventuallyEq ?_).differentiableWithinAt
  filter_upwards [Metric.ball_mem_nhds t hε] with τ hτ using hg τ hτ b

end SmoothHypersurfaces2
