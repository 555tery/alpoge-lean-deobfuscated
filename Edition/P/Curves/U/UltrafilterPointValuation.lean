/- Reading edition
Shows ultraproduct maps respect eventual equality, expresses local functions as affine
fractions, and computes their values at field points, proving the ultrafilter point step.
-/

import P.Curves.W.WeightedCopyIngredientChain

noncomputable section

namespace ArithmeticCore.SmoothCurveData.WeightedCopyFamily



theorem ultraproduct_map_eq_of_eventually_eq {𝒰 : Ultrafilter ℕ} {L : ℕ → Type} [∀ k, Field (L k)] {Ω : Type}
    [Field Ω] {ℓ : (∀ k, L k) →+* Ω} (hℓ : IsUltraproductMap 𝒰 ℓ) {u v : ∀ k, L k}
    (h : ∀ᶠ k in 𝒰, u k = v k) :
    ℓ u = ℓ v := by
  rw [← sub_eq_zero, ← map_sub]
  exact (hℓ.2 _).2 (h.mono fun k hk => by simp [hk])

open CategoryTheory AlgebraicGeometry in
theorem exists_affine_fraction_of_mem_localRing {X : Scheme.{0}} [IsIntegral X] {U : X.Opens} (hU : IsAffineOpen U)
    {x : X} (hx : x ∈ U) (hg : genericPoint X ∈ U) {f : X.functionField} (hf : f ∈ localRing2 x) :
    ∃ a b : Γ(X, U), x ∈ X.basicOpen b ∧
      f * X.presheaf.germ U _ hg b = X.presheaf.germ U _ hg a := by
  obtain ⟨s, rfl⟩ := RingHom.mem_range.mp hf
  let := X.presheaf.algebra_section_stalk (⟨x, hx⟩ : U)
  have hL := hU.isLocalization_stalk ⟨x, hx⟩
  obtain ⟨⟨a, m⟩, hm⟩ := IsLocalization.surj (hU.primeIdealOf ⟨x, hx⟩).asIdeal.primeCompl s
  refine ⟨a, m, ?_, ?_⟩
  · rw [X.mem_basicOpen m x hx]
    exact IsLocalization.map_units (X.presheaf.stalk x) m
  · have := congrArg (algebraMap (X.presheaf.stalk x) X.functionField) hm
    rw [map_mul] at this
    convert this using 2 <;> exact (X.presheaf.germ_stalkSpecializes_apply hx _ _).symm

open CategoryTheory AlgebraicGeometry in
theorem hasValueAt_eq_div_of_fraction (hU5 : LocalRingProperties) (hVLoc : PointEvaluationProperties) {X : Scheme.{0}} [IsIntegral X]
    {U : X.Opens} (hg : genericPoint X ∈ U) {L : Type} [Field L] (p : Spec (.of L) ⟶ X)
    (ψ : Γ(X, U) →+* L) (hψ : ∀ a, HasSectionValueAt p a (ψ a)) {f : X.functionField} {a b : Γ(X, U)}
    (hb : pointImage p ∈ X.basicOpen b)
    (hf : f * X.presheaf.germ U _ hg b = X.presheaf.germ U _ hg a) :
    ψ b ≠ 0 ∧ ∀ z, HasValueAt p f z ↔ z = ψ a / ψ b := by
  have hpU : pointImage p ∈ U := X.basicOpen_le b hb
  obtain ⟨⟨φ, hPhiEq2, hKer4⟩, hSection, -⟩ := hVLoc X L p
  obtain ⟨ha, hφa⟩ := (hPhiEq2 _ _).1 ((hSection U hg a _ hpU).2 (hψ a))
  obtain ⟨hSizeEq2, hPhiBasis⟩ := (hPhiEq2 _ _).1 ((hSection U hg b _ hpU).2 (hψ b))
  have hunit : IsUnitAt2 (pointImage p) (X.presheaf.germ U _ hg b) :=
    (((hU5 X).2.2 U hg b _ hpU).2).2 hb
  have hfe : f = X.presheaf.germ U _ hg a / X.presheaf.germ U _ hg b := (eq_div_iff hunit.1).2 hf
  have hfm : f ∈ localRing2 (pointImage p) := by
    rw [hfe, div_eq_mul_inv]; exact mul_mem ha hunit.2.2
  have hNonneg6 : ψ b ≠ 0 := hPhiBasis ▸ (hKer4 _).2 hunit
  have hmul : φ ⟨f, hfm⟩ * ψ b = ψ a := by
    rw [← hφa, ← hPhiBasis, ← map_mul]; congr 1; exact Subtype.ext hf
  refine ⟨hNonneg6, fun z => ⟨fun h => ?_, fun h => (hPhiEq2 _ _).2 ⟨hfm, ?_⟩⟩⟩
  · obtain ⟨_, rfl⟩ := (hPhiEq2 _ _).1 h
    exact (eq_div_iff hNonneg6).2 hmul
  · rw [h]; exact (eq_div_iff hNonneg6).2 hmul

open CategoryTheory AlgebraicGeometry in
theorem ultrafilter_point_step_proof : UltrafilterPointStep := by
  classical
  intro _ hU5 hVLoc hSL X _ _ 𝒰 L _ Ω _ ℓ p hℓ
  obtain ⟨U, hU, hpU⟩ : ∃ U : X.Opens, IsAffineOpen U ∧ ∀ᶠ k in 𝒰, pointImage (p k) ∈ U := by
    obtain ⟨t, ht⟩ := isCompact_univ.elim_finite_subcover
      (fun U : X.affineOpens => ((U : X.Opens) : Set X)) (fun U => (U : X.Opens).isOpen)
      (fun x _ => by
        obtain ⟨U, hU, hx, -⟩ := TopologicalSpace.Opens.isBasis_iff_nbhd.mp X.isBasis_affineOpens
          (show x ∈ (⊤ : X.Opens) from trivial)
        exact Set.mem_iUnion.2 ⟨⟨U, hU⟩, hx⟩)
    have : (⋃ i ∈ (t : Set X.affineOpens), {k | pointImage (p k) ∈ (i : X.Opens)}) ∈ 𝒰 :=
      Filter.univ_mem' fun k => by simpa using ht (Set.mem_univ (pointImage (p k)))
    obtain ⟨i, -, hi⟩ := (Ultrafilter.finite_biUnion_mem_iff t.finite_toSet).1 this
    exact ⟨i, i.2, hi⟩
  choose ψ hψ using fun k (hk : pointImage (p k) ∈ U) => ((hSL X U (L k)).1 (p k)).1 hk
  let Ψ : Γ(X, U) → ∀ k, L k := fun g k => if hk : pointImage (p k) ∈ U then ψ k hk g else 0
  have hΨ : ∀ g k (hk : pointImage (p k) ∈ U), Ψ g k = ψ k hk g := fun g k hk => by simp [Ψ, hk]
  let φ : Γ(X, U) →+* Ω :=
    { toFun := fun g => ℓ (Ψ g)
      map_one' := by
        rw [← map_one ℓ]
        exact ultraproduct_map_eq_of_eventually_eq hℓ (hpU.mono fun k hk => by simp only [hΨ _ k hk, map_one]; rfl)
      map_mul' := fun a b => by
        rw [← map_mul ℓ]
        exact ultraproduct_map_eq_of_eventually_eq hℓ (hpU.mono fun k hk => by
          simp only [Pi.mul_apply, hΨ _ k hk, map_mul])
      map_zero' := by
        rw [← map_zero ℓ]
        exact ultraproduct_map_eq_of_eventually_eq hℓ (hpU.mono fun k hk => by simp only [hΨ _ k hk, map_zero]; rfl)
      map_add' := fun a b => by
        rw [← map_add ℓ]
        exact ultraproduct_map_eq_of_eventually_eq hℓ (hpU.mono fun k hk => by
          simp only [Pi.add_apply, hΨ _ k hk, map_add]) }
  obtain ⟨q, hq, -⟩ := (hSL X U Ω).2 hU φ
  have hSizeEstimate : pointImage q ∈ U := (hq 1).1
  obtain ⟨χ, hχ⟩ := ((hSL X U Ω).1 q).1 hSizeEstimate
  have hχφ : ∀ g, χ g = φ g := fun g => ((hχ g).1 _).1 (hq g)
  have hlim : ∀ g, φ g ≠ 0 → ∀ᶠ k in 𝒰, ∃ hk : pointImage (p k) ∈ U, ψ k hk g ≠ 0 := by
    intro g hg
    have h1 : ¬ ∀ᶠ k in 𝒰, Ψ g k = 0 := fun h => hg ((hℓ.2 _).2 h)
    rw [← Ultrafilter.eventually_not] at h1
    exact (h1.and hpU).mono fun k ⟨h2, hk⟩ => ⟨hk, by rwa [← hΨ g k hk]⟩
  refine ⟨q, fun V hV => ?_, fun f z hfz => ?_⟩
  · obtain ⟨g, hgV, hqAux14⟩ := hU.exists_basicOpen_le ⟨pointImage q, hV⟩ hSizeEstimate
    have hg0 : φ g ≠ 0 := by rw [← hχφ]; exact (hχ g).2.2 hqAux14
    exact (hlim g hg0).mono fun k ⟨hk, hNonzero⟩ => hgV ((hψ k hk g).2.1 hNonzero)
  · have hg : genericPoint X ∈ U :=
      ((genericPoint_spec X).mem_open_set_iff U.isOpen).2 ⟨pointImage q, trivial, hSizeEstimate⟩
    obtain ⟨s, hs, -⟩ := id hfz
    obtain ⟨a, b, hqb, hab⟩ := exists_affine_fraction_of_mem_localRing hU hSizeEstimate hg ⟨s, hs⟩
    have hqv := hasValueAt_eq_div_of_fraction hU5 hVLoc hg q φ hq hqb hab
    have hz : z = φ a / φ b := (hqv.2 z).1 hfz
    refine ⟨fun k => Ψ a k / Ψ b k, ?_, ?_⟩
    · rw [hz, eq_div_iff hqv.1]
      show ℓ _ * ℓ (Ψ b) = ℓ (Ψ a)
      rw [← map_mul]
      refine ultraproduct_map_eq_of_eventually_eq hℓ ((hlim b hqv.1).mono fun k ⟨hk, hNonzero⟩ => ?_)
      simp only [Pi.mul_apply, hΨ _ k hk]
      exact div_mul_cancel₀ _ hNonzero
    · refine (hlim b hqv.1).mono fun k ⟨hk, hNonzero⟩ => ?_
      simp only [hΨ _ k hk]
      exact ((hasValueAt_eq_div_of_fraction hU5 hVLoc hg (p k) (ψ k hk)
        (fun g => ((hψ k hk g).1 _).2 rfl) ((hψ k hk b).2.1 hNonzero) hab).2 _).2 rfl

theorem ultrafilter_point_step : UltrafilterPointStep := ultrafilter_point_step_proof

end ArithmeticCore.SmoothCurveData.WeightedCopyFamily
