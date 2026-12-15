/- Reading edition
Studies descent of field-valued points through preimmersions and shows that elements fixed
by a positive Frobenius iterate are algebraic and belong to every valuation ring.
-/

import P.AbelianHeights.T.TorsionFinitenessReductions

noncomputable section

namespace ArithmeticCore.AbelianHeights2.ArtinSchreier

open CategoryTheory AlgebraicGeometry Limits MonObj Function NumberField Neron2

namespace FrobeniusPointReduction

variable {k : Type} [Field k]

lemma specMap_comp_specMap {R S T : Type} [CommRing R] [CommRing S] [CommRing T] [Algebra k R]
    [Algebra k S] [Algebra k T] (φ : R →ₐ[k] S) (ψ : S →ₐ[k] T) :
    specMap2 ψ ≫ specMap2 φ = specMap2 (ψ.comp φ) := by
  apply Over.OverMorphism.ext
  simp only [specMap2, Over.comp_left, Over.homMk_left, ← Spec.map_comp]
  rfl

def precompPointHom {X Y M : Over (Spec (.of k))} [MonObj M] (f : X ⟶ Y) : (Y ⟶ M) →* (X ⟶ M) where
  toFun g := f ≫ g
  map_one' := MonObj.comp_one f
  map_mul' := MonObj.comp_mul f

lemma field_point_ext_of_base_change {K K' : Type} [Field K] [Field K'] (g : CommRingCat.of K ⟶ CommRingCat.of K')
    {X : Scheme.{0}} (u v : Spec (.of K) ⟶ X) (h : Spec.map g ≫ u = Spec.map g ≫ v) : u = v := by
  obtain ⟨⟨x, φ⟩, rfl⟩ := (X.SpecToEquivOfField K).symm.surjective u
  obtain ⟨⟨x', ψ⟩, rfl⟩ := (X.SpecToEquivOfField K).symm.surjective v
  simp only [Scheme.SpecToEquivOfField_symm_apply, ← Category.assoc, ← Spec.map_comp] at h ⊢
  have h' : (⟨x, φ ≫ g⟩ : Σ x, X.residueField x ⟶ CommRingCat.of K') = ⟨x', ψ ≫ g⟩ :=
    (X.SpecToEquivOfField K').symm.injective (by simpa using h)
  obtain ⟨e, he⟩ := Scheme.SpecToEquivOfField_eq_iff.mp h'
  dsimp only at e he
  subst e
  have : φ = ψ := by
    ext t
    apply g.hom.injective
    simpa using congr_arg (fun q => q.hom t) he
  rw [this]

lemma descend_point_through_preimmersion {K K' : Type} [Field K] [Field K'] {X Y : Scheme.{0}} (j : Y ⟶ X) [IsPreimmersion j]
    (a : Spec (.of K) ⟶ X) (g : CommRingCat.of K ⟶ CommRingCat.of K') (h : Spec (.of K') ⟶ Y)
    (hh : Spec.map g ≫ a = h ≫ j) : ∃ b : Spec (.of K) ⟶ Y, b ≫ j = a := by
  obtain ⟨⟨x, φ⟩, rfl⟩ := (X.SpecToEquivOfField K).symm.surjective a
  simp only [Scheme.SpecToEquivOfField_symm_apply] at hh ⊢
  obtain ⟨p⟩ : Nonempty (Spec (.of K')) := ⟨IsLocalRing.closedPoint K'⟩
  have hx : ∃ y, j y = x := ⟨h p, by
    have := congr_arg (fun f => f p) hh
    simp only [Scheme.Hom.comp_apply, Scheme.fromSpecResidueField_apply] at this
    exact this.symm⟩
  obtain ⟨y, rfl⟩ := hx
  have hs : Surjective (j.residueFieldMap y) := by
    intro z
    obtain ⟨s, rfl⟩ := IsLocalRing.residue_surjective z
    obtain ⟨t, rfl⟩ := j.stalkMap_surjective y s
    exact ⟨X.residue _ t, congr_arg (fun q => q.hom t) (Scheme.residue_residueFieldMap j y)⟩
  have : IsIso (j.residueFieldMap y) := (ConcreteCategory.isIso_iff_bijective _).mpr
    ⟨(j.residueFieldMap y).hom.injective, hs⟩
  refine ⟨Spec.map (inv (j.residueFieldMap y) ≫ φ) ≫ Y.fromSpecResidueField y, ?_⟩
  rw [Category.assoc, ← Scheme.Hom.SpecMap_residueFieldMap_fromSpecResidueField,
    ← Spec.map_comp_assoc, IsIso.hom_inv_id_assoc]

def frobeniusFixedField (k Ω : Type) [Field k] [Fintype k] [Field Ω] [Algebra k Ω] (m : ℕ) :
    IntermediateField k Ω :=
  { ((FiniteField.frobeniusAlgHom k Ω ^ m : Ω →ₐ[k] Ω) : Ω →+* Ω).eqLocusField (RingHom.id Ω) with
    algebraMap_mem' := fun c => (FiniteField.frobeniusAlgHom k Ω ^ m).commutes c }

lemma mem_frobenius_fixed_field_iff {k Ω : Type} [Field k] [Fintype k] [Field Ω] [Algebra k Ω] {m : ℕ} {x : Ω} :
    x ∈ frobeniusFixedField k Ω m ↔ x ^ (Fintype.card k ^ m) = x := by
  change (FiniteField.frobeniusAlgHom k Ω ^ m) x = x ↔ _
  simp only [AlgHom.coe_pow, FiniteField.coe_frobeniusAlgHom, pow_iterate]

lemma mem_valuation_ring_of_pow_eq_self {Ω : Type} [Field Ω] (O : ValuationSubring Ω) {N : ℕ} (hN : 2 ≤ N) {x : Ω}
    (hx : x ^ N = x) : x ∈ O := by
  obtain ⟨n, rfl⟩ : ∃ n, N = n + 2 := ⟨N - 2, by omega⟩
  rcases O.mem_or_inv_mem x with h | h
  · exact h
  by_cases h0 : x = 0
  · rw [h0]; exact O.zero_mem
  have h1 : x * x ^ n = 1 := by
    apply mul_right_cancel₀ h0
    rw [← _root_.pow_succ', _root_.one_mul, ← _root_.pow_succ, hx]
  have h2 : x = x⁻¹ ^ n := by
    rw [inv_pow]; exact eq_inv_of_mul_eq_one_left h1
  rw [h2]
  exact O.pow_mem h n

lemma algebraic_of_frobenius_fixed {k Ω : Type} [Field k] [Fintype k] [Field Ω] [Algebra k Ω] {m : ℕ}
    (hm : 0 < m) {x : Ω} (hx : x ^ (Fintype.card k ^ m) = x) : IsAlgebraic k x :=
  ⟨Polynomial.X ^ Fintype.card k ^ m - Polynomial.X,
    FiniteField.X_pow_card_pow_sub_X_ne_zero k (by omega) Fintype.one_lt_card, by simp [hx]⟩

def restrict2 {k R Ω : Type} [Field k] [CommRing R] [Field Ω] [Algebra k R] [Algebra k Ω]
    (O : ValuationSubring Ω) [Algebra k O] (hk : ∀ c, (algebraMap k O c : Ω) = algebraMap k Ω c)
    (f : R →ₐ[k] Ω) (hf : ∀ y, f y ∈ O) : R →ₐ[k] O :=
  { f.toRingHom.codRestrict O hf with
    commutes' := fun c => Subtype.ext ((f.commutes c).trans (hk c).symm) }

end FrobeniusPointReduction

theorem frobenius_reduction_of_point_lift : FrobeniusReductionFromLift := by
  intro hLift2 k Ω _ _ _ _ B O hO
  let : Algebra k O := ((algebraMap k Ω).codRestrict O hO).toAlgebra
  have hConstantsIntegral : ∀ c, (algebraMap k O c : Ω) = algebraMap k Ω c := fun _ => rfl
  have : IsScalarTower k O Ω := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
  let : Algebra k (IsLocalRing.ResidueField O) :=
    ((IsLocalRing.residue O).comp (algebraMap k O)).toAlgebra
  let incl : O →ₐ[k] Ω := IsScalarTower.toAlgHom k O Ω
  let res : O →ₐ[k] IsLocalRing.ResidueField O :=
    { IsLocalRing.residue O with commutes' := fun _ => rfl }
  have hres : ∀ a b : O, res a = res b → (a : Ω) - b ∈ O.nonunits := fun a b h =>
    O.mem_nonunits_iff_exists_mem_maximalIdeal.mpr ⟨_, Ideal.Quotient.eq.mp h⟩
  have hb := hLift2 k O Ω B.toOver B.proper
  let E : (spec k O ⟶ B.toOver) ≃* (spec k Ω ⟶ B.toOver) :=
    MulEquiv.ofBijective (FrobeniusPointReduction.precompPointHom (specMap2 incl)) hb
  let ρ := (FrobeniusPointReduction.precompPointHom (specMap2 res)).comp E.symm.toMonoidHom
  have hρ : ∀ P, ρ P = specMap2 res ≫ E.symm P := fun _ => rfl
  have hE : ∀ P Q, E.symm P = Q ↔ P = specMap2 incl ≫ Q := fun P Q => E.symm_apply_eq
  refine ⟨ρ.ker, ?_, ?_⟩
  · intro σ τ Q hc
    have hQ : Q = specMap2 incl ≫ E.symm Q := (hE Q _).mp rfl
    have key : ∀ (σ' : Ω →ₐ[k] Ω) (h : ∀ y : O, σ'.comp incl y ∈ O),
        ρ (specMap2 σ' ≫ Q) = specMap2 (res.comp (FrobeniusPointReduction.restrict2 O hConstantsIntegral (σ'.comp incl) h)) ≫
          E.symm Q := by
      intro σ' h
      have h0 : σ'.comp incl = incl.comp (FrobeniusPointReduction.restrict2 O hConstantsIntegral (σ'.comp incl) h) :=
        AlgHom.ext fun _ => rfl
      have h1 : E.symm (specMap2 σ' ≫ Q) =
          specMap2 (FrobeniusPointReduction.restrict2 O hConstantsIntegral (σ'.comp incl) h) ≫ E.symm Q := by
        rw [hE]
        conv_lhs => rw [hQ]
        rw [← Category.assoc, FrobeniusPointReduction.specMap_comp_specMap, ← Category.assoc, FrobeniusPointReduction.specMap_comp_specMap]
        exact congr_arg (fun a => specMap2 a ≫ E.symm Q) h0
      rw [hρ, h1, ← Category.assoc, FrobeniusPointReduction.specMap_comp_specMap]
    have h2 : res.comp (FrobeniusPointReduction.restrict2 O hConstantsIntegral (σ.comp incl) fun y => (hc y y.2).1) =
        res.comp (FrobeniusPointReduction.restrict2 O hConstantsIntegral (τ.comp incl) fun y => (hc y y.2).2.1) := by
      ext y
      apply Ideal.Quotient.eq.mpr
      obtain ⟨_, hm⟩ := O.mem_nonunits_iff_exists_mem_maximalIdeal.mp (hc y y.2).2.2
      exact hm
    rw [MonoidHom.mem_ker, map_div, key σ (fun y => (hc y y.2).1), key τ (fun y => (hc y y.2).2.1),
      h2, div_self']
  · intro m c hm hc
    have hq : 2 ≤ Fintype.card k ^ m :=
      (Fintype.one_lt_card (α := k)).trans_le (Nat.le_self_pow (by omega) _)
    let L := FrobeniusPointReduction.frobeniusFixedField k Ω m
    have hIntegral10 : ∀ x : L, algebraMap L Ω x ∈ O := fun x =>
      FrobeniusPointReduction.mem_valuation_ring_of_pow_eq_self O hq (FrobeniusPointReduction.mem_frobenius_fixed_field_iff.mp x.2)
    let scalarEmbedding : L →ₐ[k] Ω := IsScalarTower.toAlgHom k L Ω
    let isAction_right : L →ₐ[k] O := FrobeniusPointReduction.restrict2 O hConstantsIntegral scalarEmbedding hIntegral10
    obtain ⟨⟨x, φ⟩, hx⟩ := (B.toOver.left.SpecToEquivOfField Ω).symm.surjective c.left
    simp only [Scheme.SpecToEquivOfField_symm_apply] at hx
    have hφ : ∀ t, φ t ∈ L := by
      have h1 : (Spec.map (CommRingCat.ofHom
          ((FiniteField.frobeniusAlgHom k Ω ^ m : Ω →ₐ[k] Ω) : Ω →+* Ω)) ≫ Spec.map φ) ≫
            B.toOver.left.fromSpecResidueField x =
          Spec.map φ ≫ B.toOver.left.fromSpecResidueField x := by
        rw [Category.assoc, hx]
        exact congr_arg (fun f => f.left) hc
      rw [← Spec.map_comp] at h1
      have h2 : (⟨x, φ ≫ CommRingCat.ofHom
          ((FiniteField.frobeniusAlgHom k Ω ^ m : Ω →ₐ[k] Ω) : Ω →+* Ω)⟩ :
            Σ x, B.toOver.left.residueField x ⟶ CommRingCat.of Ω) = ⟨x, φ⟩ :=
        (B.toOver.left.SpecToEquivOfField Ω).symm.injective h1
      obtain ⟨_, he⟩ := Scheme.SpecToEquivOfField_eq_iff.mp h2
      intro t
      have h3 := congr_arg (fun q => q.hom t) he
      simp only [Scheme.residueFieldCongr_refl, Iso.refl_hom, Category.id_comp,
        CommRingCat.hom_comp, RingHom.comp_apply, CommRingCat.hom_ofHom] at h3
      exact h3
    let inducedMap3 : B.toOver.left.residueField x ⟶ CommRingCat.of L :=
      CommRingCat.ofHom (φ.hom.codRestrict L hφ)
    have hInjective5 : inducedMap3 ≫ CommRingCat.ofHom scalarEmbedding.toRingHom = φ := by ext t; rfl
    let specPoint : Spec (.of L) ⟶ B.toOver.left := Spec.map inducedMap3 ≫ B.toOver.left.fromSpecResidueField x
    have hDNonneg2 : Spec.map (CommRingCat.ofHom scalarEmbedding.toRingHom) ≫ specPoint = c.left := by
      rw [← hx, ← Category.assoc, ← Spec.map_comp, hInjective5]
    have hOver : specPoint ≫ B.toOver.hom = (spec k L).hom := by
      apply FrobeniusPointReduction.field_point_ext_of_base_change (CommRingCat.ofHom scalarEmbedding.toRingHom)
      rw [← Category.assoc, hDNonneg2, Over.w c]
      change Spec.map (CommRingCat.ofHom (algebraMap k Ω)) = Spec.map (CommRingCat.ofHom
        scalarEmbedding.toRingHom) ≫ Spec.map (CommRingCat.ofHom (algebraMap k L))
      rw [← Spec.map_comp]
      rfl
    let c1_2 : spec k L ⟶ B.toOver := Over.homMk specPoint hOver
    have hcLarge : specMap2 scalarEmbedding ≫ c1_2 = c := Over.OverMorphism.ext hDNonneg2
    have hComponent : E.symm c = specMap2 isAction_right ≫ c1_2 := by
      rw [hE]
      conv_lhs => rw [← hcLarge]
      rw [← Category.assoc, FrobeniusPointReduction.specMap_comp_specMap]
      rfl
    have hCoe : ρ c = specMap2 (res.comp isAction_right) ≫ c1_2 := by
      rw [hρ, hComponent, ← Category.assoc, FrobeniusPointReduction.specMap_comp_specMap]
    refine ⟨fun hLeading => ?_, fun R _ _ j f hj hf hN => ?_⟩
    · rw [MonoidHom.mem_ker, hCoe] at hLeading
      have h1 : c1_2 = 1 := by
        apply Over.OverMorphism.ext
        apply FrobeniusPointReduction.field_point_ext_of_base_change (CommRingCat.ofHom (res.comp isAction_right).toRingHom)
        exact congr_arg (fun f => f.left) (hLeading.trans (MonObj.comp_one (specMap2 (res.comp isAction_right))).symm)
      rw [← hcLarge, h1, MonObj.comp_one]
    · have hj' : IsPreimmersion j.left := hj.toIsPreimmersion
      let succRename : R →ₐ[k] O := FrobeniusPointReduction.restrict2 O hConstantsIntegral f hf
      have hESpec : E.symm (specMap2 f ≫ j) = specMap2 succRename ≫ j := by
        rw [hE, ← Category.assoc, FrobeniusPointReduction.specMap_comp_specMap]
        rfl
      rw [MonoidHom.mem_ker, map_div, div_eq_one, hCoe, hρ, hESpec, ← Category.assoc,
        FrobeniusPointReduction.specMap_comp_specMap] at hN
      have hN' := congr_arg (fun f => f.left) hN
      simp only [Over.comp_left] at hN'
      obtain ⟨b, hb⟩ := FrobeniusPointReduction.descend_point_through_preimmersion j.left specPoint (CommRingCat.ofHom (res.comp isAction_right).toRingHom)
        (Spec.map (CommRingCat.ofHom (res.comp succRename).toRingHom)) hN'.symm
      obtain ⟨h, rfl⟩ := Spec.map_surjective b
      have hk : CommRingCat.ofHom (algebraMap k R) ≫ h = CommRingCat.ofHom (algebraMap k L) := by
        apply Spec.map_injective
        rw [Spec.map_comp]
        have h1 : j.left ≫ B.toOver.hom = Spec.map (CommRingCat.ofHom (algebraMap k R)) := Over.w j
        rw [← h1, ← Category.assoc, hb]
        exact hOver
      let perm2 : R →ₐ[k] L := { h.hom with commutes' := fun c => congr_arg (fun q => q.hom c) hk }
      have hgSpec : specMap2 perm2 ≫ j = c1_2 := Over.OverMorphism.ext hb
      refine ⟨scalarEmbedding.comp perm2, ?_, fun y => ⟨?_, ?_⟩⟩
      · rw [← FrobeniusPointReduction.specMap_comp_specMap, Category.assoc, hgSpec, hcLarge]
      · exact FrobeniusPointReduction.algebraic_of_frobenius_fixed hm (FrobeniusPointReduction.mem_frobenius_fixed_field_iff.mp (perm2 y).2)
      · have h2 : Spec.map (CommRingCat.ofHom (res.comp succRename).toRingHom) =
            Spec.map (h ≫ CommRingCat.ofHom (res.comp isAction_right).toRingHom) := by
          rw [Spec.map_comp]
          apply (cancel_mono j.left).mp
          rw [Category.assoc, hb]
          exact hN'
        exact hres (succRename y) (isAction_right (perm2 y)) (congr_arg (fun q => q.hom y) (Spec.map_injective h2))

end ArithmeticCore.AbelianHeights2.ArtinSchreier
