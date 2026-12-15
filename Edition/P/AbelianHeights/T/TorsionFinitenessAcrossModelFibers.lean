/- Reading edition
Transfers torsion finiteness through field base change and combines fiberwise hypotheses
to bound torsion points of group models over rings of integers.
-/

import P.AbelianHeights.T.TorsionFinitenessReductions

noncomputable section

namespace ArithmeticCore.AbelianHeights2.ArtinSchreier

open CategoryTheory AlgebraicGeometry Limits MonObj Function NumberField Neron2

namespace model_torsion_of_fiberwise_finiteness

instance instCommMonObjBaseChangeGroup {R S : Type} [CommRing R] [CommRing S] (e : R →+* S)
    (G : GroupScheme2 R) [IsCommMonObj G.X] : IsCommMonObj (baseChange2 e G).X :=
  ((Over.pullback (Spec.map (CommRingCat.ofHom e))).mapCommMon.obj (CommMon.mk G.X)).comm

lemma finite_type_base_change_group {R S : Type} [CommRing R] [CommRing S] (e : R →+* S)
    (G : GroupScheme2 R) (h : IsFiniteTypeQuasiCompact G.X) : IsFiniteTypeQuasiCompact (baseChange2 e G).X := by
  obtain ⟨h₁, h₂⟩ := h
  exact ⟨inferInstanceAs (LocallyOfFiniteType (pullback.snd G.X.hom _)),
    inferInstanceAs (QuasiCompact (pullback.snd G.X.hom _))⟩

lemma finite_torsion_of_base_change (bp : BaseChangePointsEquiv) {R : Type} [CommRing R] (G : GroupScheme2 R)
    (k : Type) [Field k] (e : R →+* k) (n : ℕ) (hT : HasFiniteTorsionPoints (baseChange2 e G) n)
    (Ω : Type) [Field Ω] (liftMap : R →+* Ω) (ψ : k →+* Ω) (h : ψ.comp e = liftMap) :
    {P : Over.mk (Spec.map (CommRingCat.ofHom liftMap)) ⟶ G.X | P ^ n = 1}.Finite := by
  subst h
  let := ψ.toAlgebra
  obtain ⟨φ, -⟩ := bp R k e G (Spec (.of Ω)) (Spec.map (CommRingCat.ofHom ψ))
    (Spec.map (CommRingCat.ofHom (ψ.comp e))) (by rw [CommRingCat.ofHom_comp, Spec.map_comp])
  refine ((hT Ω).image φ).subset ?_
  intro P hP
  refine ⟨φ.symm P, ?_, by simp⟩
  simp only [Set.mem_ofPred_eq] at hP ⊢
  rw [← map_pow, hP, map_one]

lemma finite_torsion_over_number_ring (bp : BaseChangePointsEquiv) (pt : TorsionFinitenessPrimeToCharacteristic) (exists_finite_type_of_affine : SemiabelianTorsionFinite) {K : Type} [Field K]
    [NumberField K] (G : GroupScheme2 (𝓞 K)) [IsCommMonObj G.X] (hG : IsFiniteTypeQuasiCompact G.X)
    (hFiberSum : ∀ (κ : Type) [Field κ] (e : 𝓞 K →+* κ), Surjective e →
      HasSemiabelianComponent2 (baseChange2 e G))
    (n : ℕ) (hn : 0 < n) (Ω : Type) [Field Ω] (q : Spec (.of Ω) ⟶ Spec (.of (𝓞 K))) :
    {P : Over.mk q ⟶ G.X | P ^ n = 1}.Finite := by
  obtain ⟨ψ, rfl⟩ : ∃ ψ : 𝓞 K →+* Ω, Spec.map (CommRingCat.ofHom ψ) = q :=
    ⟨(Spec.preimage q).hom, by simp⟩
  by_cases h0 : RingHom.ker ψ = ⊥
  · have hψ : Injective ψ := (RingHom.injective_iff_ker_eq_bot ψ).mpr h0
    refine finite_torsion_of_base_change bp G K (algebraMap (𝓞 K) K) n ?_ Ω ψ (IsFractionRing.lift hψ)
      (RingHom.ext fun x => IsFractionRing.lift_algebraMap hψ x)
    exact pt K _ n (finite_type_base_change_group _ G hG) (by exact_mod_cast hn.ne')
  · have hmax : (RingHom.ker ψ).IsMaximal := (RingHom.ker_isPrime ψ).isMaximal h0
    let := Ideal.Quotient.field (RingHom.ker ψ)
    let e := Ideal.Quotient.mk (RingHom.ker ψ)
    refine finite_torsion_of_base_change bp G (𝓞 K ⧸ RingHom.ker ψ) e n ?_ Ω ψ
      (Ideal.Quotient.lift _ ψ fun a ha => (RingHom.mem_ker).mp ha)
      (Ideal.Quotient.lift_comp_mk (RingHom.ker ψ) ψ _)
    exact exists_finite_type_of_affine _ _ n (finite_type_base_change_group _ G hG) (hFiberSum _ e Ideal.Quotient.mk_surjective)
      hn.ne'

end model_torsion_of_fiberwise_finiteness

open model_torsion_of_fiberwise_finiteness in
theorem model_torsion_of_fiberwise_finiteness : SemistableBoundReduction := by
  intro bp pt exists_finite_type_of_affine lc qp K _ _ A 𝒩 ⟨law, hDistEq, hFiberSum⟩
  obtain ⟨hcomm, hgen⟩ := lc K (𝓞 K) A 𝒩 law (IsFractionRing.injective (𝓞 K) K) hDistEq
  have hft : IsFiniteTypeQuasiCompact (Over.mk 𝒩.hom) := by
    have := 𝒩.smooth
    have := 𝒩.algInst2
    exact ⟨inferInstanceAs (LocallyOfFiniteType 𝒩.hom), inferInstanceAs (QuasiCompact 𝒩.hom)⟩
  refine ⟨?_, fun n hn => ⟨(𝟙 (Over.mk 𝒩.hom) ^ n).left, ?_, Over.w _, hgen n⟩⟩
  · have h : (η[Over.mk 𝒩.hom]).left ≫ 𝒩.hom = 𝟙 _ := Over.w η[Over.mk 𝒩.hom]
    have : AlgebraicGeometry.Surjective ((η[Over.mk 𝒩.hom]).left ≫ 𝒩.hom) := by
      rw [h]; infer_instance
    exact AlgebraicGeometry.Surjective.of_comp (η[Over.mk 𝒩.hom]).left 𝒩.hom
  · set f := 𝟙 (Over.mk 𝒩.hom) ^ n
    have hfl : f.left ≫ 𝒩.hom = 𝒩.hom := Over.w f
    refine qp _ _ f.left ?_ ?_
    · have : LocallyOfFiniteType (f.left ≫ 𝒩.hom) := by rw [hfl]; exact hft.1
      exact locallyOfFiniteType_of_comp f.left 𝒩.hom
    intro Ω _ Q
    have hT := finite_torsion_over_number_ring bp pt exists_finite_type_of_affine (Grp.mk (Over.mk 𝒩.hom)) hft hFiberSum n hn Ω (Q ≫ 𝒩.hom)
    by_cases hNonzero : {P | P ≫ f.left = Q}.Nonempty
    swap
    · rw [Set.not_nonempty_iff_eq_empty.mp hNonzero]; exact Set.finite_empty
    obtain ⟨P₀, hP₀ : P₀ ≫ f.left = Q⟩ := hNonzero
    have hOver : ∀ P : Spec (.of Ω) ⟶ 𝒩.left, P ≫ f.left = Q → P ≫ 𝒩.hom = Q ≫ 𝒩.hom :=
      fun P hP => by rw [← hP, Category.assoc, hfl]
    let newPoint : ∀ P : Spec (.of Ω) ⟶ 𝒩.left, P ≫ f.left = Q →
        (Over.mk (Q ≫ 𝒩.hom) ⟶ Over.mk 𝒩.hom) := fun P hP => Over.homMk P (hOver P hP)
    have hPowBound8 : ∀ P hP, newPoint P hP ^ n = Over.homMk Q rfl := by
      intro P hP
      calc newPoint P hP ^ n = (newPoint P hP ≫ 𝟙 _) ^ n := by rw [Category.comp_id]
        _ = newPoint P hP ≫ f := (MonObj.comp_pow _ _ _).symm
        _ = Over.homMk Q rfl := by ext; simpa [newPoint] using hP
    have := hT.to_subtype
    refine Set.finite_coe_iff.mp (Finite.of_injective
      (fun P : {P | P ≫ f.left = Q} =>
        (⟨newPoint P.1 P.2 / newPoint P₀ hP₀, by
          simp only [Set.mem_ofPred_eq]; rw [div_pow, hPowBound8 P.1 P.2, hPowBound8 P₀ hP₀, div_self']⟩ :
          {R : Over.mk (Q ≫ 𝒩.hom) ⟶ (Grp.mk (Over.mk 𝒩.hom)).X | R ^ n = 1})) ?_)
    intro a b hab
    have h := congrArg (fun R => (R.1 * newPoint P₀ hP₀).left) hab
    simp only [div_mul_cancel] at h
    exact Subtype.ext h

end ArithmeticCore.AbelianHeights2.ArtinSchreier
