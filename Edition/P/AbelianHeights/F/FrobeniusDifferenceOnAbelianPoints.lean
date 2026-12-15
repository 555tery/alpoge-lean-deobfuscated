/- Reading edition
Combines naturality of iterated Frobenius, descent along injective ring maps, and
valuation ring containment of fixed elements in an argument about abelian variety points.
-/

import P.AbelianHeights.T.TorsionFinitenessReductions

noncomputable section

namespace ArithmeticCore.AbelianHeights2.ArtinSchreier

open CategoryTheory AlgebraicGeometry Limits MonObj Function NumberField Neron2

namespace Lang2

variable {k : Type} [Field k]

lemma specMap_comp_specMap3 {R S T : Type} [CommRing R] [CommRing S] [CommRing T] [Algebra k R]
    [Algebra k S] [Algebra k T] (φ : R →ₐ[k] S) (ψ : S →ₐ[k] T) :
    specMap2 ψ ≫ specMap2 φ = specMap2 (ψ.comp φ) := by
  apply Over.OverMorphism.ext
  simp only [specMap2, Over.comp_left, Over.homMk_left, ← Spec.map_comp, ← CommRingCat.ofHom_comp]
  rfl

lemma iterate_frobenius_naturality [Fintype k] {R S : Type} [CommRing R] [CommRing S] [Algebra k R] [Algebra k S]
    (ψ : R →ₐ[k] S) (m : ℕ) : specFrobeniusPow k S m ≫ specMap2 ψ = specMap2 ψ ≫ specFrobeniusPow k R m := by
  rw [specFrobeniusPow, specFrobeniusPow, specMap_comp_specMap3, specMap_comp_specMap3]
  congr 1
  ext a
  simp only [AlgHom.comp_apply]
  induction m generalizing a with
  | zero => simp
  | succ n ih =>
    simp only [_root_.pow_succ, AlgHom.mul_apply, FiniteField.frobeniusAlgHom_apply, ← map_pow, ih]

lemma spec_map_eq_of_injective_postcomp {A L R : Type} [CommRing A] [CommRing L] [CommRing R] (i : A →+* L)
    (hi : Injective i) (t : Spec (.of A) ⟶ Spec (.of R)) (a : R →+* A)
    (h : Spec.map (CommRingCat.ofHom i) ≫ t = Spec.map (CommRingCat.ofHom (i.comp a))) :
    t = Spec.map (CommRingCat.ofHom a) := by
  rw [← Spec.map_preimage t] at h ⊢
  rw [← Spec.map_comp, Spec.map_inj] at h
  rw [Spec.map_inj]
  ext r
  apply hi
  have := congr_arg (fun φ => φ.hom r) h
  simpa using this

lemma mem_of_pow_eq_self {K : Type} [Field K] (O : ValuationSubring K) (y : K) (q : ℕ) (hq : 2 ≤ q)
    (h : y ^ q = y) : y ∈ O := by
  rcases O.mem_or_inv_mem y with hy | hy
  · exact hy
  · by_cases h0 : y = 0
    · rw [h0]; exact zero_mem O
    · have h2 : y * y ^ (q - 2) = 1 := by
        have h3 : y ^ (q - 2) * y * y = 1 * y := by
          rw [_root_.one_mul, ← _root_.pow_succ, ← _root_.pow_succ]
          convert h using 2
          omega
        rw [_root_.mul_comm]; exact mul_right_cancel₀ h0 h3
      rw [eq_inv_of_mul_eq_one_left h2, ← _root_.inv_pow]
      exact pow_mem hy _

end Lang2

open Lang2 in
theorem frobenius_difference_of_generic_point : LangReduction := by
  intro extension7 hLift2 hRepr2 k Ω _ _ _ _ _ B m P hm
  let X := B.toOver.left
  have hx : X.fromSpecStalk (genericPoint X) ≫ B.toOver.hom =
      Spec.map (CommRingCat.ofHom (algebraMap k B.functionField2)) := by
    have h1 := AlgebraicGeometry.toSpecΓ_SpecMap_ΓSpecIso_inv (CommRingCat.of k)
    calc X.fromSpecStalk _ ≫ B.toOver.hom
        = X.fromSpecStalk _ ≫ B.toOver.hom ≫ (Spec (.of k)).toSpecΓ ≫
            Spec.map (Scheme.ΓSpecIso _).inv := by rw [h1, Category.comp_id]
      _ = _ := by
        rw [Scheme.toSpecΓ_naturality_assoc, Scheme.fromSpecStalk_toSpecΓ_assoc, ← Spec.map_comp,
          ← Spec.map_comp]
        rfl
  let x : spec k B.functionField2 ⟶ B.toOver := Over.homMk (X.fromSpecStalk (genericPoint X)) hx
  obtain ⟨j, hj⟩ := hRepr2 k B m x hm rfl

  obtain ⟨x0, hAtZero3, hP⟩ : ∃ (x0 : X) (hAtZero3 : X.presheaf.stalk x0 ⟶ CommRingCat.of Ω),
      Spec.map hAtZero3 ≫ X.fromSpecStalk x0 = P.left :=
    ⟨_, _, Scheme.Spec_stalkClosedPointTo_fromSpecStalk P.left⟩
  let i : X.presheaf.stalk x0 →+* B.functionField2 :=
    algebraMap (X.presheaf.stalk x0) X.functionField
  have hi : Injective i := IsFractionRing.injective (X.presheaf.stalk x0) X.functionField
  have hiS : Spec.map (CommRingCat.ofHom i) ≫ X.fromSpecStalk x0 =
      X.fromSpecStalk (genericPoint X) :=
    Scheme.SpecMap_stalkSpecializes_fromSpecStalk (genericPoint_specializes x0)
  obtain ⟨O, e, hO, he⟩ := extension7 (X.presheaf.stalk x0) B.functionField2 Ω (j.toRingHom.comp i)
    hAtZero3.hom (j.toRingHom.injective.comp hi)
  have hk : ∀ c : k, algebraMap k B.functionField2 c ∈ O := fun c =>
    mem_of_pow_eq_self O _ (Fintype.card k) Fintype.one_lt_card
      (by rw [← map_pow, FiniteField.pow_card])
  let _ : Algebra k O := ((algebraMap k B.functionField2).codRestrict O hk).toAlgebra
  have _ : IsScalarTower k O B.functionField2 := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
  obtain ⟨guardedPhi, hxt⟩ := (hLift2 k O B.functionField2 B.toOver B.proper).2 x
  let g : X.presheaf.stalk x0 →+* O := (j.toRingHom.comp i).codRestrict O hO
  have hgi : CommRingCat.ofHom g ≫ CommRingCat.ofHom (algebraMap O B.functionField2) =
      CommRingCat.ofHom i ≫ CommRingCat.ofHom (j : B.functionField2 →+* B.functionField2) := by
    ext a; rfl
  have hz : Spec.map (CommRingCat.ofHom g) ≫ X.fromSpecStalk x0 ≫ B.toOver.hom =
      Spec.map (CommRingCat.ofHom (algebraMap k O)) := by
    apply spec_map_eq_of_injective_postcomp (algebraMap O B.functionField2) Subtype.val_injective
    rw [← Spec.map_comp_assoc, hgi, Spec.map_comp_assoc, reassoc_of% hiS, hx, ← Spec.map_comp,
      ← CommRingCat.ofHom_comp]
    congr 2
    ext c
    exact j.commutes c

  let z : spec k O ⟶ B.toOver :=
    Over.homMk (Spec.map (CommRingCat.ofHom g) ≫ X.fromSpecStalk x0)
      ((Category.assoc _ _ _).trans hz)
  have hPz : Spec.map (CommRingCat.ofHom e) ≫ Spec.map (CommRingCat.ofHom g) ≫ X.fromSpecStalk x0 =
      P.left := by
    rw [← Spec.map_comp_assoc, ← hP]
    congr 2
    ext a
    exact he a
  have heBound2 : ∀ c, e (algebraMap k O c) = algebraMap k Ω c := by
    have h1 : Spec.map (CommRingCat.ofHom e) ≫ Spec.map (CommRingCat.ofHom (algebraMap k O)) =
        Spec.map (CommRingCat.ofHom (algebraMap k Ω)) := by
      calc _ = (Spec.map (CommRingCat.ofHom e) ≫ Spec.map (CommRingCat.ofHom g) ≫
            X.fromSpecStalk x0) ≫ B.toOver.hom := by rw [← hz]; simp only [Category.assoc]
        _ = _ := by rw [hPz]; exact Over.w P
    rw [← Spec.map_comp, Spec.map_inj] at h1
    intro c
    exact congr_arg (fun φ => φ.hom c) h1
  let e' : O →ₐ[k] Ω := { e with commutes' := heBound2 }
  have hxAux8 : specMap2 (IsScalarTower.toAlgHom k O B.functionField2) ≫ guardedPhi = x := hxt
  have hKPow : specMap2 (IsScalarTower.toAlgHom k O B.functionField2) ≫ z = specMap2 j ≫ x := by
    apply Over.OverMorphism.ext
    show Spec.map (CommRingCat.ofHom (algebraMap O B.functionField2)) ≫
        Spec.map (CommRingCat.ofHom g) ≫ X.fromSpecStalk x0 =
      Spec.map (CommRingCat.ofHom (j : B.functionField2 →+* B.functionField2)) ≫
        X.fromSpecStalk (genericPoint X)
    rw [← hiS, ← Spec.map_comp_assoc, ← Spec.map_comp_assoc, hgi]
  have E2 : specMap2 e' ≫ z = P := Over.OverMorphism.ext hPz
  have GeometricPointStabilizers : specFrobeniusPow k O m ≫ guardedPhi = z * guardedPhi := by
    apply (hLift2 k O B.functionField2 B.toOver B.proper).1
    show specMap2 (IsScalarTower.toAlgHom k O B.functionField2) ≫ specFrobeniusPow k O m ≫ guardedPhi =
      specMap2 (IsScalarTower.toAlgHom k O B.functionField2) ≫ (z * guardedPhi)
    rw [← Category.assoc, ← iterate_frobenius_naturality, Category.assoc, hxAux8, hj, MonObj.comp_mul, hKPow, hxAux8]
  refine ⟨specMap2 e' ≫ guardedPhi, ?_⟩
  rw [← Category.assoc, iterate_frobenius_naturality, Category.assoc, GeometricPointStabilizers, MonObj.comp_mul, E2]

end ArithmeticCore.AbelianHeights2.ArtinSchreier
