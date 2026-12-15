/- Reading edition
Defines the ring map from polynomials over affine M-space into functions on affine
(M+n)-space, proves it surjective, and computes kernels of induced closed embeddings into
larger affine spaces.
-/

import Mathlib
import R.AdditionalResults.B.BlowupUniversalPropertyBasics
import R.AdditionalResults.B.BlowupAndBoundaryRestrictionHypotheses
import R.AdditionalResults.A.AffineSpaceCoordinateExtensions
import R.AdditionalResults.E.ExtendedAffineSpaceEmbedding
import R.AdditionalResults.A.AffineSpaceCoordinateProducts
import R.AdditionalResults.F.FunctorialResolutionByBlowupTowers

universe u

open CategoryTheory AlgebraicGeometry TopologicalSpace

noncomputable section

namespace SchemeGeometry

def substRingHom (k : Type u) [Field k] (M n : ℕ) :
    MvPolynomial (Fin n) Γ(affineSpaceOverField k (ULift.{u} (Fin M)), ⊤) →+*
      Γ(affineSpaceOverField k (ULift.{u} (Fin M ⊕ Fin n)), ⊤) :=
  MvPolynomial.eval₂Hom ((affineSumLeftProjection k M n).appTop).hom
    (fun i : Fin n =>
      AffineSpace.coord (Spec (CommRingCat.of k))
        (ULift.up (Sum.inr i) : ULift.{u} (Fin M ⊕ Fin n)))

@[simp]
theorem subst_ring_hom_C (k : Type u) [Field k] (M n : ℕ)
    (t : Γ(affineSpaceOverField k (ULift.{u} (Fin M)), ⊤)) :
    substRingHom k M n (MvPolynomial.C t) = (affineSumLeftProjection k M n).appTop t := by
  simp [substRingHom]

@[simp]
theorem subst_ring_hom_X (k : Type u) [Field k] (M n : ℕ) (i : Fin n) :
    substRingHom k M n (MvPolynomial.X i) =
      AffineSpace.coord (Spec (CommRingCat.of k))
        (ULift.up (Sum.inr i) : ULift.{u} (Fin M ⊕ Fin n)) := by
  simp [substRingHom]

private theorem comp_app_top_apply {X Y Z : Scheme.{u}} (f : X ⟶ Y) (g : Y ⟶ Z) (t : Γ(Z, ⊤)) :
    (f ≫ g).appTop t = f.appTop (g.appTop t) := rfl

private theorem id_app_top_apply (X : Scheme.{u}) (t : Γ(X, ⊤)) :
    (𝟙 X : X ⟶ X).appTop t = t := by simp

theorem embed_appTop_subst_ring_hom (k : Type u) [Field k] (A : Scheme.{u})
    [AlgebraicGeometry.IsAffine A] (ambientMap2 : A ⟶ Spec (CommRingCat.of k)) (M : ℕ)
    (e : A ⟶ affineSpaceOverField k (ULift.{u} (Fin M))) {B' : CommRingCat.{u}}
    (σ : Γ(A, ⊤) ⟶ B') (n : ℕ) (b : Fin n → B')
    (he : e ≫ affineSpaceProjection k (ULift.{u} (Fin M)) = ambientMap2)
    (p : MvPolynomial (Fin n) Γ(affineSpaceOverField k (ULift.{u} (Fin M)), ⊤)) :
    (extendedEmbedding k A ambientMap2 M e σ n b).appTop (substRingHom k M n p) =
      (Scheme.ΓSpecIso B').inv
        (MvPolynomial.eval₂ σ.hom b (MvPolynomial.map (e.appTop).hom p)) := by
  induction p using MvPolynomial.induction_on with
  | C a =>
      have h1 : (extendedEmbedding k A ambientMap2 M e σ n b).appTop ((affineSumLeftProjection k M n).appTop a)
          = (Scheme.ΓSpecIso B').inv (σ (e.appTop a)) := by
        rw [← comp_app_top_apply, extendedEmbedding_comp_sumLeft k A ambientMap2 M e σ n b he,
          comp_app_top_apply, specToAffine_appTop]
      rw [subst_ring_hom_C, h1]
      simp
  | add p q hp hq =>
      simp only [map_add, MvPolynomial.eval₂_add, hp, hq]
  | mul_X p i hp =>
      simp only [map_mul, MvPolynomial.eval₂_mul, subst_ring_hom_X, hp,
        extendedEmbedding_coord_inr, MvPolynomial.map_X, MvPolynomial.eval₂_X]

private theorem closed_immersion_appTop_surjective {X Y : Scheme.{u}}
    (f : X ⟶ Y) [AlgebraicGeometry.IsAffine Y] [AlgebraicGeometry.IsClosedImmersion f] :
    Function.Surjective ⇑((f.appTop).hom) :=
  (AlgebraicGeometry.IsClosedImmersion.isAffine_surjective_of_isAffine (f := f)).2

private theorem appTop_ext {X Y : Scheme.{u}} {f g : X ⟶ Y}
    (h : ∀ t : Γ(Y, ⊤), f.appTop t = g.appTop t) : f.appTop = g.appTop := by
  ext t
  exact h t

private theorem spec_map_appTop_gamma_inv {R S : CommRingCat.{u}} (f : R ⟶ S) (r : R) :
    (Spec.map f).appTop ((Scheme.ΓSpecIso R).inv r) = (Scheme.ΓSpecIso S).inv (f r) := by
  have h := congrArg (fun m : R ⟶ Γ(Spec S, ⊤) => CommRingCat.Hom.hom m r)
    (Scheme.ΓSpecIso_inv_naturality f)
  simp only [CommRingCat.hom_comp, RingHom.comp_apply] at h
  exact h.symm

private def polyRingCat (k : Type u) [Field k] (M n : ℕ) : CommRingCat.{u} :=
  CommRingCat.of (MvPolynomial (Fin n) Γ(affineSpaceOverField k (ULift.{u} (Fin M)), ⊤))

private def constantsHom (k : Type u) [Field k] (M n : ℕ) :
    Γ(affineSpaceOverField k (ULift.{u} (Fin M)), ⊤) ⟶ polyRingCat k M n :=
  CommRingCat.ofHom
    (MvPolynomial.C :
      Γ(affineSpaceOverField k (ULift.{u} (Fin M)), ⊤) →+*
        MvPolynomial (Fin n) Γ(affineSpaceOverField k (ULift.{u} (Fin M)), ⊤))

private theorem constants_hom_apply (k : Type u) [Field k] (M n : ℕ)
    (t : Γ(affineSpaceOverField k (ULift.{u} (Fin M)), ⊤)) :
    constantsHom k M n t = MvPolynomial.C t := rfl

private def polyVars (k : Type u) [Field k] (M n : ℕ) : Fin n → polyRingCat k M n :=
  fun i => MvPolynomial.X i

private def polySpecToAffine (k : Type u) [Field k] (M n : ℕ) :
    Spec (polyRingCat k M n) ⟶ affineSpaceOverField k (ULift.{u} (Fin M ⊕ Fin n)) :=
  extendedEmbedding k (affineSpaceOverField k (ULift.{u} (Fin M)))
    (affineSpaceProjection k (ULift.{u} (Fin M))) M (𝟙 _) (constantsHom k M n) n (polyVars k M n)

private def affineToPolySpec (k : Type u) [Field k] (M n : ℕ) :
    affineSpaceOverField k (ULift.{u} (Fin M ⊕ Fin n)) ⟶ Spec (polyRingCat k M n) :=
  (affineSpaceOverField k (ULift.{u} (Fin M ⊕ Fin n))).isoSpec.hom ≫
    Spec.map (CommRingCat.ofHom (substRingHom k M n))

private theorem poly_spec_to_affine_proj (k : Type u) [Field k] (M n : ℕ) :
    polySpecToAffine k M n ≫ affineSpaceProjection k (ULift.{u} (Fin M ⊕ Fin n)) =
      specToAffine (affineSpaceOverField k (ULift.{u} (Fin M))) (constantsHom k M n) ≫
        affineSpaceProjection k (ULift.{u} (Fin M)) :=
  extendedEmbedding_comp_projection k (affineSpaceOverField k (ULift.{u} (Fin M)))
    (affineSpaceProjection k (ULift.{u} (Fin M))) M (𝟙 _) (constantsHom k M n) n (polyVars k M n)

private theorem poly_spec_to_affine_coord_inl (k : Type u) [Field k] (M n : ℕ) (a : Fin M) :
    (polySpecToAffine k M n).appTop
        (AffineSpace.coord (Spec (CommRingCat.of k))
          (ULift.up (Sum.inl a) : ULift.{u} (Fin M ⊕ Fin n))) =
      (Scheme.ΓSpecIso (polyRingCat k M n)).inv
        (MvPolynomial.C (AffineSpace.coord (Spec (CommRingCat.of k)) (ULift.up a))) := by
  have h := extendedEmbedding_coord_inl k (affineSpaceOverField k (ULift.{u} (Fin M)))
    (affineSpaceProjection k (ULift.{u} (Fin M))) M (𝟙 _) (constantsHom k M n) n (polyVars k M n) a
  rw [Category.comp_id, specToAffine_appTop] at h
  exact h

private theorem poly_spec_to_affine_coord_inr (k : Type u) [Field k] (M n : ℕ) (j : Fin n) :
    (polySpecToAffine k M n).appTop
        (AffineSpace.coord (Spec (CommRingCat.of k))
          (ULift.up (Sum.inr j) : ULift.{u} (Fin M ⊕ Fin n))) =
      (Scheme.ΓSpecIso (polyRingCat k M n)).inv (MvPolynomial.X j) :=
  extendedEmbedding_coord_inr k (affineSpaceOverField k (ULift.{u} (Fin M)))
    (affineSpaceProjection k (ULift.{u} (Fin M))) M (𝟙 _) (constantsHom k M n) n (polyVars k M n) j

private theorem affine_to_poly_spec_appTop (k : Type u) [Field k] (M n : ℕ)
    (r : MvPolynomial (Fin n) Γ(affineSpaceOverField k (ULift.{u} (Fin M)), ⊤)) :
    (affineToPolySpec k M n).appTop ((Scheme.ΓSpecIso (polyRingCat k M n)).inv r) =
      substRingHom k M n r := by
  have h1 : (Spec.map (CommRingCat.ofHom (substRingHom k M n))).appTop
        ((Scheme.ΓSpecIso (polyRingCat k M n)).inv r) =
      (Scheme.ΓSpecIso Γ(affineSpaceOverField k (ULift.{u} (Fin M ⊕ Fin n)), ⊤)).inv
        (substRingHom k M n r) :=
    spec_map_appTop_gamma_inv (CommRingCat.ofHom (substRingHom k M n)) r
  have h2 : (affineToPolySpec k M n).appTop ((Scheme.ΓSpecIso (polyRingCat k M n)).inv r) =
      ((affineSpaceOverField k (ULift.{u} (Fin M ⊕ Fin n))).isoSpec.hom).appTop
        ((Spec.map (CommRingCat.ofHom (substRingHom k M n))).appTop
          ((Scheme.ΓSpecIso (polyRingCat k M n)).inv r)) := rfl
  rw [h2, h1]
  simp [Scheme.isoSpec_hom, Scheme.toSpecΓ_appTop]

private theorem subst_ring_hom_surjective (k : Type u) [Field k] (M n : ℕ) :
    Function.Surjective ⇑(substRingHom k M n) := by
  have hcomp : affineToPolySpec k M n ≫ polySpecToAffine k M n =
      𝟙 (affineSpaceOverField k (ULift.{u} (Fin M ⊕ Fin n))) := by
    refine AffineSpace.hom_ext ?_ ?_
    · apply AlgebraicGeometry.ext_of_isAffine
      apply appTop_ext
      intro t
      rw [Category.assoc, Category.id_comp, poly_spec_to_affine_proj, comp_app_top_apply,
        comp_app_top_apply, specToAffine_appTop, constants_hom_apply, affine_to_poly_spec_appTop,
        subst_ring_hom_C, ← comp_app_top_apply, left_projection_comp_structure]
    · rintro ⟨i⟩
      obtain a | j := i
      · rw [comp_app_top_apply, poly_spec_to_affine_coord_inl, affine_to_poly_spec_appTop, subst_ring_hom_C,
          left_projection_app_top_coord, id_app_top_apply]
      · rw [comp_app_top_apply, poly_spec_to_affine_coord_inr, affine_to_poly_spec_appTop, subst_ring_hom_X,
          id_app_top_apply]
  intro x
  refine ⟨(Scheme.ΓSpecIso (polyRingCat k M n)).hom ((polySpecToAffine k M n).appTop x), ?_⟩
  have hx : (affineToPolySpec k M n).appTop ((polySpecToAffine k M n).appTop x) = x := by
    rw [← comp_app_top_apply, hcomp, id_app_top_apply]
  rw [← affine_to_poly_spec_appTop k M n
    ((Scheme.ΓSpecIso (polyRingCat k M n)).hom ((polySpecToAffine k M n).appTop x)),
    Iso.hom_inv_id_apply]
  exact hx

theorem exists_lift_of_relation (k : Type u) [Field k] (A : Scheme.{u}) (M : ℕ)
    (e : A ⟶ affineSpaceOverField k (ULift.{u} (Fin M)))
    [AlgebraicGeometry.IsClosedImmersion e] (n q : ℕ)
    (rel : Fin q → MvPolynomial (Fin n) Γ(A, ⊤)) (j : Fin q) :
    ∃ P : MvPolynomial (Fin n) Γ(affineSpaceOverField k (ULift.{u} (Fin M)), ⊤),
      MvPolynomial.map (e.appTop).hom P = rel j := by
  obtain ⟨P, hP⟩ := MvPolynomial.map_surjective ((e.appTop).hom)
    (closed_immersion_appTop_surjective e) (rel j)
  exact ⟨P, hP⟩

theorem ker_embedding_appTop_eq (k : Type u) [Field k] (A : Scheme.{u})
    [AlgebraicGeometry.IsAffine A] (ambientMap2 : A ⟶ Spec (CommRingCat.of k)) (M : ℕ)
    (e : A ⟶ affineSpaceOverField k (ULift.{u} (Fin M)))
    [AlgebraicGeometry.IsClosedImmersion e] {B' : CommRingCat.{u}}
    (σ : Γ(A, ⊤) ⟶ B') (n : ℕ) (b : Fin n → B')
    (he : e ≫ affineSpaceProjection k (ULift.{u} (Fin M)) = ambientMap2)
    (q : ℕ) (rel : Fin q → MvPolynomial (Fin n) Γ(A, ⊤))
    (hrel : RingHom.ker (MvPolynomial.eval₂Hom σ.hom b) = Ideal.span (Set.range rel))
    (lift : Fin q → MvPolynomial (Fin n) Γ(affineSpaceOverField k (ULift.{u} (Fin M)), ⊤))
    (hlift : ∀ j, MvPolynomial.map (e.appTop).hom (lift j) = rel j) :
    RingHom.ker ((extendedEmbedding k A ambientMap2 M e σ n b).appTop).hom =
      Ideal.map ((affineSumLeftProjection k M n).appTop).hom (RingHom.ker (e.appTop).hom)
        ⊔ Ideal.span (Set.range fun j : Fin q => substRingHom k M n (lift j)) := by
  have hAppTopSurjective : Function.Surjective ⇑((e.appTop).hom) :=
    closed_immersion_appTop_surjective e
  have hMapEq12 : Function.Surjective ⇑(MvPolynomial.map ((e.appTop).hom) :
      MvPolynomial (Fin n) Γ(affineSpaceOverField k (ULift.{u} (Fin M)), ⊤) →+*
        MvPolynomial (Fin n) Γ(A, ⊤)) :=
    MvPolynomial.map_surjective _ hAppTopSurjective
  have hSubstSurjective : Function.Surjective ⇑(substRingHom k M n) := subst_ring_hom_surjective k M n
  have hι : Function.Injective ⇑((Scheme.ΓSpecIso B').inv) := by
    intro x y hxy
    have h := congrArg (fun z => (Scheme.ΓSpecIso B').hom z) hxy
    simpa using h
  have key : ∀ p : MvPolynomial (Fin n) Γ(affineSpaceOverField k (ULift.{u} (Fin M)), ⊤),
      ((extendedEmbedding k A ambientMap2 M e σ n b).appTop).hom (substRingHom k M n p) =
        (Scheme.ΓSpecIso B').inv
          (MvPolynomial.eval₂ σ.hom b (MvPolynomial.map (e.appTop).hom p)) :=
    fun p => embed_appTop_subst_ring_hom k A ambientMap2 M e σ n b he p
  have pathRayCut : RingHom.ker (((extendedEmbedding k A ambientMap2 M e σ n b).appTop).hom.comp
        (substRingHom k M n)) =
      Ideal.comap (MvPolynomial.map ((e.appTop).hom)) (Ideal.span (Set.range rel)) := by
    rw [← hrel]
    ext p
    simp only [RingHom.mem_ker, RingHom.comp_apply, Ideal.mem_comap]
    rw [key p]
    constructor
    · intro h
      have h0 : MvPolynomial.eval₂ σ.hom b (MvPolynomial.map ((e.appTop).hom) p) = 0 := by
        apply hι
        rw [h]
        simp
      simpa [RingHom.mem_ker] using h0
    · intro h
      have h0 : MvPolynomial.eval₂ σ.hom b (MvPolynomial.map ((e.appTop).hom) p) = 0 := by
        simpa [RingHom.mem_ker] using h
      rw [h0]
      simp
  have hEstimate21 : Ideal.span (Set.range rel) =
      Ideal.map (MvPolynomial.map ((e.appTop).hom)) (Ideal.span (Set.range lift)) := by
    rw [Ideal.map_span]
    congr 1
    rw [← Set.range_comp]
    exact congrArg Set.range (funext fun j => (hlift j).symm)
  have step3 : Ideal.comap (MvPolynomial.map ((e.appTop).hom))
        (Ideal.map (MvPolynomial.map ((e.appTop).hom)) (Ideal.span (Set.range lift))) =
      Ideal.span (Set.range lift) ⊔
        RingHom.ker (MvPolynomial.map ((e.appTop).hom) :
          MvPolynomial (Fin n) Γ(affineSpaceOverField k (ULift.{u} (Fin M)), ⊤) →+*
            MvPolynomial (Fin n) Γ(A, ⊤)) :=
    Ideal.comap_map_of_surjective _ hMapEq12 _
  have step4 : RingHom.ker (MvPolynomial.map ((e.appTop).hom) :
        MvPolynomial (Fin n) Γ(affineSpaceOverField k (ULift.{u} (Fin M)), ⊤) →+*
          MvPolynomial (Fin n) Γ(A, ⊤)) =
      Ideal.map
        (MvPolynomial.C :
          Γ(affineSpaceOverField k (ULift.{u} (Fin M)), ⊤) →+*
            MvPolynomial (Fin n) Γ(affineSpaceOverField k (ULift.{u} (Fin M)), ⊤))
        (RingHom.ker ((e.appTop).hom)) :=
    MvPolynomial.ker_map _
  have hSubstComapKer : Ideal.comap (substRingHom k M n)
        (RingHom.ker ((extendedEmbedding k A ambientMap2 M e σ n b).appTop).hom) =
      RingHom.ker (((extendedEmbedding k A ambientMap2 M e σ n b).appTop).hom.comp (substRingHom k M n)) := by
    ext p
    simp [RingHom.mem_ker, Ideal.mem_comap]
  have hSC : (substRingHom k M n).comp
      (MvPolynomial.C :
        Γ(affineSpaceOverField k (ULift.{u} (Fin M)), ⊤) →+*
          MvPolynomial (Fin n) Γ(affineSpaceOverField k (ULift.{u} (Fin M)), ⊤))
      = ((affineSumLeftProjection k M n).appTop).hom := by
    ext t
    exact subst_ring_hom_C k M n t
  have main := Ideal.map_comap_of_surjective (substRingHom k M n) hSubstSurjective
    (RingHom.ker ((extendedEmbedding k A ambientMap2 M e σ n b).appTop).hom)
  rw [hSubstComapKer, pathRayCut, hEstimate21, step3, step4] at main
  rw [← main, Ideal.map_sup, Ideal.map_span, Ideal.map_map, hSC]
  have hrange : (⇑(substRingHom k M n) '' Set.range lift)
      = Set.range (fun j : Fin q => substRingHom k M n (lift j)) := by
    rw [← Set.range_comp]
    rfl
  rw [hrange, sup_comm]

theorem preimage_basicOpen_eq_top_of_isUnit (k : Type u) [Field k] (A : Scheme.{u})
    [AlgebraicGeometry.IsAffine A] (ambientMap2 : A ⟶ Spec (CommRingCat.of k)) (M : ℕ)
    (e : A ⟶ affineSpaceOverField k (ULift.{u} (Fin M))) {B' : CommRingCat.{u}}
    (σ : Γ(A, ⊤) ⟶ B') (n : ℕ) (b : Fin n → B')
    (f : Γ(affineSpaceOverField k (ULift.{u} (Fin M ⊕ Fin n)), ⊤))
    (hf : IsUnit ((extendedEmbedding k A ambientMap2 M e σ n b).appTop f)) :
    (Opens.map (extendedEmbedding k A ambientMap2 M e σ n b).base).obj
        ((affineSpaceOverField k (ULift.{u} (Fin M ⊕ Fin n))).basicOpen f) = ⊤ := by
  have h1 : (Opens.map (extendedEmbedding k A ambientMap2 M e σ n b).base).obj
        ((affineSpaceOverField k (ULift.{u} (Fin M ⊕ Fin n))).basicOpen f) =
      (Spec B').basicOpen ((extendedEmbedding k A ambientMap2 M e σ n b).appTop f) :=
    Scheme.preimage_basicOpen ..
  have h2 : (Spec B').basicOpen ((extendedEmbedding k A ambientMap2 M e σ n b).appTop f) = ⊤ :=
    Scheme.basicOpen_of_isUnit (Spec B') hf
  rw [h1, h2]

end SchemeGeometry

end
