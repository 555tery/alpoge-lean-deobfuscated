/- Reading edition
Constructs affine space products by combining coordinates, proves their pullback
properties, and shows that adjoining unchanged coordinates preserves smoothness under the
stated hypotheses.
-/

import Mathlib
import R.AdditionalResults.B.BlowupUniversalPropertyBasics
import R.AdditionalResults.B.BlowupSequenceComparisonRelations
import R.AdditionalResults.A.AffineSpaceCoordinateExtensions
import R.AdditionalResults.A.AffineEmbeddingsAndSequenceDescent
import R.AdditionalResults.F.FunctorialResolutionByBlowupTowers

universe u

open CategoryTheory AlgebraicGeometry TopologicalSpace

noncomputable section

namespace SchemeGeometry

def pairAffineMaps {n₁ n₂ n : Type u} (e : n₁ ⊕ n₂ ≃ n) (S : Scheme.{u}) {X : Scheme.{u}}
    (f : X ⟶ AffineSpace n₁ S) (g : X ⟶ AffineSpace n₂ S) :
    X ⟶ AffineSpace n S :=
  AffineSpace.homOfVector (f ≫ AffineSpace n₁ S ↘ S)
    (fun i =>
      Sum.elim (fun a => f.appTop (AffineSpace.coord S a))
        (fun b => g.appTop (AffineSpace.coord S b)) (e.symm i))

@[simp]
theorem pair_affine_maps_coord_inl {n₁ n₂ n : Type u} (e : n₁ ⊕ n₂ ≃ n) (S : Scheme.{u})
    {X : Scheme.{u}} (f : X ⟶ AffineSpace n₁ S) (g : X ⟶ AffineSpace n₂ S) (a : n₁) :
    (pairAffineMaps e S f g).appTop (AffineSpace.coord S (e (Sum.inl a))) =
      f.appTop (AffineSpace.coord S a) := by
  simp [pairAffineMaps]

@[simp]
theorem pair_affine_maps_coord_inr {n₁ n₂ n : Type u} (e : n₁ ⊕ n₂ ≃ n) (S : Scheme.{u})
    {X : Scheme.{u}} (f : X ⟶ AffineSpace n₁ S) (g : X ⟶ AffineSpace n₂ S) (b : n₂) :
    (pairAffineMaps e S f g).appTop (AffineSpace.coord S (e (Sum.inr b))) =
      g.appTop (AffineSpace.coord S b) := by
  simp [pairAffineMaps]

theorem pair_affine_maps_projection {n₁ n₂ n : Type u} (e : n₁ ⊕ n₂ ≃ n) (S : Scheme.{u})
    {X : Scheme.{u}} (f : X ⟶ AffineSpace n₁ S) (g : X ⟶ AffineSpace n₂ S) :
    pairAffineMaps e S f g ≫ AffineSpace n S ↘ S = f ≫ AffineSpace n₁ S ↘ S := by
  simp [pairAffineMaps]

private theorem pair_affine_maps_reindex_left {n₁ n₂ n : Type u} (e : n₁ ⊕ n₂ ≃ n) (S : Scheme.{u})
    {X : Scheme.{u}} (f : X ⟶ AffineSpace n₁ S) (g : X ⟶ AffineSpace n₂ S) :
    pairAffineMaps e S f g ≫ AffineSpace.reindex (S := S) (fun a : n₁ => e (Sum.inl a)) = f := by
  refine AffineSpace.hom_ext ?_ (fun a => ?_)
  · simp [pairAffineMaps]
  · rw [AlgebraicGeometry.Scheme.Hom.comp_appTop, CommRingCat.comp_apply]
    simp

private theorem pair_affine_maps_reindex_right {n₁ n₂ n : Type u} (e : n₁ ⊕ n₂ ≃ n) (S : Scheme.{u})
    {X : Scheme.{u}} (f : X ⟶ AffineSpace n₁ S) (g : X ⟶ AffineSpace n₂ S)
    (hfg : f ≫ (AffineSpace n₁ S ↘ S) = g ≫ (AffineSpace n₂ S ↘ S)) :
    pairAffineMaps e S f g ≫ AffineSpace.reindex (S := S) (fun b : n₂ => e (Sum.inr b)) = g := by
  refine AffineSpace.hom_ext ?_ (fun b => ?_)
  · simpa [pairAffineMaps] using hfg
  · rw [AlgebraicGeometry.Scheme.Hom.comp_appTop, CommRingCat.comp_apply]
    simp

private theorem pair_affine_maps_unique {n₁ n₂ n : Type u} (e : n₁ ⊕ n₂ ≃ n) (S : Scheme.{u})
    {X : Scheme.{u}} (f : X ⟶ AffineSpace n₁ S) (g : X ⟶ AffineSpace n₂ S)
    (m : X ⟶ AffineSpace n S)
    (h₁ : m ≫ AffineSpace.reindex (S := S) (fun a : n₁ => e (Sum.inl a)) = f)
    (h₂ : m ≫ AffineSpace.reindex (S := S) (fun b : n₂ => e (Sum.inr b)) = g) :
    m = pairAffineMaps e S f g := by
  refine AffineSpace.hom_ext ?_ (fun i => ?_)
  · have h : (m ≫ AffineSpace.reindex (S := S) (fun a : n₁ => e (Sum.inl a))) ≫
        (AffineSpace n₁ S ↘ S) = f ≫ (AffineSpace n₁ S ↘ S) := by rw [h₁]
    simpa [pairAffineMaps] using h
  · obtain ⟨j, rfl⟩ : ∃ j, e j = i := ⟨e.symm i, e.apply_symm_apply i⟩
    obtain (a | b) := j
    · have h : (m ≫ AffineSpace.reindex (S := S) (fun a : n₁ => e (Sum.inl a))).appTop
          (AffineSpace.coord S a) = f.appTop (AffineSpace.coord S a) := by rw [h₁]
      rw [AlgebraicGeometry.Scheme.Hom.comp_appTop, CommRingCat.comp_apply] at h
      simpa using h
    · have h : (m ≫ AffineSpace.reindex (S := S) (fun b : n₂ => e (Sum.inr b))).appTop
          (AffineSpace.coord S b) = g.appTop (AffineSpace.coord S b) := by rw [h₂]
      rw [AlgebraicGeometry.Scheme.Hom.comp_appTop, CommRingCat.comp_apply] at h
      simpa using h

theorem is_pullback_affine_sum_equiv {n₁ n₂ n : Type u} (e : n₁ ⊕ n₂ ≃ n) (S : Scheme.{u}) :
    IsPullback
      (AffineSpace.reindex (S := S) (fun a : n₁ => e (Sum.inl a)))
      (AffineSpace.reindex (S := S) (fun b : n₂ => e (Sum.inr b)))
      (AffineSpace n₁ S ↘ S) (AffineSpace n₂ S ↘ S) := by
  have hcomm : CommSq
      (AffineSpace.reindex (S := S) (fun a : n₁ => e (Sum.inl a)))
      (AffineSpace.reindex (S := S) (fun b : n₂ => e (Sum.inr b)))
      (AffineSpace n₁ S ↘ S) (AffineSpace n₂ S ↘ S) := ⟨by simp⟩
  have hCompare : Limits.pullback.fst (AffineSpace n₁ S ↘ S) (AffineSpace n₂ S ↘ S) ≫
      (AffineSpace n₁ S ↘ S) =
      Limits.pullback.snd (AffineSpace n₁ S ↘ S) (AffineSpace n₂ S ↘ S) ≫
      (AffineSpace n₂ S ↘ S) := Limits.pullback.condition
  have hA : pairAffineMaps e S
      (Limits.pullback.fst (AffineSpace n₁ S ↘ S) (AffineSpace n₂ S ↘ S))
      (Limits.pullback.snd (AffineSpace n₁ S ↘ S) (AffineSpace n₂ S ↘ S)) ≫
      AffineSpace.reindex (S := S) (fun a : n₁ => e (Sum.inl a)) =
      Limits.pullback.fst (AffineSpace n₁ S ↘ S) (AffineSpace n₂ S ↘ S) :=
    pair_affine_maps_reindex_left e S _ _
  have hB : pairAffineMaps e S
      (Limits.pullback.fst (AffineSpace n₁ S ↘ S) (AffineSpace n₂ S ↘ S))
      (Limits.pullback.snd (AffineSpace n₁ S ↘ S) (AffineSpace n₂ S ↘ S)) ≫
      AffineSpace.reindex (S := S) (fun b : n₂ => e (Sum.inr b)) =
      Limits.pullback.snd (AffineSpace n₁ S ↘ S) (AffineSpace n₂ S ↘ S) :=
    pair_affine_maps_reindex_right e S _ _ hCompare
  have auxiliaryBlockCompatibility : (𝟙 (AffineSpace n S)) = pairAffineMaps e S
      (AffineSpace.reindex (S := S) (fun a : n₁ => e (Sum.inl a)))
      (AffineSpace.reindex (S := S) (fun b : n₂ => e (Sum.inr b))) :=
    pair_affine_maps_unique e S _ _ _ (Category.id_comp _) (Category.id_comp _)
  refine IsPullback.of_iso_pullback hcomm
    { hom := Limits.pullback.lift _ _ hcomm.w
      inv := pairAffineMaps e S
        (Limits.pullback.fst (AffineSpace n₁ S ↘ S) (AffineSpace n₂ S ↘ S))
        (Limits.pullback.snd (AffineSpace n₁ S ↘ S) (AffineSpace n₂ S ↘ S))
      hom_inv_id := ?_
      inv_hom_id := ?_ }
    (Limits.pullback.lift_fst _ _ _) (Limits.pullback.lift_snd _ _ _)
  · rw [auxiliaryBlockCompatibility]
    refine pair_affine_maps_unique e S _ _ _ ?_ ?_
    · rw [Category.assoc, hA]
      exact Limits.pullback.lift_fst _ _ _
    · rw [Category.assoc, hB]
      exact Limits.pullback.lift_snd _ _ _
  · refine Limits.pullback.hom_ext ?_ ?_
    · rw [Category.assoc, Limits.pullback.lift_fst, Category.id_comp]
      exact hA
    · rw [Category.assoc, Limits.pullback.lift_snd, Category.id_comp]
      exact hB

theorem is_pullback_affine_sum (n₁ n₂ : Type u) (S : Scheme.{u}) :
    IsPullback
      (AffineSpace.reindex (S := S) (Sum.inl : n₁ → n₁ ⊕ n₂))
      (AffineSpace.reindex (S := S) (Sum.inr : n₂ → n₁ ⊕ n₂))
      (AffineSpace n₁ S ↘ S) (AffineSpace n₂ S ↘ S) := by
  have h := is_pullback_affine_sum_equiv (Equiv.refl (n₁ ⊕ n₂)) S
  exact h

def uliftFinSumEquiv (n m : ℕ) :
    (ULift.{u} (Fin n) ⊕ ULift.{u} (Fin m)) ≃ ULift.{u} (Fin n ⊕ Fin m) where
  toFun := Sum.elim (fun a => ULift.up (Sum.inl a.down)) (fun b => ULift.up (Sum.inr b.down))
  invFun := fun i =>
    Sum.elim (fun a => Sum.inl (ULift.up a)) (fun b => Sum.inr (ULift.up b)) i.down
  left_inv := by rintro (⟨a⟩ | ⟨b⟩) <;> rfl
  right_inv := by rintro ⟨a | b⟩ <;> rfl

@[simp]
theorem ulift_fin_sum_equiv_inl (n m : ℕ) (a : Fin n) :
    uliftFinSumEquiv.{u} n m (Sum.inl (ULift.up a)) = ULift.up (Sum.inl a) := rfl

@[simp]
theorem ulift_fin_sum_equiv_inr (n m : ℕ) (b : Fin m) :
    uliftFinSumEquiv.{u} n m (Sum.inr (ULift.up b)) = ULift.up (Sum.inr b) := rfl

@[simp]
theorem ulift_fin_sum_equiv_symm_inl (n m : ℕ) (a : Fin n) :
    (uliftFinSumEquiv.{u} n m).symm (ULift.up (Sum.inl a)) = Sum.inl (ULift.up a) := rfl

@[simp]
theorem ulift_fin_sum_equiv_symm_inr (n m : ℕ) (b : Fin m) :
    (uliftFinSumEquiv.{u} n m).symm (ULift.up (Sum.inr b)) = Sum.inr (ULift.up b) := rfl

def affineSumRightProjection (k : Type u) [Field k] (n m : ℕ) :
    affineSpaceOverField k (ULift.{u} (Fin n ⊕ Fin m)) ⟶ affineSpaceOverField k (ULift.{u} (Fin m)) :=
  AffineSpace.reindex (S := Spec (CommRingCat.of k))
    (fun j : ULift.{u} (Fin m) => (ULift.up (Sum.inr j.down) : ULift.{u} (Fin n ⊕ Fin m)))

def affineSumLeftProjection (k : Type u) [Field k] (n m : ℕ) :
    affineSpaceOverField k (ULift.{u} (Fin n ⊕ Fin m)) ⟶ affineSpaceOverField k (ULift.{u} (Fin n)) :=
  AffineSpace.reindex (S := Spec (CommRingCat.of k))
    (fun j : ULift.{u} (Fin n) => (ULift.up (Sum.inl j.down) : ULift.{u} (Fin n ⊕ Fin m)))

@[simp]
theorem right_projection_comp_structure (k : Type u) [Field k] (n m : ℕ) :
    affineSumRightProjection k n m ≫ affineSpaceProjection k (ULift.{u} (Fin m)) =
      affineSpaceProjection k (ULift.{u} (Fin n ⊕ Fin m)) := by
  simp [affineSumRightProjection]

@[simp]
theorem right_projection_app_top_coord (k : Type u) [Field k] (n m : ℕ) (j : Fin m) :
    (affineSumRightProjection k n m).appTop
        (AffineSpace.coord (Spec (CommRingCat.of k)) (ULift.up j)) =
      AffineSpace.coord (Spec (CommRingCat.of k))
        (ULift.up (Sum.inr j) : ULift.{u} (Fin n ⊕ Fin m)) := by
  simp [affineSumRightProjection]

@[simp]
theorem left_projection_comp_structure (k : Type u) [Field k] (n m : ℕ) :
    affineSumLeftProjection k n m ≫ affineSpaceProjection k (ULift.{u} (Fin n)) =
      affineSpaceProjection k (ULift.{u} (Fin n ⊕ Fin m)) := by
  simp [affineSumLeftProjection]

@[simp]
theorem left_projection_app_top_coord (k : Type u) [Field k] (n m : ℕ) (j : Fin n) :
    (affineSumLeftProjection k n m).appTop
        (AffineSpace.coord (Spec (CommRingCat.of k)) (ULift.up j)) =
      AffineSpace.coord (Spec (CommRingCat.of k))
        (ULift.up (Sum.inl j) : ULift.{u} (Fin n ⊕ Fin m)) := by
  simp [affineSumLeftProjection]

theorem is_pullback_affine_sum_projections (k : Type u) [Field k] (n m : ℕ) :
    IsPullback (affineSumLeftProjection k n m) (affineSumRightProjection k n m)
      (affineSpaceProjection k (ULift.{u} (Fin n)))
      (affineSpaceProjection k (ULift.{u} (Fin m))) :=
  is_pullback_affine_sum_equiv (uliftFinSumEquiv.{u} n m) (Spec (CommRingCat.of k))

theorem smooth_affine_sum_right_projection (hs : AffineSpaceProjectionSmooth.{u}) (k : Type u) [Field k] (n m : ℕ) :
    AlgebraicGeometry.Smooth (affineSumRightProjection k n m) :=
  MorphismProperty.of_isPullback (P := @AlgebraicGeometry.Smooth)
    (is_pullback_affine_sum_projections k n m) (hs k n)

theorem smooth_affine_sum_left_projection (hs : AffineSpaceProjectionSmooth.{u}) (k : Type u) [Field k] (n m : ℕ) :
    AlgebraicGeometry.Smooth (affineSumLeftProjection k n m) := by
  have hOff2 : AlgebraicGeometry.Smooth (affineSpaceProjection k (ULift.{u} (Fin m))) := hs k m
  have hpb : IsPullback (affineSumLeftProjection k n m) (affineSumRightProjection k n m)
      (affineSpaceProjection k (ULift.{u} (Fin n)))
      (affineSpaceProjection k (ULift.{u} (Fin m))) :=
    is_pullback_affine_sum_equiv (uliftFinSumEquiv.{u} n m) (Spec (CommRingCat.of k))
  exact MorphismProperty.IsStableUnderBaseChange.of_isPullback hpb.flip hOff2

theorem smooth_affine_sum_structure_map (hs : AffineSpaceProjectionSmooth.{u}) (k : Type u) [Field k]
    (n m : ℕ) :
    AlgebraicGeometry.Smooth (affineSpaceProjection k (ULift.{u} (Fin n ⊕ Fin m))) := by
  have hn : AlgebraicGeometry.Smooth (affineSpaceProjection k (ULift.{u} (Fin n))) := hs k n
  have hm : AlgebraicGeometry.Smooth (affineSpaceProjection k (ULift.{u} (Fin m))) := hs k m
  have hbc : MorphismProperty.IsStableUnderBaseChange
      (@AlgebraicGeometry.Smooth : MorphismProperty Scheme.{u}) := inferInstance
  have hfst : AlgebraicGeometry.Smooth (affineSumLeftProjection k n m) :=
    hbc.of_isPullback (is_pullback_affine_sum_projections k n m).flip hm
  have hcomp : AlgebraicGeometry.Smooth
      (affineSumLeftProjection k n m ≫ affineSpaceProjection k (ULift.{u} (Fin n))) :=
    MorphismProperty.comp_mem (@AlgebraicGeometry.Smooth : MorphismProperty Scheme.{u})
      _ _ hfst hn
  rwa [left_projection_comp_structure] at hcomp

def extendByRightCoordinates (k : Type u) [Field k] (n m c : ℕ)
    (U : (affineSpaceOverField k (ULift.{u} (Fin n))).Opens)
    (φ : U.toScheme ⟶ affineSpaceOverField k (ULift.{u} (Fin c))) :
    (affineSumLeftProjection k n m ⁻¹ᵁ U).toScheme ⟶ affineSpaceOverField k (ULift.{u} (Fin c ⊕ Fin m)) :=
  AffineSpace.homOfVector
    ((affineSumLeftProjection k n m ⁻¹ᵁ U).ι ≫ affineSpaceProjection k (ULift.{u} (Fin n ⊕ Fin m)))
    (fun i =>
      Sum.elim
        (fun a : Fin c =>
          (AlgebraicGeometry.morphismRestrict (affineSumLeftProjection k n m) U ≫ φ).appTop
            (AffineSpace.coord (Spec (CommRingCat.of k)) (ULift.up a)))
        (fun b : Fin m =>
          ((affineSumLeftProjection k n m ⁻¹ᵁ U).ι).appTop
            (AffineSpace.coord (Spec (CommRingCat.of k))
              (ULift.up (Sum.inr b) : ULift.{u} (Fin n ⊕ Fin m))))
        i.down)

theorem extend_by_right_comp_structure (k : Type u) [Field k] (n m c : ℕ)
    (U : (affineSpaceOverField k (ULift.{u} (Fin n))).Opens)
    (φ : U.toScheme ⟶ affineSpaceOverField k (ULift.{u} (Fin c))) :
    extendByRightCoordinates k n m c U φ ≫ affineSpaceProjection k (ULift.{u} (Fin c ⊕ Fin m)) =
      (affineSumLeftProjection k n m ⁻¹ᵁ U).ι ≫ affineSpaceProjection k (ULift.{u} (Fin n ⊕ Fin m)) := by
  simp [extendByRightCoordinates]

theorem extend_by_right_comp_right_projection (k : Type u) [Field k] (n m c : ℕ)
    (U : (affineSpaceOverField k (ULift.{u} (Fin n))).Opens)
    (φ : U.toScheme ⟶ affineSpaceOverField k (ULift.{u} (Fin c))) :
    extendByRightCoordinates k n m c U φ ≫ affineSumRightProjection k c m =
      (affineSumLeftProjection k n m ⁻¹ᵁ U).ι ≫ affineSumRightProjection k n m := by
  refine AffineSpace.hom_ext ?_ ?_
  · rw [Category.assoc, right_projection_comp_structure, Category.assoc, right_projection_comp_structure, extend_by_right_comp_structure]
  · rintro ⟨j⟩
    simp only [AlgebraicGeometry.Scheme.Hom.comp_appTop, CommRingCat.comp_apply]
    rw [right_projection_app_top_coord, right_projection_app_top_coord]
    simp [extendByRightCoordinates]

theorem restrict_left_comp_eq_extend_left (k : Type u) [Field k] (n m c : ℕ)
    (U : (affineSpaceOverField k (ULift.{u} (Fin n))).Opens)
    (φ : U.toScheme ⟶ affineSpaceOverField k (ULift.{u} (Fin c)))
    (hφ : φ ≫ affineSpaceProjection k (ULift.{u} (Fin c)) =
      U.ι ≫ affineSpaceProjection k (ULift.{u} (Fin n))) :
    AlgebraicGeometry.morphismRestrict (affineSumLeftProjection k n m) U ≫ φ =
      extendByRightCoordinates k n m c U φ ≫ affineSumLeftProjection k c m := by
  refine AffineSpace.hom_ext ?_ ?_
  · have h1 : (AlgebraicGeometry.morphismRestrict (affineSumLeftProjection k n m) U ≫ φ) ≫
        affineSpaceProjection k (ULift.{u} (Fin c)) =
        (affineSumLeftProjection k n m ⁻¹ᵁ U).ι ≫ affineSpaceProjection k (ULift.{u} (Fin n ⊕ Fin m)) := by
      rw [Category.assoc, hφ, morphismRestrict_ι_assoc, left_projection_comp_structure]
    have h2 : (extendByRightCoordinates k n m c U φ ≫ affineSumLeftProjection k c m) ≫
        affineSpaceProjection k (ULift.{u} (Fin c)) =
        (affineSumLeftProjection k n m ⁻¹ᵁ U).ι ≫ affineSpaceProjection k (ULift.{u} (Fin n ⊕ Fin m)) := by
      rw [Category.assoc, left_projection_comp_structure, extend_by_right_comp_structure]
    exact h1.trans h2.symm
  · rintro ⟨j⟩
    have h : (extendByRightCoordinates k n m c U φ ≫ affineSumLeftProjection k c m).appTop
        (AffineSpace.coord (Spec (CommRingCat.of k)) (ULift.up j)) =
        (AlgebraicGeometry.morphismRestrict (affineSumLeftProjection k n m) U ≫ φ).appTop
        (AffineSpace.coord (Spec (CommRingCat.of k)) (ULift.up j)) := by
      rw [AlgebraicGeometry.Scheme.Hom.comp_appTop, CommRingCat.comp_apply, left_projection_app_top_coord]
      simp [extendByRightCoordinates]
    exact h.symm

theorem is_pullback_extend_by_right (k : Type u) [Field k] (n m c : ℕ)
    (U : (affineSpaceOverField k (ULift.{u} (Fin n))).Opens)
    (φ : U.toScheme ⟶ affineSpaceOverField k (ULift.{u} (Fin c)))
    (hφ : φ ≫ affineSpaceProjection k (ULift.{u} (Fin c)) =
      U.ι ≫ affineSpaceProjection k (ULift.{u} (Fin n))) :
    IsPullback (extendByRightCoordinates k n m c U φ)
      (AlgebraicGeometry.morphismRestrict (affineSumLeftProjection k n m) U)
      (affineSumLeftProjection k c m) φ := by
  have hSqrtLe2 : IsPullback (AlgebraicGeometry.morphismRestrict (affineSumLeftProjection k n m) U)
      (affineSumLeftProjection k n m ⁻¹ᵁ U).ι U.ι (affineSumLeftProjection k n m) :=
    AlgebraicGeometry.isPullback_morphismRestrict (affineSumLeftProjection k n m) U
  have hStarEq := hSqrtLe2.paste_vert (is_pullback_affine_sum_projections k n m)
  have hRestrict11 : IsPullback (AlgebraicGeometry.morphismRestrict (affineSumLeftProjection k n m) U)
      (extendByRightCoordinates k n m c U φ ≫ affineSumRightProjection k c m)
      (φ ≫ affineSpaceProjection k (ULift.{u} (Fin c)))
      (affineSpaceProjection k (ULift.{u} (Fin m))) := by
    rw [extend_by_right_comp_right_projection, hφ]
    exact hStarEq
  exact (hRestrict11.of_bot (restrict_left_comp_eq_extend_left k n m c U φ hφ)
    (is_pullback_affine_sum_projections k c m)).flip

theorem smooth_extend_by_right (_hs : AffineSpaceProjectionSmooth.{u}) (k : Type u) [Field k] (n m c : ℕ)
    (U : (affineSpaceOverField k (ULift.{u} (Fin n))).Opens)
    (φ : U.toScheme ⟶ affineSpaceOverField k (ULift.{u} (Fin c)))
    [AlgebraicGeometry.Smooth φ]
    (hφ : φ ≫ affineSpaceProjection k (ULift.{u} (Fin c)) =
      U.ι ≫ affineSpaceProjection k (ULift.{u} (Fin n))) :
    AlgebraicGeometry.Smooth (extendByRightCoordinates k n m c U φ) := by
  have hsmooth : AlgebraicGeometry.Smooth φ := ‹AlgebraicGeometry.Smooth φ›
  exact MorphismProperty.of_isPullback (P := @AlgebraicGeometry.Smooth)
    (is_pullback_extend_by_right k n m c U φ hφ).flip hsmooth

end SchemeGeometry

end
