/- Reading edition
Constructs the two coordinate block embeddings of affine spaces, computes their coordinate
pullbacks, proves they are closed immersions and packages suitable affine embeddings as
embedding data.
-/

import Mathlib
import R.AdditionalResults.B.BlowupUniversalPropertyBasics
import R.AdditionalResults.B.BlowupAndBoundaryRestrictionHypotheses
import R.AdditionalResults.B.BlowupSequenceComparisonRelations
import R.AdditionalResults.A.AffineSpaceCoordinateExtensions
import R.AdditionalResults.E.EtaleCoordinatesForNormalCrossings
import R.AdditionalResults.E.EmptyBoundaryOnSmoothSchemes
import R.AdditionalResults.A.AffineEmbeddingsAndSequenceDescent
import R.AdditionalResults.E.EmbeddingDataAndFieldBaseChange
import R.AdditionalResults.I.InducedAlgorithmBasicProperties
import R.AdditionalResults.B.BlowupSequenceBaseChangeProperties
import R.AdditionalResults.B.BlowupSequencePullbackLength
import R.AdditionalResults.A.AffineSpaceEmbeddingPrincipalization
import R.AdditionalResults.B.BlowupSequenceIsoInvariance
import R.AdditionalResults.F.FunctorialResolutionByBlowupTowers

universe u

open CategoryTheory AlgebraicGeometry

noncomputable section

namespace SchemeGeometry

theorem no_component_of_support_ne_univ {X : Scheme.{u}} [IrreducibleSpace ↥X]
    (I : X.IdealSheafData) (h : (↑I.support : Set ↥X) ≠ Set.univ) :
    SupportContainsNoComponent I := by
  intro T hT hsub
  have huniv : IsIrreducible (Set.univ : Set ↥X) := IrreducibleSpace.isIrreducible_univ ↥X
  have hle : (Set.univ : Set ↥X) ⊆ T := hT.2 huniv (Set.subset_univ T)
  exact h (Set.univ_subset_iff.mp (hle.trans hsub))

private theorem closed_immersion_base_injective {X Y : Scheme.{u}} (f : X ⟶ Y)
    [IsClosedImmersion f] : Function.Injective ⇑f.base :=
  (Scheme.Hom.isClosedEmbedding f).injective

private theorem closed_immersion_range_closed {X Y : Scheme.{u}} (f : X ⟶ Y)
    [IsClosedImmersion f] : IsClosed (Set.range ⇑f.base) :=
  (Scheme.Hom.isClosedEmbedding f).isClosed_range

private theorem ker_support_eq_range_of_closed {X Y : Scheme.{u}} (f : X ⟶ Y)
    [IsClosedImmersion f] :
    ((Scheme.Hom.ker f).support : Set ↥Y) = Set.range ⇑f.base := by
  have hClosed4 := (closed_immersion_range_closed f).closure_eq
  simp [Scheme.Hom.support_ker, hClosed4]

theorem no_component_ker_comp_of_irreducible {Y A A' : Scheme.{u}} (j : Y ⟶ A) (i : A ⟶ A')
    [IsClosedImmersion j] [IsClosedImmersion i] [IrreducibleSpace ↥A']
    (h : SupportContainsNoComponent (Scheme.Hom.ker j)) :
    SupportContainsNoComponent (Scheme.Hom.ker (j ≫ i)) := by
  refine no_component_of_support_ne_univ _ ?_
  rw [ker_support_eq_range_of_closed (j ≫ i)]
  intro hrange
  have hsurj : ∀ z : ↥A', ∃ y : ↥Y, (j ≫ i).base y = z := by
    intro z
    have hz : z ∈ Set.range ⇑(j ≫ i).base := by
      rw [hrange]
      exact Set.mem_univ z
    exact Set.mem_range.mp hz
  obtain ⟨a'⟩ : Nonempty ↥A' := inferInstance
  obtain ⟨y, -⟩ := hsurj a'
  have hBaseSurjective : ∀ b : ↥A, ∃ y' : ↥Y, j.base y' = b := by
    intro b
    obtain ⟨y', hy'⟩ := hsurj (i.base b)
    refine ⟨y', closed_immersion_base_injective i ?_⟩
    simpa using hy'
  refine h (irreducibleComponent (j.base y))
    (irreducibleComponent_mem_irreducibleComponents _) ?_
  rw [ker_support_eq_range_of_closed j]
  intro b _
  exact Set.mem_range.mpr (hBaseSurjective b)

private theorem comp_app_top_apply {X Y Z : Scheme.{u}} (a : X ⟶ Y) (b : Y ⟶ Z)
    (x : ↑(Z.presheaf.obj (Opposite.op ⊤))) :
    (ConcreteCategory.hom (Scheme.Hom.appTop (a ≫ b))) x
      = (ConcreteCategory.hom (Scheme.Hom.appTop a))
          ((ConcreteCategory.hom (Scheme.Hom.appTop b)) x) := by
  have h : Scheme.Hom.appTop (a ≫ b) = Scheme.Hom.appTop b ≫ Scheme.Hom.appTop a := by
    simp
  rw [h]
  rfl

theorem closed_immersion_of_coord_lifts {R : CommRingCat.{u}} {N M : Type u}
    (f : AffineSpace N (Spec R) ⟶ AffineSpace M (Spec R))
    (hStructEq3 : f ≫ (AffineSpace M (Spec R) ↘ Spec R) = (AffineSpace N (Spec R) ↘ Spec R))
    (hCoordZero6 : ∀ i : N, ∃ s : ↑((AffineSpace M (Spec R)).presheaf.obj (Opposite.op ⊤)),
      (ConcreteCategory.hom (Scheme.Hom.appTop f)) s = AffineSpace.coord (Spec R) i) :
    IsClosedImmersion f := by
  choose s hs using hCoordZero6
  have hAppTopCoords : ∀ i : N,
      (ConcreteCategory.hom (Scheme.Hom.appTop
        (AffineSpace.homOfVector (AffineSpace M (Spec R) ↘ Spec R) s)))
        (AffineSpace.coord (Spec R) i) = s i := by
    intro i
    simp [AffineSpace.homOfVector_appTop_coord]
  have key : f ≫ AffineSpace.homOfVector (AffineSpace M (Spec R) ↘ Spec R) s
      = 𝟙 (AffineSpace N (Spec R)) := by
    apply AffineSpace.hom_ext
    · simp [hStructEq3]
    · intro i
      rw [comp_app_top_apply, hAppTopCoords i, hs i]
      simp
  have hsurj : Function.Surjective (ConcreteCategory.hom (Scheme.Hom.appTop f)) := by
    intro x
    refine ⟨(ConcreteCategory.hom (Scheme.Hom.appTop
      (AffineSpace.homOfVector (AffineSpace M (Spec R) ↘ Spec R) s))) x, ?_⟩
    have h : (ConcreteCategory.hom (Scheme.Hom.appTop
          (f ≫ AffineSpace.homOfVector (AffineSpace M (Spec R) ↘ Spec R) s))) x
        = (ConcreteCategory.hom (Scheme.Hom.appTop (𝟙 (AffineSpace N (Spec R))))) x := by
      rw [key]
    rw [comp_app_top_apply] at h
    simpa using h
  exact IsClosedImmersion.of_surjective_of_isAffine f hsurj

def leftBlockInclusion (k : Type u) [Field k] (n m : ℕ) :
    affineSpaceOverField k (ULift.{u, 0} (Fin n)) ⟶ affineSpaceOverField k (ULift.{u, 0} (Fin n ⊕ Fin m)) :=
  AffineSpace.homOfVector (affineSpaceProjection k (ULift.{u, 0} (Fin n)))
    (leftBlockCoords n m (𝟙 (affineSpaceOverField k (ULift.{u, 0} (Fin n)))))

def rightBlockInclusion (k : Type u) [Field k] (n m : ℕ) :
    affineSpaceOverField k (ULift.{u, 0} (Fin m)) ⟶ affineSpaceOverField k (ULift.{u, 0} (Fin n ⊕ Fin m)) :=
  AffineSpace.homOfVector (affineSpaceProjection k (ULift.{u, 0} (Fin m)))
    (rightBlockCoords n m (𝟙 (affineSpaceOverField k (ULift.{u, 0} (Fin m)))))

@[simp]
theorem left_block_inclusion_over_base (k : Type u) [Field k] (n m : ℕ) :
    leftBlockInclusion k n m ≫ affineSpaceProjection k (ULift.{u, 0} (Fin n ⊕ Fin m)) =
      affineSpaceProjection k (ULift.{u, 0} (Fin n)) := by
  simp [leftBlockInclusion]

@[simp]
theorem right_block_inclusion_over_base (k : Type u) [Field k] (n m : ℕ) :
    rightBlockInclusion k n m ≫ affineSpaceProjection k (ULift.{u, 0} (Fin n ⊕ Fin m)) =
      affineSpaceProjection k (ULift.{u, 0} (Fin m)) := by
  simp [rightBlockInclusion]

private theorem pullback_coord_id {k : Type u} [Field k] {N : Type u} (j : N) :
    pullbackCoord (𝟙 (affineSpaceOverField k N)) j
      = AffineSpace.coord (Spec (CommRingCat.of k)) j := by
  simp

theorem pullback_coord_left_block (k : Type u) [Field k] (n m : ℕ)
    (i : ULift.{u, 0} (Fin n ⊕ Fin m)) :
    pullbackCoord (leftBlockInclusion k n m) i =
      Sum.elim (fun a : Fin n =>
          AffineSpace.coord (Spec (CommRingCat.of k)) (ULift.up.{u, 0} a))
        (fun _ : Fin m => 0) i.down := by
  have h : pullbackCoord (leftBlockInclusion k n m) i
      = leftBlockCoords n m (𝟙 (affineSpaceOverField k (ULift.{u, 0} (Fin n)))) i := by
    simp only [pullbackCoord_eq, leftBlockInclusion, AffineSpace.homOfVector_appTop_coord]
  rw [h]
  obtain ⟨j⟩ := i
  cases j with
  | inl a =>
      show pullbackCoord (𝟙 (affineSpaceOverField k (ULift.{u, 0} (Fin n)))) (ULift.up.{u, 0} a)
          = AffineSpace.coord (Spec (CommRingCat.of k)) (ULift.up.{u, 0} a)
      exact pullback_coord_id _
  | inr _ => rfl

theorem pullback_coord_left_block_inl (k : Type u) [Field k] (n m : ℕ) (a : Fin n) :
    pullbackCoord (leftBlockInclusion k n m) (ULift.up.{u, 0} (Sum.inl a)) =
      AffineSpace.coord (Spec (CommRingCat.of k)) (ULift.up.{u, 0} a) :=
  pullback_coord_left_block k n m (ULift.up.{u, 0} (Sum.inl a))

theorem pullback_coord_left_block_inr (k : Type u) [Field k] (n m : ℕ) (b : Fin m) :
    pullbackCoord (leftBlockInclusion k n m) (ULift.up.{u, 0} (Sum.inr b)) = 0 :=
  pullback_coord_left_block k n m (ULift.up.{u, 0} (Sum.inr b))

theorem pullback_coord_right_block (k : Type u) [Field k] (n m : ℕ)
    (i : ULift.{u, 0} (Fin n ⊕ Fin m)) :
    pullbackCoord (rightBlockInclusion k n m) i =
      Sum.elim (fun _ : Fin n => 0)
        (fun b : Fin m =>
          AffineSpace.coord (Spec (CommRingCat.of k)) (ULift.up.{u, 0} b)) i.down := by
  have h : pullbackCoord (rightBlockInclusion k n m) i
      = rightBlockCoords n m (𝟙 (affineSpaceOverField k (ULift.{u, 0} (Fin m)))) i := by
    simp only [pullbackCoord_eq, rightBlockInclusion, AffineSpace.homOfVector_appTop_coord]
  rw [h]
  obtain ⟨j⟩ := i
  cases j with
  | inl _ => rfl
  | inr b =>
      show pullbackCoord (𝟙 (affineSpaceOverField k (ULift.{u, 0} (Fin m)))) (ULift.up.{u, 0} b)
          = AffineSpace.coord (Spec (CommRingCat.of k)) (ULift.up.{u, 0} b)
      exact pullback_coord_id _

theorem pullback_coord_right_block_inl (k : Type u) [Field k] (n m : ℕ) (a : Fin n) :
    pullbackCoord (rightBlockInclusion k n m) (ULift.up.{u, 0} (Sum.inl a)) = 0 :=
  pullback_coord_right_block k n m (ULift.up.{u, 0} (Sum.inl a))

theorem pullback_coord_right_block_inr (k : Type u) [Field k] (n m : ℕ) (b : Fin m) :
    pullbackCoord (rightBlockInclusion k n m) (ULift.up.{u, 0} (Sum.inr b)) =
      AffineSpace.coord (Spec (CommRingCat.of k)) (ULift.up.{u, 0} b) :=
  pullback_coord_right_block k n m (ULift.up.{u, 0} (Sum.inr b))

theorem left_block_closed_immersion (k : Type u) [Field k] (n m : ℕ) :
    IsClosedImmersion (leftBlockInclusion k n m) := by
  refine closed_immersion_of_coord_lifts (leftBlockInclusion k n m)
    (left_block_inclusion_over_base k n m) ?_
  rintro ⟨a⟩
  refine ⟨AffineSpace.coord (Spec (CommRingCat.of k)) (ULift.up.{u, 0} (Sum.inl a)), ?_⟩
  have h : pullbackCoord (leftBlockInclusion k n m) (ULift.up.{u, 0} (Sum.inl a))
      = AffineSpace.coord (Spec (CommRingCat.of k)) (ULift.up.{u, 0} a) :=
    pullback_coord_left_block_inl k n m a
  exact h

theorem right_block_closed_immersion (k : Type u) [Field k] (n m : ℕ) :
    IsClosedImmersion (rightBlockInclusion k n m) := by
  refine closed_immersion_of_coord_lifts (R := CommRingCat.of k)
    (N := ULift.{u, 0} (Fin m)) (M := ULift.{u, 0} (Fin n ⊕ Fin m))
    (rightBlockInclusion k n m) (right_block_inclusion_over_base k n m) ?_
  intro i
  refine ⟨AffineSpace.coord (Spec (CommRingCat.of k)) (ULift.up.{u, 0} (Sum.inr i.down)), ?_⟩
  exact pullback_coord_right_block k n m (ULift.up.{u, 0} (Sum.inr i.down))

instance instClosedImmersionLeftBlock (k : Type u) [Field k] (n m : ℕ) :
    IsClosedImmersion (leftBlockInclusion k n m) :=
  left_block_closed_immersion k n m

instance instClosedImmersionRightBlock (k : Type u) [Field k] (n m : ℕ) :
    IsClosedImmersion (rightBlockInclusion k n m) :=
  right_block_closed_immersion k n m

theorem comp_left_block_inclusion {k : Type u} [Field k] {Y : Scheme.{u}} (n m : ℕ)
    (q : Y ⟶ Spec (CommRingCat.of k)) (f : Y ⟶ affineSpaceOverField k (ULift.{u, 0} (Fin n)))
    (hf : f ≫ affineSpaceProjection k (ULift.{u, 0} (Fin n)) = q) :
    f ≫ leftBlockInclusion k n m = AffineSpace.homOfVector q (leftBlockCoords n m f) := by
  apply AffineSpace.hom_ext
  · simp [hf]
  · intro i
    obtain ⟨j⟩ := i
    rw [comp_app_top_apply, AffineSpace.homOfVector_appTop_coord, ← pullbackCoord_eq,
      pullback_coord_left_block]
    cases j with
    | inl _ => rfl
    | inr _ => exact map_zero _

theorem comp_right_block_inclusion {k : Type u} [Field k] {Y : Scheme.{u}} (n m : ℕ)
    (q : Y ⟶ Spec (CommRingCat.of k)) (f : Y ⟶ affineSpaceOverField k (ULift.{u, 0} (Fin m)))
    (hf : f ≫ affineSpaceProjection k (ULift.{u, 0} (Fin m)) = q) :
    f ≫ rightBlockInclusion k n m = AffineSpace.homOfVector q (rightBlockCoords n m f) := by
  apply AffineSpace.hom_ext
  · simp [hf]
  · rintro ⟨j⟩
    rw [comp_app_top_apply, AffineSpace.homOfVector_appTop_coord]
    cases j with
    | inl a =>
        have h := pullback_coord_right_block_inl k n m a
        rw [pullbackCoord_eq] at h
        rw [h, map_zero, rightBlockCoords_inl]
    | inr b =>
        have h := pullback_coord_right_block_inr k n m b
        rw [pullbackCoord_eq] at h
        rw [h, rightBlockCoords_inr, pullbackCoord_eq]

theorem IsSequencePullback.id2 {X : Scheme.{u}} (s : BlowupSequence2 X) :
    IsSequencePullback (𝟙 X) s s := by
  refine ⟨rfl, fun i _ => 𝟙 (s.modelOver i), by simp, fun i _ => ?_, fun i _ => ?_⟩
  · exact IsPullback.of_id_fst
  · simp

theorem sequence_iso_of_id_compat {X : Scheme.{u}} (s t : BlowupSequence2 X)
    (h : isPullbackAfterOmittingEmptyCenters (𝟙 X) s t) (hc : ∀ i : ℕ, i < t.length → t.center i ≠ ⊤) :
    s.IsSequenceIso t := by
  have : AlgebraicGeometry.Surjective (𝟙 X) := inferInstance
  exact IsSequencePullback.unique2 (h.is_sequence_pullback_of_surjective hc)
    (IsSequencePullback.id2 t)

private theorem finite_affine_projection_smooth (hSmooth31 : AffineSpaceProjectionSmooth.{u}) (k : Type u)
    [Field k] (n : ℕ) :
    AlgebraicGeometry.Smooth (affineSpaceProjection k (ULift.{u, 0} (Fin n))) :=
  hSmooth31 k n

private theorem affine_empty_boundary_snc (hSmooth31 : AffineSpaceProjectionSmooth.{u}) (k : Type u)
    [Field k] (n : ℕ) :
    IsSimpleNormalCrossings (affineSpaceProjection k (ULift.{u, 0} (Fin n))) [] := by
  have : AlgebraicGeometry.Smooth (affineSpaceProjection k (ULift.{u, 0} (Fin n))) := hSmooth31 k n
  exact simple_normal_crossings_nil_of_smooth (affineSpaceProjection k (ULift.{u, 0} (Fin n)))

def EmbeddingDatum.ofAffineSpaceEmbedding (hSmooth31 : AffineSpaceProjectionSmooth.{u}) {k : Type u} [Field k] [CharZero k]
    {Y : Scheme.{u}} {p : Y ⟶ Spec (CommRingCat.of k)} (n : ℕ)
    (e : Y ⟶ affineSpaceOverField k (ULift.{u, 0} (Fin n))) [IsClosedImmersion e]
    (hKerEq14 : SupportContainsNoComponent (Scheme.Hom.ker e))
    (hcomp : e ≫ affineSpaceProjection k (ULift.{u, 0} (Fin n)) = p) :
    EmbeddingDatum k Y p where
  ambient2 := affineSpaceOverField k (ULift.{u, 0} (Fin n))
  ambientStructureMap := affineSpaceProjection k (ULift.{u, 0} (Fin n))
  emb := e
  fieldInst := by unfold affineSpaceOverField; infer_instance
  evalSmul := finite_affine_projection_smooth hSmooth31 k n
  evalAdd := by unfold affineSpaceProjection; infer_instance
  evalMul := by unfold affineSpaceProjection; infer_instance
  kerTrivial := inferInstance
  kernel_eq := hKerEq14
  comp_eq := hcomp
  evalCompat := affine_empty_boundary_snc hSmooth31 k n

@[simp]
theorem EmbeddingDatum.of_affine_space_embedding_ambient (hSmooth31 : AffineSpaceProjectionSmooth.{u}) {k : Type u} [Field k]
    [CharZero k] {Y : Scheme.{u}} {p : Y ⟶ Spec (CommRingCat.of k)} (n : ℕ)
    (e : Y ⟶ affineSpaceOverField k (ULift.{u, 0} (Fin n))) [IsClosedImmersion e]
    (hKerEq14 : SupportContainsNoComponent (Scheme.Hom.ker e))
    (hcomp : e ≫ affineSpaceProjection k (ULift.{u, 0} (Fin n)) = p) :
    (EmbeddingDatum.ofAffineSpaceEmbedding hSmooth31 n e hKerEq14 hcomp).ambient2 =
      affineSpaceOverField k (ULift.{u, 0} (Fin n)) :=
  rfl

end SchemeGeometry

end
