/- Reading edition
Constructs a length-one marked blowup sequence from a smooth normal-crossings center
inside the order locus, using a chosen residual ideal after factoring out the m-th power
of the exceptional ideal.
-/

import Mathlib
import R.AdditionalResults.B.BlowupExistenceByAffineGluing
import R.AdditionalResults.S.StrictTransformsAndExceptionalFactors
import R.AdditionalResults.E.EtaleCoordinatesForNormalCrossings
import R.AdditionalResults.I.IdealSheafStalkOrdersAndLoci
import R.AdditionalResults.E.ExplicitBlowupSequenceConversions
import R.AdditionalResults.C.ControlledBlowupSequences
import R.AdditionalResults.F.FunctorialResolutionByBlowupTowers

universe u

open CategoryTheory AlgebraicGeometry

noncomputable section

namespace SchemeGeometry

open Classical in
noncomputable def frobeniusRootMatrix {Y : Scheme.{u}} (A F : Y.IdealSheafData) (m : ℕ) : Y.IdealSheafData :=
  if h : ∃ B : Y.IdealSheafData, F ^ m * B = A then h.choose else ⊤

theorem pow_mul_residual_of_exists {Y : Scheme.{u}} (A F : Y.IdealSheafData) (m : ℕ)
    (h : ∃ B : Y.IdealSheafData, F ^ m * B = A) : F ^ m * frobeniusRootMatrix A F m = A := by
  have hx : frobeniusRootMatrix A F m = h.choose := dif_pos h
  rw [hx]
  exact h.choose_spec

private theorem map_comap_id {X : Scheme.{u}} (E : List X.IdealSheafData) :
    E.map (fun D => D.comap (𝟙 X)) = E := by
  induction E with
  | nil => rfl
  | cons a t ih => simp [Scheme.IdealSheafData.comap_id]

@[simp]
theorem exceptionalIdeal_id {X : Scheme.{u}} (Z : X.IdealSheafData) :
    exceptionalIdeal (𝟙 X) Z = Z := by
  rw [exceptional_ideal_eq_comap, Scheme.IdealSheafData.comap_id]

private def singleBlowupObj {X : Scheme.{u}} (Z : X.IdealSheafData) : ℕ → Scheme.{u}
  | 0 => X
  | (_ + 1) => exists_tangent_cone Z

private def singleBlowupMap {X : Scheme.{u}} (Z : X.IdealSheafData) :
    ∀ i : ℕ, singleBlowupObj Z (i + 1) ⟶ singleBlowupObj Z i
  | 0 => exists_tangent_cone.proj Z
  | (_ + 1) => 𝟙 (exists_tangent_cone Z)

private def singleBlowupCenter {X : Scheme.{u}} (Z : X.IdealSheafData) :
    ∀ i : ℕ, (singleBlowupObj Z i).IdealSheafData
  | 0 => Z
  | (_ + 1) => ⊤

private def singleBlowupProj {X : Scheme.{u}} (Z : X.IdealSheafData) : ∀ i : ℕ, singleBlowupObj Z i ⟶ X
  | 0 => 𝟙 X
  | (_ + 1) => exists_tangent_cone.proj Z

private def singleBlowupIdeal {X : Scheme.{u}} (I Z : X.IdealSheafData) (m : ℕ) :
    ∀ i : ℕ, (singleBlowupObj Z i).IdealSheafData
  | 0 => I.comap (𝟙 X)
  | (_ + 1) => frobeniusRootMatrix (I.comap (exists_tangent_cone.proj Z)) (Z.comap (exists_tangent_cone.proj Z)) m

private def singleBlowupBoundary {X : Scheme.{u}} (Z : X.IdealSheafData) (E : List X.IdealSheafData) :
    ∀ i : ℕ, List (singleBlowupObj Z i).IdealSheafData
  | 0 => E.map (fun D => D.comap (𝟙 X))
  | (_ + 1) =>
      E.map (strictTransformIdeal (exists_tangent_cone.proj Z) Z) ++ [exceptionalIdeal (exists_tangent_cone.proj Z) Z]

private theorem singleBlowup_step_spec {X : Scheme.{u}} (Z : X.IdealSheafData) (i : ℕ) (hi : i < 1) :
    isBlowup (singleBlowupMap Z i) (singleBlowupCenter Z i) := by
  obtain rfl : i = 0 := Nat.lt_one_iff.mp hi
  show isBlowup (exists_tangent_cone.proj Z) Z
  exact exists_tangent_cone.proj_isBlowup Z

private def singleBlowupData {X : Scheme.{u}} (Z : X.IdealSheafData) : BlowupSequenceData X where
  length := 1
  obj := singleBlowupObj Z
  map := singleBlowupMap Z
  isoZero := Iso.refl X
  center := singleBlowupCenter Z
  stepSpec := fun i hi => singleBlowup_step_spec Z i hi

private theorem singleBlowupProj_succ {X : Scheme.{u}} (Z : X.IdealSheafData) (i : ℕ) :
    singleBlowupProj Z (i + 1) = singleBlowupMap Z i ≫ singleBlowupProj Z i := by
  cases i with
  | zero =>
      show exists_tangent_cone.proj Z = exists_tangent_cone.proj Z ≫ 𝟙 X
      exact (Category.comp_id _).symm
  | succ j =>
      show exists_tangent_cone.proj Z = 𝟙 (exists_tangent_cone Z) ≫ exists_tangent_cone.proj Z
      exact (Category.id_comp _).symm

private theorem singleBlowup_center_in_orderLocus {X : Scheme.{u}} (I Z : X.IdealSheafData) (m : ℕ)
    (hSplit23 : (Z.support : Set ↥X) ⊆ orderLocus I m) :
    ∀ i : ℕ, i < 1 →
      ((singleBlowupCenter Z i).support : Set ↥(singleBlowupObj Z i)) ⊆ orderLocus (singleBlowupIdeal I Z m i) m := by
  intro i hi
  obtain rfl : i = 0 := Nat.lt_one_iff.mp hi
  show (Z.support : Set ↥X) ⊆ orderLocus (I.comap (𝟙 X)) m
  rw [Scheme.IdealSheafData.comap_id]
  exact hSplit23

private theorem singleBlowup_center_smooth {k : Type u} [Field k] {X : Scheme.{u}}
    {p : X ⟶ Spec (CommRingCat.of k)} (Z : X.IdealSheafData)
    (hSmooth31 : AlgebraicGeometry.Smooth (Z.subschemeι ≫ p)) :
    ∀ i : ℕ, i < 1 →
      AlgebraicGeometry.Smooth ((singleBlowupCenter Z i).subschemeι ≫ singleBlowupProj Z i ≫ p) := by
  intro i hi
  obtain rfl : i = 0 := Nat.lt_one_iff.mp hi
  show AlgebraicGeometry.Smooth (Z.subschemeι ≫ 𝟙 X ≫ p)
  rw [Category.id_comp]
  exact hSmooth31

private theorem singleBlowup_normal_crossings {k : Type u} [Field k] {X : Scheme.{u}}
    {p : X ⟶ Spec (CommRingCat.of k)} (Z : X.IdealSheafData) (E : List X.IdealSheafData)
    (hNormalCrossings2 : CenterHasNormalCrossings p Z E) :
    ∀ i : ℕ, i < 1 →
      CenterHasNormalCrossings (singleBlowupProj Z i ≫ p) (singleBlowupCenter Z i) (singleBlowupBoundary Z E i) := by
  intro i hi
  obtain rfl : i = 0 := Nat.lt_one_iff.mp hi
  show CenterHasNormalCrossings (𝟙 X ≫ p) Z (E.map (fun D => D.comap (𝟙 X)))
  rw [map_comap_id E, Category.id_comp]
  exact hNormalCrossings2

private theorem singleBlowup_ideal_step {X : Scheme.{u}} (I Z : X.IdealSheafData) (m : ℕ)
    (hIdx8 : ∃ B : (exists_tangent_cone Z).IdealSheafData,
      (Z.comap (exists_tangent_cone.proj Z)) ^ m * B = I.comap (exists_tangent_cone.proj Z)) :
    ∀ i : ℕ, i < 1 →
      exceptionalIdeal (singleBlowupMap Z i) (singleBlowupCenter Z i) ^ m * singleBlowupIdeal I Z m (i + 1) =
        (singleBlowupIdeal I Z m i).comap (singleBlowupMap Z i) := by
  intro i hi
  obtain rfl : i = 0 := Nat.lt_one_iff.mp hi
  show exceptionalIdeal (exists_tangent_cone.proj Z) Z ^ m *
      frobeniusRootMatrix (I.comap (exists_tangent_cone.proj Z)) (Z.comap (exists_tangent_cone.proj Z)) m =
    (I.comap (𝟙 X)).comap (exists_tangent_cone.proj Z)
  rw [exceptional_ideal_eq_comap, Scheme.IdealSheafData.comap_id]
  exact pow_mul_residual_of_exists _ _ _ hIdx8

private theorem singleBlowup_boundary_step {X : Scheme.{u}} (Z : X.IdealSheafData)
    (E : List X.IdealSheafData) :
    ∀ i : ℕ, i < 1 →
      singleBlowupBoundary Z E (i + 1) =
        (singleBlowupBoundary Z E i).map (strictTransformIdeal (singleBlowupMap Z i) (singleBlowupCenter Z i)) ++
          [exceptionalIdeal (singleBlowupMap Z i) (singleBlowupCenter Z i)] := by
  intro i hi
  obtain rfl : i = 0 := Nat.lt_one_iff.mp hi
  show E.map (strictTransformIdeal (exists_tangent_cone.proj Z) Z) ++ [exceptionalIdeal (exists_tangent_cone.proj Z) Z] =
      (E.map (fun D => D.comap (𝟙 X))).map (strictTransformIdeal (exists_tangent_cone.proj Z) Z) ++
        [exceptionalIdeal (exists_tangent_cone.proj Z) Z]
  rw [map_comap_id E]

namespace MarkedBlowupSequenceData

def singleBlowupMarked {k : Type u} [Field k] {X : Scheme.{u}}
    (p : X ⟶ Spec (CommRingCat.of k)) (I : X.IdealSheafData) (m : ℕ)
    (E : List X.IdealSheafData) (Z : X.IdealSheafData)
    (hSmooth31 : AlgebraicGeometry.Smooth (Z.subschemeι ≫ p))
    (hNormalCrossings2 : CenterHasNormalCrossings p Z E)
    (hSplit23 : (Z.support : Set ↥X) ⊆ orderLocus I m)
    (hIdx8 : ∃ B : (exists_tangent_cone Z).IdealSheafData,
      (Z.comap (exists_tangent_cone.proj Z)) ^ m * B = I.comap (exists_tangent_cone.proj Z)) :
    MarkedBlowupSequenceData p I m E where
  toBlowupSequenceData := singleBlowupData Z
  proj := singleBlowupProj Z
  proj_zero := rfl
  proj_succ := fun i => singleBlowupProj_succ Z i
  ideal := singleBlowupIdeal I Z m
  boundary := singleBlowupBoundary Z E
  boundary5 := rfl
  boundary_zero := rfl
  stepValid := singleBlowup_center_in_orderLocus I Z m hSplit23
  smooth_component_union_center := singleBlowup_center_smooth Z hSmooth31
  component_union_has_normal_crossings := singleBlowup_normal_crossings Z E hNormalCrossings2
  idealStep := singleBlowup_ideal_step I Z m hIdx8
  boundaryStep := singleBlowup_boundary_step Z E

variable {k : Type u} [Field k] {X : Scheme.{u}} {p : X ⟶ Spec (CommRingCat.of k)}
  {I : X.IdealSheafData} {m : ℕ} {E : List X.IdealSheafData} {Z : X.IdealSheafData}
  (hSmooth31 : AlgebraicGeometry.Smooth (Z.subschemeι ≫ p)) (hNormalCrossings2 : CenterHasNormalCrossings p Z E)
  (hSplit23 : (Z.support : Set ↥X) ⊆ orderLocus I m)
  (hIdx8 : ∃ B : (exists_tangent_cone Z).IdealSheafData,
    (Z.comap (exists_tangent_cone.proj Z)) ^ m * B = I.comap (exists_tangent_cone.proj Z))

@[simp]
theorem singleBlowupMarked_length :
    (singleBlowupMarked p I m E Z hSmooth31 hNormalCrossings2 hSplit23 hIdx8).toBlowupSequenceData.length = 1 := rfl

@[simp]
theorem singleBlowupMarked_obj_succ (i : ℕ) :
    (singleBlowupMarked p I m E Z hSmooth31 hNormalCrossings2 hSplit23 hIdx8).toBlowupSequenceData.obj (i + 1) = exists_tangent_cone Z := rfl

theorem singleBlowupMarked_obj_zero :
    (singleBlowupMarked p I m E Z hSmooth31 hNormalCrossings2 hSplit23 hIdx8).toBlowupSequenceData.obj 0 = X := rfl

theorem singleBlowupMarked_map_zero :
    (singleBlowupMarked p I m E Z hSmooth31 hNormalCrossings2 hSplit23 hIdx8).toBlowupSequenceData.map 0 = exists_tangent_cone.proj Z := rfl

theorem singleBlowupMarked_proj_one :
    (singleBlowupMarked p I m E Z hSmooth31 hNormalCrossings2 hSplit23 hIdx8).proj 1 = exists_tangent_cone.proj Z := rfl

theorem singleBlowupMarked_center_zero :
    (singleBlowupMarked p I m E Z hSmooth31 hNormalCrossings2 hSplit23 hIdx8).toBlowupSequenceData.center 0 = Z := rfl

theorem singleBlowupMarked_ideal_one :
    (singleBlowupMarked p I m E Z hSmooth31 hNormalCrossings2 hSplit23 hIdx8).ideal 1 =
      frobeniusRootMatrix (I.comap (exists_tangent_cone.proj Z)) (Z.comap (exists_tangent_cone.proj Z)) m := rfl

theorem singleBlowupMarked_boundary_one :
    (singleBlowupMarked p I m E Z hSmooth31 hNormalCrossings2 hSplit23 hIdx8).boundary 1 =
      E.map (strictTransformIdeal (exists_tangent_cone.proj Z) Z) ++ [exceptionalIdeal (exists_tangent_cone.proj Z) Z] := rfl

end MarkedBlowupSequenceData

end SchemeGeometry
