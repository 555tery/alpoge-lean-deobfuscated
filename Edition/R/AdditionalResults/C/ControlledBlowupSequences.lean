/- Reading edition
Defines individual blowup steps and sequences with smooth centers, controlled ideal
transforms, and evolving boundaries, and characterizes termination by the final ideal
being the unit ideal.
-/

import Mathlib
import R.AdditionalResults.S.StrictTransformsAndExceptionalFactors
import R.AdditionalResults.E.EtaleCoordinatesForNormalCrossings
import R.AdditionalResults.F.FunctorialResolutionByBlowupTowers

universe u

open CategoryTheory CategoryTheory.Limits Opposite AlgebraicGeometry TopologicalSpace

noncomputable section

namespace SchemeGeometry

structure ControlledBlowupStep {k : Type u} [Field k] {X : Scheme.{u}}
    (p : X ⟶ Spec (CommRingCat.of k)) (I : X.IdealSheafData)
    (E : List X.IdealSheafData) : Type (u + 1) where
  center : X.IdealSheafData
  smooth_component_union_center : AlgebraicGeometry.Smooth (center.subschemeι ≫ p)
  component_union_has_normal_crossings : CenterHasNormalCrossings p center E
  hIdealCenter : IdealContainedIn I center
  obj : Scheme.{u}
  map : obj ⟶ X
  stepSpec : isBlowup map center
  transform2 : obj.IdealSheafData
  exceptionalMulTransform : exceptionalIdeal map center * transform2 = I.comap map

namespace ControlledBlowupStep

variable {k : Type u} [Field k] {X : Scheme.{u}} {p : X ⟶ Spec (CommRingCat.of k)}
  {I : X.IdealSheafData} {E : List X.IdealSheafData}

def structureMap2 (s : ControlledBlowupStep p I E) : s.obj ⟶ Spec (CommRingCat.of k) := s.map ≫ p

theorem structure_map_def2 (s : ControlledBlowupStep p I E) : s.structureMap2 = s.map ≫ p := rfl

def exceptional2 (s : ControlledBlowupStep p I E) : s.obj.IdealSheafData :=
  exceptionalIdeal s.map s.center

theorem exceptional_eq_comap (s : ControlledBlowupStep p I E) : s.exceptional2 = s.center.comap s.map := rfl

def boundary2 (s : ControlledBlowupStep p I E) : List s.obj.IdealSheafData :=
  E.map (strictTransformIdeal s.map s.center) ++ [s.exceptional2]

theorem boundary_def (s : ControlledBlowupStep p I E) :
    s.boundary2 = E.map (strictTransformIdeal s.map s.center) ++ [s.exceptional2] := rfl

theorem controlled_transform (s : ControlledBlowupStep p I E) :
    IsExceptionalQuotient s.map s.center I s.transform2 := s.exceptionalMulTransform

end ControlledBlowupStep

structure ControlledBlowupSequence {k : Type u} [Field k] {X : Scheme.{u}}
    (p : X ⟶ Spec (CommRingCat.of k)) (I : X.IdealSheafData)
    (E : List X.IdealSheafData) extends BlowupSequence2 X where
  ideal : ∀ i : ℕ, (toBlowupSequence2.modelOver i).IdealSheafData
  boundary : ∀ i : ℕ, List (toBlowupSequence2.modelOver i).IdealSheafData
  boundary5 : ideal 0 = I.comap (toBlowupSequence2.structureMap2 0)
  boundary_zero : boundary 0 = E.map (fun D => D.comap (toBlowupSequence2.structureMap2 0))
  smooth_component_union_center : ∀ i, i < toBlowupSequence2.length →
    AlgebraicGeometry.Smooth
      ((toBlowupSequence2.center i).subschemeι ≫ toBlowupSequence2.structureMap2 i ≫ p)
  component_union_has_normal_crossings : ∀ i, i < toBlowupSequence2.length →
    CenterHasNormalCrossings (toBlowupSequence2.structureMap2 i ≫ p) (toBlowupSequence2.center i) (boundary i)
  hIdealCenter : ∀ i, i < toBlowupSequence2.length →
    IdealContainedIn (ideal i) (toBlowupSequence2.center i)
  idealStep : ∀ i, i < toBlowupSequence2.length →
    exceptionalIdeal (toBlowupSequence2.stepMap2 i) (toBlowupSequence2.center i) * ideal (i + 1) =
      (ideal i).comap (toBlowupSequence2.stepMap2 i)
  boundaryStep : ∀ i, i < toBlowupSequence2.length →
    boundary (i + 1) =
      (boundary i).map (strictTransformIdeal (toBlowupSequence2.stepMap2 i) (toBlowupSequence2.center i)) ++
        [exceptionalIdeal (toBlowupSequence2.stepMap2 i) (toBlowupSequence2.center i)]

namespace ControlledBlowupSequence

variable {k : Type u} [Field k] {X : Scheme.{u}} {p : X ⟶ Spec (CommRingCat.of k)}
  {I : X.IdealSheafData} {E : List X.IdealSheafData}

def stageStructureMap2 (s : ControlledBlowupSequence p I E) (i : ℕ) :
    s.toBlowupSequence2.modelOver i ⟶ Spec (CommRingCat.of k) :=
  s.toBlowupSequence2.structureMap2 i ≫ p

theorem stage_structure_map_def (s : ControlledBlowupSequence p I E) (i : ℕ) :
    s.stageStructureMap2 i = s.toBlowupSequence2.structureMap2 i ≫ p := rfl

theorem center_smooth (s : ControlledBlowupSequence p I E) (i : ℕ) (h : i < s.toBlowupSequence2.length) :
    AlgebraicGeometry.Smooth ((s.toBlowupSequence2.center i).subschemeι ≫ s.stageStructureMap2 i) :=
  s.smooth_component_union_center i h

theorem center_boundary_compatible (s : ControlledBlowupSequence p I E) (i : ℕ) (h : i < s.toBlowupSequence2.length) :
    CenterHasNormalCrossings (s.stageStructureMap2 i) (s.toBlowupSequence2.center i) (s.boundary i) :=
  s.component_union_has_normal_crossings i h

def exceptional2 (s : ControlledBlowupSequence p I E) (i : ℕ) : (s.toBlowupSequence2.modelOver (i + 1)).IdealSheafData :=
  exceptionalIdeal (s.toBlowupSequence2.stepMap2 i) (s.toBlowupSequence2.center i)

theorem exceptional_eq_comap (s : ControlledBlowupSequence p I E) (i : ℕ) :
    s.exceptional2 i = (s.toBlowupSequence2.center i).comap (s.toBlowupSequence2.stepMap2 i) := rfl

theorem controlled_transform_at (s : ControlledBlowupSequence p I E) (i : ℕ)
    (h : i < s.toBlowupSequence2.length) :
    IsExceptionalQuotient (s.toBlowupSequence2.stepMap2 i) (s.toBlowupSequence2.center i)
      (s.ideal i) (s.ideal (i + 1)) :=
  s.idealStep i h

theorem boundary_succ (s : ControlledBlowupSequence p I E) (i : ℕ) (h : i < s.toBlowupSequence2.length) :
    s.boundary (i + 1) =
      (s.boundary i).map
          (strictTransformIdeal (s.toBlowupSequence2.stepMap2 i) (s.toBlowupSequence2.center i)) ++
        [s.exceptional2 i] :=
  s.boundaryStep i h

def finalIdeal (s : ControlledBlowupSequence p I E) :
    (s.toBlowupSequence2.modelOver s.toBlowupSequence2.length).IdealSheafData :=
  s.ideal s.toBlowupSequence2.length

theorem final_ideal_def (s : ControlledBlowupSequence p I E) :
    s.finalIdeal = s.ideal s.toBlowupSequence2.length := rfl

def finalBoundary (s : ControlledBlowupSequence p I E) :
    List (s.toBlowupSequence2.modelOver s.toBlowupSequence2.length).IdealSheafData :=
  s.boundary s.toBlowupSequence2.length

theorem final_boundary_def (s : ControlledBlowupSequence p I E) :
    s.finalBoundary = s.boundary s.toBlowupSequence2.length := rfl

def isResolved (s : ControlledBlowupSequence p I E) : Prop := s.finalIdeal = ⊤

theorem is_resolved_iff_final_ideal_eq_top (s : ControlledBlowupSequence p I E) : s.isResolved ↔ s.finalIdeal = ⊤ := Iff.rfl

end ControlledBlowupSequence

end SchemeGeometry
