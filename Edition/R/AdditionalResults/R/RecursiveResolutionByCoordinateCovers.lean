/- Reading edition
Defines a recursive resolution procedure using affine coordinate covers, successive ideal
transforms, boundary simplification and optional descent of blowup sequences.
-/

import Mathlib
import R.AdditionalResults.B.BlowupSequenceComparisonRelations
import R.AdditionalResults.S.StrictTransformsAndExceptionalFactors
import R.AdditionalResults.E.EtaleCoordinatesForNormalCrossings
import R.AdditionalResults.I.IdealSheafStalkOrdersAndLoci
import R.AdditionalResults.A.AffineEtaleCoversByOpenCoproducts
import R.AdditionalResults.I.IdealPowerBoundsAndProductContainment
import R.AdditionalResults.W.WeightedDerivativeIdealFiltration
import R.AdditionalResults.M.MarkedIdealTowerCompatibility
import R.AdditionalResults.B.BoundaryAndResidualOrderResolution
import R.AdditionalResults.E.ExplicitBlowupSequenceConversions
import R.AdditionalResults.C.ConcatenationOfBlowupSequences
import R.AdditionalResults.M.MarkedBlowupSequencesFromControlledTransforms
import R.AdditionalResults.C.ControlledBlowupSequences
import R.AdditionalResults.R.ResolutionProblemsAndMarkedBlowupSequences
import R.AdditionalResults.F.FunctorialResolutionByBlowupTowers

universe u

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry

open scoped Classical

noncomputable section

namespace SchemeGeometry

namespace CoordinateCoverResolution

def emptyResolution (T : ResolutionProblem.{u}) : T.Resolution3 :=
  (trivialMarkedData T.structureMap2 T.ideal T.mult T.boundary).toPrincipalization2

def IsAdaptedCoordinate (k : Type u) [Field k] {X : Scheme.{u}}
    (p : X ⟶ Spec (CommRingCat.of k)) [LocallyOfFiniteType p]
    (I : X.IdealSheafData) (m : ℕ) {U : X.Opens} {n : ℕ}
    (c : JacobianChart p U n) (j : Fin n) : Prop :=
  c.coordinateIdeal {j} ≤ restrictIdeal2 (penultimateIdeal k p I m) U

structure CoordinateCoverData (T : ResolutionProblem.{u}) : Type (u + 1) where
  idx : Type u
  indexInstance : Finite idx
  opens : idx → T.scheme.Opens
  ideals3 : (i : idx) → (opens i).toScheme.IdealSheafData

instance finiteIndex2 {T : ResolutionProblem.{u}} (D : CoordinateCoverData T) : Finite D.idx :=
  D.indexInstance

structure IsAdaptedCoordinateCover (T : ResolutionProblem.{u}) (D : CoordinateCoverData T)
    (hft : LocallyOfFiniteType T.structureMap2) (W : T.scheme.IdealSheafData) (μ : ℕ) : Prop where
  covers : iSup D.opens = ⊤
  hOpensAffine : ∀ i : D.idx, IsAffineOpen (D.opens i)
  dichotomy : ∀ i : D.idx,
    (Disjoint (orderLocus W μ) ((D.opens i : T.scheme.Opens) : Set ↥T.scheme) ∧
      D.ideals3 i = ⊤) ∨
    (∃ (n : ℕ) (c : JacobianChart T.structureMap2 (D.opens i) n) (j : Fin n),
      D.ideals3 i = c.coordinateIdeal {j} ∧
        @IsAdaptedCoordinate T.base _ T.scheme T.structureMap2 hft W μ (D.opens i) n c j)

def trivialCoordinateCover (T : ResolutionProblem.{u}) : CoordinateCoverData T where
  idx := PUnit.{u + 1}
  indexInstance := inferInstance
  opens := fun _ => ⊤
  ideals3 := fun _ => ⊤

def chooseCoordinateCover (T : ResolutionProblem.{u}) (hft : LocallyOfFiniteType T.structureMap2)
    (W : T.scheme.IdealSheafData) (μ : ℕ) : CoordinateCoverData T :=
  if h : ∃ D : CoordinateCoverData T, IsAdaptedCoordinateCover T D hft W μ then h.choose else trivialCoordinateCover T

def CoordinateCoverData.total_layout_size_le {T : ResolutionProblem.{u}} (D : CoordinateCoverData T) : Scheme.{u} :=
  openCoproduct T.scheme D.opens

def CoordinateCoverData.coverProjection {T : ResolutionProblem.{u}} (D : CoordinateCoverData T) : D.total_layout_size_le ⟶ T.scheme :=
  openCoproductMap T.scheme D.opens

def CoordinateCoverData.ι {T : ResolutionProblem.{u}} (D : CoordinateCoverData T) (i : D.idx) :
    (D.opens i).toScheme ⟶ D.total_layout_size_le :=
  Sigma.ι (fun i => (D.opens i).toScheme) i

def CoordinateCoverData.coverCoordinateIdeal {T : ResolutionProblem.{u}} (D : CoordinateCoverData T) : D.total_layout_size_le.IdealSheafData :=
  ⨅ i : D.idx, pushforwardIdeal (D.ι i) (D.ideals3 i)

def CoordinateCoverData.coverProblem {T : ResolutionProblem.{u}} (D : CoordinateCoverData T) (W : T.scheme.IdealSheafData)
    (μ : ℕ) : ResolutionProblem.{u} where
  base := T.base
  instField := T.instField
  scheme := D.total_layout_size_le
  structureMap2 := D.coverProjection ≫ T.structureMap2
  ideal := W.comap D.coverProjection
  mult := μ
  boundary := T.boundary.map (fun placeDividesInt => placeDividesInt.comap D.coverProjection)

section ChartCover

variable {k : Type u} [Field k] {X : Scheme.{u}} {p : X ⟶ Spec (CommRingCat.of k)}
  {I : X.IdealSheafData} {m : ℕ} {E : List X.IdealSheafData}

def transformAt (s : MarkedBlowupSequenceData p I m E) (H : X.IdealSheafData) :
    (i : ℕ) → (s.obj i).IdealSheafData
  | 0 => H.comap s.isoZero.hom
  | i + 1 => strictTransformIdeal (s.map i) (s.center i) (transformAt s H i)

theorem transformAt_zero (s : MarkedBlowupSequenceData p I m E) (H : X.IdealSheafData) :
    transformAt s H 0 = H.comap s.isoZero.hom := rfl

theorem transformAt_succ (s : MarkedBlowupSequenceData p I m E) (H : X.IdealSheafData) (i : ℕ) :
    transformAt s H (i + 1) =
      strictTransformIdeal (s.map i) (s.center i) (transformAt s H i) := rfl

def finalTransform (s : MarkedBlowupSequenceData p I m E) (H : X.IdealSheafData) :
    (s.obj s.length).IdealSheafData :=
  transformAt s H s.length

theorem finalTransform_eq_transformAt (s : MarkedBlowupSequenceData p I m E) (H : X.IdealSheafData) :
    finalTransform s H = transformAt s H s.length := rfl

def admissibleContinuation (s : MarkedBlowupSequenceData p I m E) (d : BlowupSequenceData (s.obj s.length)) :
    Option (MarkedBlowupSequenceData (s.proj s.length ≫ p) (s.ideal s.length) m (s.boundary s.length)) :=
  if h : d.MarkedAdmissible (s.proj s.length ≫ p) (s.ideal s.length) m (s.boundary s.length) then
    some (d.toMarked (s.proj s.length ≫ p) (s.ideal s.length) m (s.boundary s.length) h)
  else
    none

def appendIfAdmissible (hinv : IsoTransportAxioms.{u}) (s : MarkedBlowupSequenceData p I m E)
    (d : BlowupSequenceData (s.obj s.length)) : MarkedBlowupSequenceData p I m E :=
  match admissibleContinuation s d with
  | some t => s.append4 t hinv
  | none => s

end ChartCover

def auxiliaryIdeal (S : ResolutionProblem.{u}) (hft : LocallyOfFiniteType S.structureMap2) :
    S.scheme.IdealSheafData :=
  @coefficientIdeal S.base _ _ S.scheme S.structureMap2 hft S.ideal S.mult

def transformedAuxiliaryProblem (S : ResolutionProblem.{u})
    (s : MarkedBlowupSequenceData S.structureMap2 S.ideal S.mult S.boundary)
    (hft : LocallyOfFiniteType (s.proj s.length ≫ S.structureMap2))
    (extra : List (s.obj s.length).IdealSheafData) (keep : ℕ) : ResolutionProblem.{u} where
  base := S.base
  instField := S.instField
  scheme := s.obj s.length
  structureMap2 := s.proj s.length ≫ S.structureMap2
  ideal :=
    @coefficientIdeal S.base _ _ (s.obj s.length) (s.proj s.length ≫ S.structureMap2) hft
      (s.ideal s.length) S.mult
  mult := coefficientWeight2 S.mult
  boundary := extra ++ (s.boundary s.length).drop keep

def appendRecursiveResolution (hinv : IsoTransportAxioms.{u}) (T : ResolutionProblem.{u})
    (rc : ∀ S : ResolutionProblem.{u}, S.dim ≤ T.dim → ℕ → S.Resolution3)
    (S : ResolutionProblem.{u}) (s : MarkedBlowupSequenceData S.structureMap2 S.ideal S.mult S.boundary)
    (extra : List (s.obj s.length).IdealSheafData) (keep : ℕ) (offset5 : ℕ) :
    MarkedBlowupSequenceData S.structureMap2 S.ideal S.mult S.boundary :=
  if hft : LocallyOfFiniteType (s.proj s.length ≫ S.structureMap2) then
    if hdim : (transformedAuxiliaryProblem S s hft extra keep).dim ≤ T.dim then
      appendIfAdmissible hinv s
        (BlowupSequenceData.ofBlowupSequence (rc (transformedAuxiliaryProblem S s hft extra keep) hdim offset5).toBlowupSequence2)
    else s
  else s

def iterateBoundaryResolution (hinv : IsoTransportAxioms.{u}) (T : ResolutionProblem.{u})
    (rc : ∀ S : ResolutionProblem.{u}, S.dim ≤ T.dim → ℕ → S.Resolution3) (S : ResolutionProblem.{u}) :
    ℕ → MarkedBlowupSequenceData S.structureMap2 S.ideal S.mult S.boundary
  | 0 => trivialMarkedData S.structureMap2 S.ideal S.mult S.boundary
  | j + 1 => appendRecursiveResolution hinv T rc S (iterateBoundaryResolution hinv T rc S j) [] 0 j

def resolveWithCoordinateIdeal (hinv : IsoTransportAxioms.{u}) (T : ResolutionProblem.{u})
    (rc : ∀ S : ResolutionProblem.{u}, S.dim ≤ T.dim → ℕ → S.Resolution3) (S : ResolutionProblem.{u})
    (H : S.scheme.IdealSheafData) : MarkedBlowupSequenceData S.structureMap2 S.ideal S.mult S.boundary :=
  appendRecursiveResolution hinv T rc S (iterateBoundaryResolution hinv T rc S S.boundary.length)
    [finalTransform (iterateBoundaryResolution hinv T rc S S.boundary.length) H] S.boundary.length 0

def exists_factor_of_surjective (T S : ResolutionProblem.{u}) (φ : S.scheme ⟶ T.scheme)
    (s : MarkedBlowupSequenceData S.structureMap2 S.ideal S.mult S.boundary) :
    Option (BlowupSequenceData T.scheme) :=
  if h : ∃ d : BlowupSequenceData T.scheme,
      IsSequencePullback φ s.toBlowupSequenceData.toBlowupSequence d.toBlowupSequence then
    some h.choose
  else
    none

def resolutionOfSequence (T : ResolutionProblem.{u}) (d : BlowupSequenceData T.scheme) : T.Resolution3 :=
  if h : d.MarkedAdmissible T.structureMap2 T.ideal T.mult T.boundary then
    (d.toMarked T.structureMap2 T.ideal T.mult T.boundary h).toPrincipalization2
  else
    emptyResolution T

def removeUnitBoundary (T : ResolutionProblem.{u}) : ResolutionProblem.{u} :=
  T.withBoundary (T.boundary.filter (fun D => decide (D ≠ ⊤)))

theorem removeUnitBoundary_eq (T : ResolutionProblem.{u}) :
    removeUnitBoundary T = T.withBoundary (T.boundary.filter (fun D => decide (D ≠ ⊤))) := rfl

@[simp] theorem removeUnitBoundary_base (T : ResolutionProblem.{u}) : (removeUnitBoundary T).base = T.base := rfl

@[simp] theorem removeUnitBoundary_scheme (T : ResolutionProblem.{u}) : (removeUnitBoundary T).scheme = T.scheme := rfl

@[simp] theorem removeUnitBoundary_structureMap (T : ResolutionProblem.{u}) : (removeUnitBoundary T).structureMap2 = T.structureMap2 := rfl

@[simp] theorem removeUnitBoundary_ideal (T : ResolutionProblem.{u}) : (removeUnitBoundary T).ideal = T.ideal := rfl

@[simp] theorem removeUnitBoundary_mult (T : ResolutionProblem.{u}) : (removeUnitBoundary T).mult = T.mult := rfl

@[simp] theorem removeUnitBoundary_dim (T : ResolutionProblem.{u}) : (removeUnitBoundary T).dim = T.dim := rfl

theorem removeUnitBoundary_boundary (T : ResolutionProblem.{u}) :
    (removeUnitBoundary T).boundary = T.boundary.filter (fun D => decide (D ≠ ⊤)) := rfl

def resolveStandardProblem (hinv : IsoTransportAxioms.{u}) (T : ResolutionProblem.{u})
    (rc : ∀ S : ResolutionProblem.{u}, S.dim ≤ T.dim → ℕ → S.Resolution3) (hWitness : T.IsStandard) : T.Resolution3 :=
  have hft : LocallyOfFiniteType (removeUnitBoundary T).structureMap2 := hWitness.locallyOfFiniteType
  let W := auxiliaryIdeal (removeUnitBoundary T) hft
  let μ := coefficientWeight2 (removeUnitBoundary T).mult
  let D := chooseCoordinateCover (removeUnitBoundary T) hft W μ
  let S := D.coverProblem W μ
  match exists_factor_of_surjective (removeUnitBoundary T) S D.coverProjection (resolveWithCoordinateIdeal hinv (removeUnitBoundary T) rc S D.coverCoordinateIdeal) with
  | some d => resolutionOfSequence T d
  | none => emptyResolution T

def nodePositions (hinv : IsoTransportAxioms.{u}) (T : ResolutionProblem.{u})
    (rc : ∀ S : ResolutionProblem.{u}, S.dim ≤ T.dim → ℕ → S.Resolution3) : T.Resolution3 :=
  if hWitness : T.IsStandard then
    if orderLocus T.ideal T.mult = ∅ then emptyResolution T else resolveStandardProblem hinv T rc hWitness
  else
    emptyResolution T

theorem resolution_eq_empty_of_orderLocus_empty (hinv : IsoTransportAxioms.{u}) (T : ResolutionProblem.{u})
    (rc : ∀ S : ResolutionProblem.{u}, S.dim ≤ T.dim → ℕ → S.Resolution3) (hWitness : T.IsStandard)
    (h : orderLocus T.ideal T.mult = ∅) : nodePositions hinv T rc = emptyResolution T := by
  unfold nodePositions
  rw [dif_pos hWitness, if_pos h]

def recursiveResolutionStep (hinv : IsoTransportAxioms.{u}) :
    ∀ T : ResolutionProblem.{u}, (∀ S : ResolutionProblem.{u}, S.dim ≤ T.dim → ℕ → S.Resolution3) → T.Resolution3 :=
  fun T rc => nodePositions hinv T rc

end CoordinateCoverResolution

end SchemeGeometry

end
