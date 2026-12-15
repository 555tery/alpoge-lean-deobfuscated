/- Reading edition
Defines resolution problems over a field with an ideal, a multiplicity and a boundary,
their standard hypotheses, marked blowup sequences tracking ideals and boundaries, trivial
length-zero algorithms, and conversion to principalization data when multiplicity is one.
-/

import Mathlib
import R.AdditionalResults.S.SequenceTowerTransitionIdentities
import R.AdditionalResults.S.StrictTransformsAndExceptionalFactors
import R.AdditionalResults.E.EtaleCoordinatesForNormalCrossings
import R.AdditionalResults.I.IdealSheafStalkOrdersAndLoci
import R.AdditionalResults.C.ControlledBlowupSequences
import R.AdditionalResults.F.FunctorialResolutionByBlowupTowers

universe u

open CategoryTheory CategoryTheory.Limits Opposite AlgebraicGeometry TopologicalSpace

noncomputable section

namespace SchemeGeometry

def krullDimToNat : WithBot ℕ∞ → ℕ
  | ⊥ => 0
  | (n : ℕ∞) => n.toNat + 1

theorem krullDimToNat_bot : krullDimToNat ⊥ = 0 := rfl

theorem krullDimToNat_coe (n : ℕ∞) : krullDimToNat (n : WithBot ℕ∞) = n.toNat + 1 := rfl

def schemeDimNat (X : Scheme.{u}) : ℕ := krullDimToNat (topologicalKrullDim ↥X)

theorem schemeDimNat_eq (X : Scheme.{u}) : schemeDimNat X = krullDimToNat (topologicalKrullDim ↥X) := rfl

theorem schemeDimNat_le_of_krullDim_le (X Y : Scheme.{u})
    (h : topologicalKrullDim ↥X ≤ topologicalKrullDim ↥Y)
    (hY : topologicalKrullDim ↥Y < ⊤) :
    schemeDimNat X ≤ schemeDimNat Y := by
  rcases eq_or_ne (topologicalKrullDim ↥X) ⊥ with hX | hX
  · simp [schemeDimNat_eq, hX, krullDimToNat_bot]
  · obtain ⟨a, ha⟩ := WithBot.ne_bot_iff_exists.mp hX
    have hNeBot3 : topologicalKrullDim ↥Y ≠ ⊥ := by
      intro hNonneg6
      rw [hNonneg6, le_bot_iff] at h
      exact hX h
    obtain ⟨b, hb⟩ := WithBot.ne_bot_iff_exists.mp hNeBot3
    have hab : a ≤ b := by
      rw [← ha, ← hb] at h
      exact_mod_cast h
    have hbTop : b ≠ ⊤ := by
      intro hbt
      rw [← hb, hbt] at hY
      exact lt_irrefl _ hY
    have haLimit : a ≠ ⊤ := by
      intro hat
      rw [hat, top_le_iff] at hab
      exact hbTop hab
    have hle : a.toNat ≤ b.toNat := by
      lift a to ℕ using haLimit
      lift b to ℕ using hbTop
      simpa using hab
    rw [schemeDimNat_eq X, schemeDimNat_eq Y, ← ha, ← hb, krullDimToNat_coe, krullDimToNat_coe]
    omega

structure ResolutionProblem : Type (u + 1) where
  base : Type u
  [instField : Field base]
  scheme : Scheme.{u}
  structureMap2 : scheme ⟶ Spec (CommRingCat.of base)
  ideal : scheme.IdealSheafData
  mult : ℕ
  boundary : List scheme.IdealSheafData

attribute [instance] ResolutionProblem.instField

theorem ResolutionProblem.mk_eq_iff_scaled_dist_tendsto_zero {k : Type u} [instField9 : Field k] (X : Scheme.{u}) (m : ℕ)
    {p p' : X ⟶ Spec (CommRingCat.of k)} {I I' : X.IdealSheafData}
    {E E' : List X.IdealSheafData} (hp : p = p') (hI : I = I') (hE : E = E') :
    @ResolutionProblem.mk k instField9 X p I m E = @ResolutionProblem.mk k instField9 X p' I' m E' := by
  subst hp
  subst hI
  subst hE
  rfl

abbrev ResolutionProblem.dim (T : ResolutionProblem.{u}) : ℕ := schemeDimNat T.scheme

theorem ResolutionProblem.dim_eq_num_coordinates (T : ResolutionProblem.{u}) : T.dim = schemeDimNat T.scheme := rfl

structure ResolutionProblem.IsStandard (T : ResolutionProblem.{u}) : Prop where
  charZero : CharZero T.base
  locallyOfFiniteType : AlgebraicGeometry.LocallyOfFiniteType T.structureMap2
  ideal_ne_zero : SupportContainsNoComponent T.ideal
  one_le_mult : 1 ≤ T.mult
  valid6 : AlgebraicGeometry.QuasiCompact T.structureMap2
  smooth : AlgebraicGeometry.Smooth T.structureMap2
  hChart8 : IsSimpleNormalCrossings T.structureMap2 T.boundary

theorem ResolutionProblem.IsStandard.charZero_base {T : ResolutionProblem.{u}} (h : T.IsStandard) :
    CharZero T.base := h.charZero

theorem ResolutionProblem.IsStandard.smooth_structureMap {T : ResolutionProblem.{u}} (h : T.IsStandard) :
    AlgebraicGeometry.Smooth T.structureMap2 := h.smooth

theorem ResolutionProblem.IsStandard.locallyOfFiniteType_structureMap {T : ResolutionProblem.{u}} (h : T.IsStandard) :
    AlgebraicGeometry.LocallyOfFiniteType T.structureMap2 := h.locallyOfFiniteType

theorem ResolutionProblem.IsStandard.quasiCompact_structureMap {T : ResolutionProblem.{u}} (h : T.IsStandard) :
    AlgebraicGeometry.QuasiCompact T.structureMap2 := h.valid6

theorem ResolutionProblem.IsStandard.ideal_not_contains_component {T : ResolutionProblem.{u}} (h : T.IsStandard) :
    SupportContainsNoComponent T.ideal := h.ideal_ne_zero

theorem ResolutionProblem.IsStandard.boundary_normalCrossings {T : ResolutionProblem.{u}} (h : T.IsStandard) :
    IsSimpleNormalCrossings T.structureMap2 T.boundary := h.hChart8

theorem ResolutionProblem.IsStandard.one_le_mult2 {T : ResolutionProblem.{u}} (h : T.IsStandard) :
    1 ≤ T.mult := h.one_le_mult

structure MarkedBlowupSequence {k : Type u} [Field k] {X : Scheme.{u}}
    (p : X ⟶ Spec (CommRingCat.of k)) (I : X.IdealSheafData) (m : ℕ)
    (E : List X.IdealSheafData) extends BlowupSequence2 X where
  ideal : ∀ i : ℕ, (toBlowupSequence2.modelOver i).IdealSheafData
  boundary : ∀ i : ℕ, List (toBlowupSequence2.modelOver i).IdealSheafData
  boundary5 : ideal 0 = I.comap toBlowupSequence2.isoZero.hom
  boundary_zero : boundary 0 = E.map (fun D => D.comap toBlowupSequence2.isoZero.hom)
  smooth_component_union_center : ∀ i, i < toBlowupSequence2.length →
    AlgebraicGeometry.Smooth
      ((toBlowupSequence2.center i).subschemeι ≫ toBlowupSequence2.structureMap2 i ≫ p)
  component_union_has_normal_crossings : ∀ i, i < toBlowupSequence2.length →
    CenterHasNormalCrossings (toBlowupSequence2.structureMap2 i ≫ p) (toBlowupSequence2.center i) (boundary i)
  stepValid : ∀ i, i < toBlowupSequence2.length →
    ((toBlowupSequence2.center i).support : Set ↥(toBlowupSequence2.modelOver i)) ⊆ orderLocus (ideal i) m
  idealStep : ∀ i, i < toBlowupSequence2.length →
    exceptionalIdeal (toBlowupSequence2.stepMap2 i) (toBlowupSequence2.center i) ^ m * ideal (i + 1) =
      (ideal i).comap (toBlowupSequence2.stepMap2 i)
  boundaryStep : ∀ i, i < toBlowupSequence2.length →
    boundary (i + 1) =
      (boundary i).map (strictTransformIdeal (toBlowupSequence2.stepMap2 i) (toBlowupSequence2.center i)) ++
        [exceptionalIdeal (toBlowupSequence2.stepMap2 i) (toBlowupSequence2.center i)]

namespace MarkedBlowupSequence

variable {k : Type u} [Field k] {X : Scheme.{u}} {p : X ⟶ Spec (CommRingCat.of k)}
  {I : X.IdealSheafData} {m : ℕ} {E : List X.IdealSheafData}

def stageStructureMap (s : MarkedBlowupSequence p I m E) (i : ℕ) :
    s.toBlowupSequence2.modelOver i ⟶ Spec (CommRingCat.of k) :=
  s.toBlowupSequence2.structureMap2 i ≫ p

theorem stageStructureMap_eq (s : MarkedBlowupSequence p I m E) (i : ℕ) :
    s.stageStructureMap i = s.toBlowupSequence2.structureMap2 i ≫ p := rfl

def exceptional2 (s : MarkedBlowupSequence p I m E) (i : ℕ) :
    (s.toBlowupSequence2.modelOver (i + 1)).IdealSheafData :=
  exceptionalIdeal (s.toBlowupSequence2.stepMap2 i) (s.toBlowupSequence2.center i)

theorem exceptional_eq_comap (s : MarkedBlowupSequence p I m E) (i : ℕ) :
    s.exceptional2 i = (s.toBlowupSequence2.center i).comap (s.toBlowupSequence2.stepMap2 i) := rfl

def finalIdeal (s : MarkedBlowupSequence p I m E) :
    (s.toBlowupSequence2.modelOver s.toBlowupSequence2.length).IdealSheafData :=
  s.ideal s.toBlowupSequence2.length

theorem final_ideal_def (s : MarkedBlowupSequence p I m E) :
    s.finalIdeal = s.ideal s.toBlowupSequence2.length := rfl

def finalBoundary (s : MarkedBlowupSequence p I m E) :
    List (s.toBlowupSequence2.modelOver s.toBlowupSequence2.length).IdealSheafData :=
  s.boundary s.toBlowupSequence2.length

theorem final_boundary_def (s : MarkedBlowupSequence p I m E) :
    s.finalBoundary = s.boundary s.toBlowupSequence2.length := rfl

def isResolved (s : MarkedBlowupSequence p I m E) : Prop :=
  orderLocus s.finalIdeal m = ∅

theorem is_resolved_iff_final_ideal_eq_top (s : MarkedBlowupSequence p I m E) :
    s.isResolved ↔ orderLocus s.finalIdeal m = ∅ := Iff.rfl

end MarkedBlowupSequence

def trivialBlowupSequence (X : Scheme.{u}) : BlowupSequence2 X where
  length := 0
  expTower := (CategoryTheory.Functor.const ℕᵒᵖ).obj X
  isoZero := Iso.refl X
  center := fun _ => ⊥
  stepSpec := fun i hi => absurd hi (Nat.not_lt_zero i)

theorem trivialBlowupSequence_length (X : Scheme.{u}) : (trivialBlowupSequence X).length = 0 := rfl

def trivialMarkedSequence {k : Type u} [Field k] {X : Scheme.{u}}
    (p : X ⟶ Spec (CommRingCat.of k)) (I : X.IdealSheafData) (m : ℕ)
    (E : List X.IdealSheafData) : MarkedBlowupSequence p I m E where
  toBlowupSequence2 := trivialBlowupSequence X
  ideal := fun _ => I.comap (trivialBlowupSequence X).isoZero.hom
  boundary := fun _ => E.map (fun D => D.comap (trivialBlowupSequence X).isoZero.hom)
  boundary5 := rfl
  boundary_zero := rfl
  smooth_component_union_center := fun i hi => absurd hi (Nat.not_lt_zero i)
  component_union_has_normal_crossings := fun i hi => absurd hi (Nat.not_lt_zero i)
  stepValid := fun i hi => absurd hi (Nat.not_lt_zero i)
  idealStep := fun i hi => absurd hi (Nat.not_lt_zero i)
  boundaryStep := fun i hi => absurd hi (Nat.not_lt_zero i)

theorem trivialMarkedSequence_length {k : Type u} [Field k] {X : Scheme.{u}}
    (p : X ⟶ Spec (CommRingCat.of k)) (I : X.IdealSheafData) (m : ℕ)
    (E : List X.IdealSheafData) :
    (trivialMarkedSequence p I m E).toBlowupSequence2.length = 0 := rfl

abbrev ResolutionProblem.Resolution3 (T : ResolutionProblem.{u}) : Type (u + 1) :=
  MarkedBlowupSequence T.structureMap2 T.ideal T.mult T.boundary

def ResolutionAlgorithm : Type (u + 1) := ∀ T : ResolutionProblem.{u}, T.Resolution3

theorem ResolutionAlgorithm.tower_heq_of_eq (L : ResolutionAlgorithm.{u})
    {T T' : ResolutionProblem.{u}} (h : T = T') :
    HEq (L T).toBlowupSequence2 (L T').toBlowupSequence2 := by
  subst h; rfl

def trivialAlgorithm : ResolutionAlgorithm.{u} :=
  fun (T : ResolutionProblem.{u}) => trivialMarkedSequence T.structureMap2 T.ideal T.mult T.boundary

structure AlgorithmPair : Type (u + 1) where
  nodeData : ResolutionAlgorithm.{u}
  nodePositions2 : ResolutionAlgorithm.{u}

def trivialAlgorithmPair : AlgorithmPair.{u} where
  nodeData := trivialAlgorithm
  nodePositions2 := trivialAlgorithm

section Resolution2

variable {k : Type u} [Field k] {X : Scheme.{u}} {p : X ⟶ Spec (CommRingCat.of k)}
  {I : X.IdealSheafData} {m : ℕ} {E : List X.IdealSheafData}

def centersReduced (s : MarkedBlowupSequence p I m E) : Prop :=
  ∀ i, i < s.toBlowupSequence2.length → ∀ J : (s.toBlowupSequence2.modelOver i).IdealSheafData,
    ((s.toBlowupSequence2.center i).support : Set ↥(s.toBlowupSequence2.modelOver i)) ⊆
        (J.support : Set ↥(s.toBlowupSequence2.modelOver i)) →
      J ≤ s.toBlowupSequence2.center i

theorem ideal_zero_eq_comap (s : MarkedBlowupSequence p I m E) :
    s.ideal 0 = I.comap (s.toBlowupSequence2.structureMap2 0) := by
  rw [s.boundary5, s.toBlowupSequence2.stage_map_zero]

theorem boundary_zero_eq_map (s : MarkedBlowupSequence p I m E) :
    s.boundary 0 = E.map (fun D => D.comap (s.toBlowupSequence2.structureMap2 0)) := by
  rw [s.boundary_zero, s.toBlowupSequence2.stage_map_zero]

theorem exceptional_mul_ideal_succ_eq_comap (s : MarkedBlowupSequence p I 1 E) (i : ℕ)
    (h : i < s.toBlowupSequence2.length) :
    exceptionalIdeal (s.toBlowupSequence2.stepMap2 i) (s.toBlowupSequence2.center i) * s.ideal (i + 1) =
      (s.ideal i).comap (s.toBlowupSequence2.stepMap2 i) := by
  have hs := s.idealStep i h
  rwa [pow_one] at hs

theorem ideal_centered_of_centersReduced (s : MarkedBlowupSequence p I 1 E)
    (hmax : centersReduced s) (i : ℕ) (h : i < s.toBlowupSequence2.length) :
    IdealContainedIn (s.ideal i) (s.toBlowupSequence2.center i) := by
  rw [ideal_contained_in_iff]
  refine hmax i h (s.ideal i) ?_
  intro x hx
  have hx' := s.stepValid i h hx
  rw [mem_order_locus_one_iff] at hx'
  exact hx'

def MarkedBlowupSequence.toPrincipalization2 (s : MarkedBlowupSequence p I 1 E) (hmax : centersReduced s) :
    ControlledBlowupSequence p I E where
  toBlowupSequence2 := s.toBlowupSequence2
  ideal := s.ideal
  boundary := s.boundary
  boundary5 := ideal_zero_eq_comap s
  boundary_zero := boundary_zero_eq_map s
  smooth_component_union_center := s.smooth_component_union_center
  component_union_has_normal_crossings := s.component_union_has_normal_crossings
  hIdealCenter := fun i h => ideal_centered_of_centersReduced s hmax i h
  idealStep := fun i h => exceptional_mul_ideal_succ_eq_comap s i h
  boundaryStep := s.boundaryStep

@[simp]
theorem MarkedBlowupSequence.toPrincipalization_tower (s : MarkedBlowupSequence p I 1 E)
    (hmax : centersReduced s) :
    (s.toPrincipalization2 hmax).toBlowupSequence2 = s.toBlowupSequence2 := rfl

@[simp]
theorem MarkedBlowupSequence.toPrincipalization_finalIdeal (s : MarkedBlowupSequence p I 1 E)
    (hmax : centersReduced s) :
    (s.toPrincipalization2 hmax).finalIdeal = s.finalIdeal := rfl

end Resolution2

end SchemeGeometry
