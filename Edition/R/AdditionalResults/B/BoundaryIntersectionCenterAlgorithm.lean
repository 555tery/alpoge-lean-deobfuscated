/- Reading edition
Defines a blowup algorithm that selects boundary intersections by minimal cardinality,
maximal generic order and binary priority, then iterates while the selected center is
admissible.
-/

import Mathlib
import R.AdditionalResults.B.BlowupExistenceByAffineGluing
import R.AdditionalResults.E.EtaleCoordinatesForNormalCrossings
import R.AdditionalResults.I.IdealSheafStalkOrdersAndLoci
import R.AdditionalResults.E.ExplicitBlowupSequenceConversions
import R.AdditionalResults.C.ConcatenationOfBlowupSequences
import R.AdditionalResults.C.ControlledBlowupSequences
import R.AdditionalResults.R.ResolutionProblemsAndMarkedBlowupSequences
import R.AdditionalResults.S.SingleBlowupMarkedSequence
import R.AdditionalResults.F.FunctorialResolutionByBlowupTowers

universe u

open CategoryTheory AlgebraicGeometry

noncomputable section

namespace SchemeGeometry

section Combinatorics

variable {Y : Scheme.{u}}

def boundaryIntersectionIdeal (L : List Y.IdealSheafData) (J : Finset (Fin L.length)) : Y.IdealSheafData :=
  ⨆ j ∈ J, L.get j

@[simp]
theorem boundary_intersection_ideal_eq (L : List Y.IdealSheafData) (J : Finset (Fin L.length)) :
    boundaryIntersectionIdeal L J = ⨆ j ∈ J, L.get j := rfl

def minimalComponents (L : List Y.IdealSheafData) (J : Finset (Fin L.length)) : Set (Set ↥Y) :=
  {C | IsIrreducible C ∧ C ⊆ ((boundaryIntersectionIdeal L J).support : Set ↥Y) ∧
    ∀ C' : Set ↥Y, IsIrreducible C' → C ⊆ C' → C' ⊆ ((boundaryIntersectionIdeal L J).support : Set ↥Y) → C' = C}

open Classical in
def genericOrder (I : Y.IdealSheafData) (C : Set ↥Y) : ℕ∞ :=
  if h : IsIrreducible C then orderAt I h.genericPoint else 0

def IsEligibleBoundaryComponent (I : Y.IdealSheafData) (m : ℕ) (L : List Y.IdealSheafData) (r : ℕ)
    (J : Finset (Fin L.length)) (C : Set ↥Y) : Prop :=
  J.card = r ∧ C ∈ minimalComponents L J ∧ (m : ℕ∞) ≤ genericOrder I C

def minBoundaryCardinality (I : Y.IdealSheafData) (m : ℕ) (L : List Y.IdealSheafData) : ℕ :=
  sInf {r : ℕ | 1 ≤ r ∧ ∃ (J : Finset (Fin L.length)) (C : Set ↥Y), IsEligibleBoundaryComponent I m L r J C}

def exponentR2 (I : Y.IdealSheafData) (m : ℕ) (L : List Y.IdealSheafData) : ℕ∞ :=
  ⨆ (J : Finset (Fin L.length)) (C : Set ↥Y)
    (_ : IsEligibleBoundaryComponent I m L (minBoundaryCardinality I m L) J C), genericOrder I C

def IsMaximizingPair (I : Y.IdealSheafData) (m : ℕ) (L : List Y.IdealSheafData)
    (J : Finset (Fin L.length)) : Prop :=
  ∃ C : Set ↥Y, IsEligibleBoundaryComponent I m L (minBoundaryCardinality I m L) J C ∧ genericOrder I C = exponentR2 I m L

def boundaryIndexCode {n : ℕ} (J : Finset (Fin n)) : ℕ :=
  ∑ j ∈ J, 2 ^ (n - 1 - (j : ℕ))

def maxBoundaryIndexCode (I : Y.IdealSheafData) (m : ℕ) (L : List Y.IdealSheafData) : ℕ :=
  sSup {c : ℕ | ∃ J : Finset (Fin L.length), IsMaximizingPair I m L J ∧ boundaryIndexCode J = c}

open Classical in
def selectedBoundaryIndices (I : Y.IdealSheafData) (m : ℕ) (L : List Y.IdealSheafData) :
    Finset (Fin L.length) :=
  if h : ∃ J : Finset (Fin L.length), IsMaximizingPair I m L J ∧ boundaryIndexCode J = maxBoundaryIndexCode I m L then
    h.choose
  else ∅

def selectedComponentUnion (I : Y.IdealSheafData) (m : ℕ) (L : List Y.IdealSheafData) : Set ↥Y :=
  ⋃₀ {C : Set ↥Y |
    IsEligibleBoundaryComponent I m L (minBoundaryCardinality I m L) (selectedBoundaryIndices I m L) C ∧ genericOrder I C = exponentR2 I m L}

def openImageIdeal {V : Scheme.{u}} (ι : V ⟶ Y) (S : Set ↥V) (hS : IsOpen S) : Y.IdealSheafData :=
  AlgebraicGeometry.Scheme.Hom.ker
    (AlgebraicGeometry.Scheme.Opens.ι (X := V) ⟨S, hS⟩ ≫ ι)

open Classical in
def selectedBoundaryCenter (I : Y.IdealSheafData) (m : ℕ) (L : List Y.IdealSheafData) : Y.IdealSheafData :=
  if h : minBoundaryCardinality I m L ≠ 0 ∧
      IsOpen (⇑(boundaryIntersectionIdeal L (selectedBoundaryIndices I m L)).subschemeι.base ⁻¹' selectedComponentUnion I m L) then
    openImageIdeal (boundaryIntersectionIdeal L (selectedBoundaryIndices I m L)).subschemeι
      (⇑(boundaryIntersectionIdeal L (selectedBoundaryIndices I m L)).subschemeι.base ⁻¹' selectedComponentUnion I m L) h.2
  else ⊤

end Combinatorics

namespace MarkedBlowupSequenceData

section StratumAux

variable {k : Type u} [Field k] {X : Scheme.{u}} {p : X ⟶ Spec (CommRingCat.of k)}
  {I : X.IdealSheafData} {m : ℕ} {E : List X.IdealSheafData}

def terminalBoundaryCenter (d : MarkedBlowupSequenceData p I m E) : (d.obj d.length).IdealSheafData :=
  selectedBoundaryCenter (d.ideal d.length) m (d.boundary d.length)

def BoundaryCenterAdmissible (d : MarkedBlowupSequenceData p I m E) : Prop :=
  terminalBoundaryCenter d ≠ ⊤ ∧
  AlgebraicGeometry.Smooth ((terminalBoundaryCenter d).subschemeι ≫ d.proj d.length ≫ p) ∧
  CenterHasNormalCrossings (d.proj d.length ≫ p) (terminalBoundaryCenter d) (d.boundary d.length) ∧
  (((terminalBoundaryCenter d).support : Set ↥(d.obj d.length)) ⊆ orderLocus (d.ideal d.length) m) ∧
  (∃ B : (exists_tangent_cone (terminalBoundaryCenter d)).IdealSheafData,
    ((terminalBoundaryCenter d).comap (exists_tangent_cone.proj (terminalBoundaryCenter d))) ^ m * B =
      (d.ideal d.length).comap (exists_tangent_cone.proj (terminalBoundaryCenter d)))

open Classical in
def boundaryCenterStep (hinv : IsoTransportAxioms.{u}) (d : MarkedBlowupSequenceData p I m E) :
    MarkedBlowupSequenceData p I m E :=
  if h : BoundaryCenterAdmissible d then
    d.append4
      (singleBlowupMarked (d.proj d.length ≫ p) (d.ideal d.length) m (d.boundary d.length)
        (terminalBoundaryCenter d) h.2.1 h.2.2.1 h.2.2.2.1 h.2.2.2.2) hinv
  else d

def iterateBoundaryCenterStep (hinv : IsoTransportAxioms.{u}) (d : MarkedBlowupSequenceData p I m E) :
    ℕ → MarkedBlowupSequenceData p I m E
  | 0 => d
  | (n + 1) => boundaryCenterStep hinv (iterateBoundaryCenterStep hinv d n)

theorem iterate_boundary_center_step_zero (hinv : IsoTransportAxioms.{u}) (d : MarkedBlowupSequenceData p I m E) :
    iterateBoundaryCenterStep hinv d 0 = d := rfl

theorem iterate_boundary_center_step_succ (hinv : IsoTransportAxioms.{u}) (d : MarkedBlowupSequenceData p I m E) (n : ℕ) :
    iterateBoundaryCenterStep hinv d (n + 1) = boundaryCenterStep hinv (iterateBoundaryCenterStep hinv d n) := rfl

def BoundaryCenterLengthStable (hinv : IsoTransportAxioms.{u}) (d : MarkedBlowupSequenceData p I m E) (n : ℕ) : Prop :=
  (iterateBoundaryCenterStep hinv d (n + 1)).length = (iterateBoundaryCenterStep hinv d n).length

end StratumAux

end MarkedBlowupSequenceData

section Seq

variable {k : Type u} [Field k] {X : Scheme.{u}}

def boundaryCenterSequence (hinv : IsoTransportAxioms.{u}) (p : X ⟶ Spec (CommRingCat.of k))
    (I : X.IdealSheafData) (m : ℕ) (E : List X.IdealSheafData) : MarkedBlowupSequenceData p I m E :=
  MarkedBlowupSequenceData.iterateBoundaryCenterStep hinv (trivialMarkedData p I m E)
    (sInf {n : ℕ | MarkedBlowupSequenceData.BoundaryCenterLengthStable hinv (trivialMarkedData p I m E) n})

end Seq

def boundaryCenterAlgorithm (hinv : IsoTransportAxioms.{u}) : ResolutionAlgorithm.{u} :=
  fun T => (boundaryCenterSequence hinv T.structureMap2 T.ideal T.mult T.boundary).toPrincipalization2

theorem boundary_center_algorithm_eq (hinv : IsoTransportAxioms.{u}) (T : ResolutionProblem.{u}) :
    boundaryCenterAlgorithm hinv T =
      (boundaryCenterSequence hinv T.structureMap2 T.ideal T.mult T.boundary).toPrincipalization2 := rfl

end SchemeGeometry

end
