/- Reading edition
Defines a resolution procedure that chooses boundary and residual factors, iterates
recursive resolutions using residual orders globally and on the order locus, then appends
boundary blowups.
-/

import Mathlib
import R.AdditionalResults.I.IdealSheafStalkOrdersAndLoci
import R.AdditionalResults.B.BoundaryIntersectionCenterAlgorithm
import R.AdditionalResults.B.BoundaryMonomialFactorization
import R.AdditionalResults.E.ExplicitBlowupSequenceConversions
import R.AdditionalResults.C.ConcatenationOfBlowupSequences
import R.AdditionalResults.M.MarkedBlowupSequencesFromControlledTransforms
import R.AdditionalResults.C.ControlledBlowupSequences
import R.AdditionalResults.R.ResolutionProblemsAndMarkedBlowupSequences
import R.AdditionalResults.F.FunctorialResolutionByBlowupTowers

universe u

open CategoryTheory AlgebraicGeometry

open scoped Classical

noncomputable section

namespace SchemeGeometry

section Splitting

variable {X : Scheme.{u}}

def chooseBoundaryFactorization (E : List X.IdealSheafData) (I : X.IdealSheafData) :
    X.IdealSheafData × X.IdealSheafData :=
  if h : ∃ q : X.IdealSheafData × X.IdealSheafData, BoundaryFactorization E I q.1 q.2 then
    h.choose
  else (⊤, I)

def boundaryMonomialPart (E : List X.IdealSheafData) (I : X.IdealSheafData) : X.IdealSheafData :=
  (chooseBoundaryFactorization E I).1

def residualPart (E : List X.IdealSheafData) (I : X.IdealSheafData) : X.IdealSheafData :=
  (chooseBoundaryFactorization E I).2

theorem boundary_factorization_of_exists (E : List X.IdealSheafData) (I : X.IdealSheafData)
    (h : ∃ q : X.IdealSheafData × X.IdealSheafData, BoundaryFactorization E I q.1 q.2) :
    BoundaryFactorization E I (boundaryMonomialPart E I) (residualPart E I) := by
  unfold boundaryMonomialPart residualPart chooseBoundaryFactorization
  rw [dif_pos h]
  exact h.choose_spec

end Splitting

section ResolutionAux

variable {X : Scheme.{u}}

def orderSup (N : X.IdealSheafData) : ℕ :=
  sSup {n : ℕ | ∃ x : ↥X, (n : ℕ∞) ≤ orderAt N x}

def orderSupOn (N : X.IdealSheafData) (S : Set ↥X) : ℕ :=
  sSup {n : ℕ | ∃ x ∈ S, (n : ℕ∞) ≤ orderAt N x}

end ResolutionAux

section SequenceAux

variable {k : Type u} [Field k] {X : Scheme.{u}} {p : X ⟶ Spec (CommRingCat.of k)}
  {I : X.IdealSheafData} {m : ℕ} {E : List X.IdealSheafData}

def tryRemarkSequence (s : MarkedBlowupSequenceData p I m E) (J : (s.obj s.length).IdealSheafData) (μ : ℕ)
    (t : MarkedBlowupSequence (s.proj s.length ≫ p) J μ (s.boundary s.length)) :
    Option (MarkedBlowupSequenceData (s.proj s.length ≫ p) (s.ideal s.length) m (s.boundary s.length)) :=
  if h : (BlowupSequenceData.ofBlowupSequence t.toBlowupSequence2).MarkedAdmissible (s.proj s.length ≫ p) (s.ideal s.length) m
      (s.boundary s.length) then
    some ((BlowupSequenceData.ofBlowupSequence t.toBlowupSequence2).toMarked (s.proj s.length ≫ p)
      (s.ideal s.length) m (s.boundary s.length) h)
  else
    none

def appendIfRemarkable (hinv : IsoTransportAxioms.{u}) (s : MarkedBlowupSequenceData p I m E)
    (J : (s.obj s.length).IdealSheafData) (μ : ℕ)
    (t : MarkedBlowupSequence (s.proj s.length ≫ p) J μ (s.boundary s.length)) :
    MarkedBlowupSequenceData p I m E :=
  match tryRemarkSequence s J μ t with
  | some d => s.append4 d hinv
  | none => s

end SequenceAux

section StratumAux

def terminalResolutionProblem (T : ResolutionProblem.{u})
    (s : MarkedBlowupSequenceData T.structureMap2 T.ideal T.mult T.boundary)
    (J : (s.obj s.length).IdealSheafData) (μ : ℕ) : ResolutionProblem.{u} where
  base := T.base
  instField := T.instField
  scheme := s.obj s.length
  structureMap2 := s.proj s.length ≫ T.structureMap2
  ideal := J
  mult := μ
  boundary := s.boundary s.length

def appendRecursiveResolution (hinv : IsoTransportAxioms.{u}) (T : ResolutionProblem.{u})
    (rc : ∀ S : ResolutionProblem.{u}, S.dim ≤ T.dim → S.Resolution3)
    (s : MarkedBlowupSequenceData T.structureMap2 T.ideal T.mult T.boundary)
    (J : (s.obj s.length).IdealSheafData) (μ : ℕ) :
    MarkedBlowupSequenceData T.structureMap2 T.ideal T.mult T.boundary :=
  if h : (terminalResolutionProblem T s J μ).dim ≤ T.dim then
    appendIfRemarkable hinv s J μ (rc (terminalResolutionProblem T s J μ) h)
  else s

def iterateGlobalResidualOrder (hinv : IsoTransportAxioms.{u}) (T : ResolutionProblem.{u})
    (rc : ∀ S : ResolutionProblem.{u}, S.dim ≤ T.dim → S.Resolution3) :
    ℕ → MarkedBlowupSequenceData T.structureMap2 T.ideal T.mult T.boundary
  | 0 => trivialMarkedData T.structureMap2 T.ideal T.mult T.boundary
  | n + 1 =>
    if T.mult ≤
          orderSup (residualPart ((iterateGlobalResidualOrder hinv T rc n).boundary
            (iterateGlobalResidualOrder hinv T rc n).length)
            ((iterateGlobalResidualOrder hinv T rc n).ideal (iterateGlobalResidualOrder hinv T rc n).length)) ∧
        (orderLocus
            (residualPart ((iterateGlobalResidualOrder hinv T rc n).boundary
              (iterateGlobalResidualOrder hinv T rc n).length)
              ((iterateGlobalResidualOrder hinv T rc n).ideal (iterateGlobalResidualOrder hinv T rc n).length))
            (orderSup (residualPart ((iterateGlobalResidualOrder hinv T rc n).boundary
              (iterateGlobalResidualOrder hinv T rc n).length)
              ((iterateGlobalResidualOrder hinv T rc n).ideal
                (iterateGlobalResidualOrder hinv T rc n).length)))).Nonempty then
      appendRecursiveResolution hinv T rc (iterateGlobalResidualOrder hinv T rc n)
        (residualPart ((iterateGlobalResidualOrder hinv T rc n).boundary
          (iterateGlobalResidualOrder hinv T rc n).length)
          ((iterateGlobalResidualOrder hinv T rc n).ideal (iterateGlobalResidualOrder hinv T rc n).length))
        (orderSup (residualPart ((iterateGlobalResidualOrder hinv T rc n).boundary
          (iterateGlobalResidualOrder hinv T rc n).length)
          ((iterateGlobalResidualOrder hinv T rc n).ideal (iterateGlobalResidualOrder hinv T rc n).length)))
    else iterateGlobalResidualOrder hinv T rc n

def globalResidualOrderPhase (hinv : IsoTransportAxioms.{u}) (T : ResolutionProblem.{u})
    (rc : ∀ S : ResolutionProblem.{u}, S.dim ≤ T.dim → S.Resolution3) :
    MarkedBlowupSequenceData T.structureMap2 T.ideal T.mult T.boundary :=
  iterateGlobalResidualOrder hinv T rc (orderSup (residualPart T.boundary T.ideal) + 1)

def iterateResidualOrderOnLocus (hinv : IsoTransportAxioms.{u}) (T : ResolutionProblem.{u})
    (rc : ∀ S : ResolutionProblem.{u}, S.dim ≤ T.dim → S.Resolution3)
    (s₀ : MarkedBlowupSequenceData T.structureMap2 T.ideal T.mult T.boundary) :
    ℕ → MarkedBlowupSequenceData T.structureMap2 T.ideal T.mult T.boundary
  | 0 => s₀
  | n + 1 =>
    if 1 ≤
        orderSupOn
          (residualPart ((iterateResidualOrderOnLocus hinv T rc s₀ n).boundary
            (iterateResidualOrderOnLocus hinv T rc s₀ n).length)
            ((iterateResidualOrderOnLocus hinv T rc s₀ n).ideal (iterateResidualOrderOnLocus hinv T rc s₀ n).length))
          (orderLocus ((iterateResidualOrderOnLocus hinv T rc s₀ n).ideal
            (iterateResidualOrderOnLocus hinv T rc s₀ n).length) T.mult) then
      appendRecursiveResolution hinv T rc (iterateResidualOrderOnLocus hinv T rc s₀ n)
        (residualPart ((iterateResidualOrderOnLocus hinv T rc s₀ n).boundary
            (iterateResidualOrderOnLocus hinv T rc s₀ n).length)
            ((iterateResidualOrderOnLocus hinv T rc s₀ n).ideal (iterateResidualOrderOnLocus hinv T rc s₀ n).length) ^ T.mult ⊔
          (iterateResidualOrderOnLocus hinv T rc s₀ n).ideal (iterateResidualOrderOnLocus hinv T rc s₀ n).length ^
            orderSupOn
              (residualPart ((iterateResidualOrderOnLocus hinv T rc s₀ n).boundary
                (iterateResidualOrderOnLocus hinv T rc s₀ n).length)
                ((iterateResidualOrderOnLocus hinv T rc s₀ n).ideal (iterateResidualOrderOnLocus hinv T rc s₀ n).length))
              (orderLocus ((iterateResidualOrderOnLocus hinv T rc s₀ n).ideal
                (iterateResidualOrderOnLocus hinv T rc s₀ n).length) T.mult))
        (T.mult *
          orderSupOn
            (residualPart ((iterateResidualOrderOnLocus hinv T rc s₀ n).boundary
              (iterateResidualOrderOnLocus hinv T rc s₀ n).length)
              ((iterateResidualOrderOnLocus hinv T rc s₀ n).ideal (iterateResidualOrderOnLocus hinv T rc s₀ n).length))
            (orderLocus ((iterateResidualOrderOnLocus hinv T rc s₀ n).ideal
              (iterateResidualOrderOnLocus hinv T rc s₀ n).length) T.mult))
    else iterateResidualOrderOnLocus hinv T rc s₀ n

def residualOrderOnLocusPhase (hinv : IsoTransportAxioms.{u}) (T : ResolutionProblem.{u})
    (rc : ∀ S : ResolutionProblem.{u}, S.dim ≤ T.dim → S.Resolution3) :
    MarkedBlowupSequenceData T.structureMap2 T.ideal T.mult T.boundary :=
  iterateResidualOrderOnLocus hinv T rc (globalResidualOrderPhase hinv T rc)
    (orderSupOn
      (residualPart ((globalResidualOrderPhase hinv T rc).boundary (globalResidualOrderPhase hinv T rc).length)
        ((globalResidualOrderPhase hinv T rc).ideal (globalResidualOrderPhase hinv T rc).length))
      (orderLocus ((globalResidualOrderPhase hinv T rc).ideal (globalResidualOrderPhase hinv T rc).length) T.mult) + 1)

def appendBoundaryPhase (hinv : IsoTransportAxioms.{u}) (T : ResolutionProblem.{u})
    (rc : ∀ S : ResolutionProblem.{u}, S.dim ≤ T.dim → S.Resolution3) :
    MarkedBlowupSequenceData T.structureMap2 T.ideal T.mult T.boundary :=
  (residualOrderOnLocusPhase hinv T rc).append4
    (MarkedBlowupSequenceData.ofMarkedSequence
      (boundaryCenterAlgorithm hinv
        (terminalResolutionProblem T (residualOrderOnLocusPhase hinv T rc)
          ((residualOrderOnLocusPhase hinv T rc).ideal (residualOrderOnLocusPhase hinv T rc).length) T.mult)))
    hinv

def boundaryResidualResolution (hinv : IsoTransportAxioms.{u}) (T : ResolutionProblem.{u})
    (rc : ∀ S : ResolutionProblem.{u}, S.dim ≤ T.dim → S.Resolution3) : T.Resolution3 :=
  if orderLocus T.ideal T.mult = ∅ then
    trivialMarkedSequence T.structureMap2 T.ideal T.mult T.boundary
  else
    (appendBoundaryPhase hinv T rc).toPrincipalization2

end StratumAux

end SchemeGeometry

end
