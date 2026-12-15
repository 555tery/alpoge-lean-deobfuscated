/- Reading edition
Packages a smooth scheme, ideal and boundary into an initial resolution problem, runs an
inductive builder on it, and shows a valid builder yields a principalization algorithm
meeting the functoriality requirements.
-/

import Mathlib
import R.AdditionalResults.B.BlowupSequenceComparisonRelations
import R.AdditionalResults.L.LocallyCoordinateClosedEmbeddings
import R.AdditionalResults.E.EtaleCoordinatesForNormalCrossings
import R.AdditionalResults.I.IdealSheafStalkOrdersAndLoci
import R.AdditionalResults.M.MarkedIdealTowerCompatibility
import R.AdditionalResults.D.DimensionInductiveAlgorithmBuilder
import R.AdditionalResults.P.PrincipalizationAlgorithmRequirements
import R.AdditionalResults.C.ControlledBlowupSequences
import R.AdditionalResults.R.ResolutionProblemsAndMarkedBlowupSequences
import R.AdditionalResults.F.FunctorialResolutionByBlowupTowers

universe u

open CategoryTheory AlgebraicGeometry

noncomputable section

namespace SchemeGeometry

def initialProblem (k : Type u) [Field k] (X : Scheme.{u})
    (p : X ⟶ Spec (CommRingCat.of k)) (I : X.IdealSheafData)
    (E : List X.IdealSheafData) : ResolutionProblem.{u} :=
  ResolutionProblem.mk k X p I 1 E

@[simp] theorem initialProblem_base (k : Type u) [Field k] (X : Scheme.{u})
    (p : X ⟶ Spec (CommRingCat.of k)) (I : X.IdealSheafData)
    (E : List X.IdealSheafData) :
    (initialProblem k X p I E).base = k := rfl

@[simp] theorem initialProblem_scheme (k : Type u) [Field k] (X : Scheme.{u})
    (p : X ⟶ Spec (CommRingCat.of k)) (I : X.IdealSheafData)
    (E : List X.IdealSheafData) :
    (initialProblem k X p I E).scheme = X := rfl

@[simp] theorem initialProblem_structureMap (k : Type u) [Field k] (X : Scheme.{u})
    (p : X ⟶ Spec (CommRingCat.of k)) (I : X.IdealSheafData)
    (E : List X.IdealSheafData) :
    (initialProblem k X p I E).structureMap2 = p := rfl

@[simp] theorem initialProblem_ideal (k : Type u) [Field k] (X : Scheme.{u})
    (p : X ⟶ Spec (CommRingCat.of k)) (I : X.IdealSheafData)
    (E : List X.IdealSheafData) :
    (initialProblem k X p I E).ideal = I := rfl

@[simp] theorem initialProblem_mult (k : Type u) [Field k] (X : Scheme.{u})
    (p : X ⟶ Spec (CommRingCat.of k)) (I : X.IdealSheafData)
    (E : List X.IdealSheafData) :
    (initialProblem k X p I E).mult = 1 := rfl

@[simp] theorem initialProblem_boundary (k : Type u) [Field k] (X : Scheme.{u})
    (p : X ⟶ Spec (CommRingCat.of k)) (I : X.IdealSheafData)
    (E : List X.IdealSheafData) :
    (initialProblem k X p I E).boundary = E := rfl

@[simp] theorem initialProblem_dim (k : Type u) [Field k] (X : Scheme.{u})
    (p : X ⟶ Spec (CommRingCat.of k)) (I : X.IdealSheafData)
    (E : List X.IdealSheafData) :
    (initialProblem k X p I E).dim = schemeDimNat X := rfl

theorem initialProblem_pullbackAlong (k : Type u) [Field k] (X : Scheme.{u})
    (p : X ⟶ Spec (CommRingCat.of k)) (I : X.IdealSheafData)
    (E : List X.IdealSheafData) (Y : Scheme.{u})
    (q : Y ⟶ Spec (CommRingCat.of k)) (h : Y ⟶ X) :
    (initialProblem k X p I E).pullbackAlong Y q h
      = initialProblem k Y q (I.comap h) (E.map fun D => D.comap h) := rfl

theorem initialProblem_isStandard (k : Type u) [Field k] [CharZero k] (X : Scheme.{u})
    (p : X ⟶ Spec (CommRingCat.of k))
    [AlgebraicGeometry.Smooth p] [AlgebraicGeometry.LocallyOfFiniteType p]
    [AlgebraicGeometry.QuasiCompact p]
    (I : X.IdealSheafData) (hI : SupportContainsNoComponent I)
    (E : List X.IdealSheafData) (hE : IsSimpleNormalCrossings p E) :
    (initialProblem k X p I E).IsStandard where
  charZero := inferInstanceAs (CharZero k)
  locallyOfFiniteType := inferInstanceAs (AlgebraicGeometry.LocallyOfFiniteType p)
  ideal_ne_zero := hI
  one_le_mult := le_refl 1
  valid6 := inferInstanceAs (AlgebraicGeometry.QuasiCompact p)
  smooth := inferInstanceAs (AlgebraicGeometry.Smooth p)
  hChart8 := hE

def SmoothCenterRadical : Prop :=
  ∀ (k : Type u) [Field k] (X : Scheme.{u}) (p : X ⟶ Spec (CommRingCat.of k))
    (Z : X.IdealSheafData)
    [AlgebraicGeometry.Smooth (Z.subschemeι ≫ p)] (J : X.IdealSheafData),
    (↑Z.support : Set ↥X) ⊆ (↑J.support : Set ↥X) → J ≤ Z

namespace InductiveBuilder

def builtSequence (B : InductiveBuilder.{u}) (k : Type u) [Field k] (X : Scheme.{u})
    (p : X ⟶ Spec (CommRingCat.of k)) (I : X.IdealSheafData)
    (E : List X.IdealSheafData) : MarkedBlowupSequence p I 1 E :=
  (B.iterateSucc (schemeDimNat X)).nodeData (initialProblem k X p I E)

theorem builtSequence_eq (B : InductiveBuilder.{u}) (k : Type u) [Field k] (X : Scheme.{u})
    (p : X ⟶ Spec (CommRingCat.of k)) (I : X.IdealSheafData)
    (E : List X.IdealSheafData) :
    B.builtSequence k X p I E
      = (B.iterateSucc (schemeDimNat X)).nodeData (initialProblem k X p I E) := rfl

end InductiveBuilder

def BuilderPushforwardCompatible (B : InductiveBuilder.{u}) : Prop :=
  ∀ (k : Type u) [Field k] [CharZero k] (X X' : Scheme.{u})
    (p : X ⟶ Spec (CommRingCat.of k))
    [AlgebraicGeometry.Smooth p] [AlgebraicGeometry.LocallyOfFiniteType p]
    [AlgebraicGeometry.QuasiCompact p]
    (p' : X' ⟶ Spec (CommRingCat.of k))
    [AlgebraicGeometry.Smooth p'] [AlgebraicGeometry.LocallyOfFiniteType p']
    [AlgebraicGeometry.QuasiCompact p']
    (j : X ⟶ X') [AlgebraicGeometry.IsClosedImmersion j],
    j ≫ p' = p →
    ∀ (c : ℕ), 1 ≤ c → IsLocallyCoordinateSubspace p' j c →
    ∀ (I : X.IdealSheafData), SupportContainsNoComponent I →
      SupportContainsNoComponent (pushforwardIdeal j I) →
      IsSimpleNormalCrossings p ([] : List X.IdealSheafData) →
      IsSimpleNormalCrossings p' ([] : List X'.IdealSheafData) →
      IsSequencePushforward j (B.builtSequence k X p I []).toBlowupSequence2
        (B.builtSequence k X' p' (pushforwardIdeal j I) []).toBlowupSequence2

namespace InductiveBuilder

private theorem builtSequence_level_independent (B : InductiveBuilder.{u}) (k : Type u) [Field k] (X : Scheme.{u})
    (p : X ⟶ Spec (CommRingCat.of k)) (I : X.IdealSheafData)
    (E : List X.IdealSheafData) {N : ℕ} (h : schemeDimNat X ≤ N) :
    (B.builtSequence k X p I E).toBlowupSequence2
      = ((B.iterateSucc N).nodeData (initialProblem k X p I E)).toBlowupSequence2 := by
  have hs : (B.iterateSucc (schemeDimNat X)).nodeData (initialProblem k X p I E)
      = (B.iterateSucc N).nodeData (initialProblem k X p I E) :=
    (B.iterateSucc_nodeData_stable h (initialProblem k X p I E)
      (le_of_eq (initialProblem_dim k X p I E))).symm
  exact congrArg (fun s : (initialProblem k X p I E).Resolution3 => s.toBlowupSequence2) hs

theorem builtSequence_centersReduced (B : InductiveBuilder.{u}) (hRadical8 : SmoothCenterRadical.{u})
    (k : Type u) [Field k] [CharZero k] (X : Scheme.{u})
    (p : X ⟶ Spec (CommRingCat.of k))
    [AlgebraicGeometry.Smooth p] [AlgebraicGeometry.LocallyOfFiniteType p]
    [AlgebraicGeometry.QuasiCompact p]
    (I : X.IdealSheafData) (_hI : SupportContainsNoComponent I)
    (E : List X.IdealSheafData) (hSnc5 : IsSimpleNormalCrossings p E) :
    centersReduced (B.builtSequence k X p I E) := by
  intro i hi J hIndexJ
  have hOff2 : AlgebraicGeometry.Smooth
      (((B.builtSequence k X p I E).center i).subschemeι ≫ (B.builtSequence k X p I E).stageStructureMap i) := by
    rw [MarkedBlowupSequence.stageStructureMap_eq]
    exact (B.builtSequence k X p I E).smooth_component_union_center i hi
  exact hRadical8 k ((B.builtSequence k X p I E).modelOver i) ((B.builtSequence k X p I E).stageStructureMap i)
    ((B.builtSequence k X p I E).center i) J hIndexJ

def builtPrincipalization (B : InductiveBuilder.{u}) (hRadical8 : SmoothCenterRadical.{u})
    (k : Type u) [Field k] [CharZero k] (X : Scheme.{u})
    (p : X ⟶ Spec (CommRingCat.of k))
    [AlgebraicGeometry.Smooth p] [AlgebraicGeometry.LocallyOfFiniteType p]
    [AlgebraicGeometry.QuasiCompact p]
    (I : X.IdealSheafData) (hI : SupportContainsNoComponent I)
    (E : List X.IdealSheafData) (hE : IsSimpleNormalCrossings p E) : ControlledBlowupSequence p I E :=
  (B.builtSequence k X p I E).toPrincipalization2 (B.builtSequence_centersReduced hRadical8 k X p I hI E hE)

def toAlgorithm (B : InductiveBuilder.{u}) (hRadical8 : SmoothCenterRadical.{u}) :
    PrincipalizationAlgorithm.{u} :=
  fun k integrable_fderiv_smul instCharZero2 X p ism analytic_implicit_graph hBase17 I hI E hE =>
    @builtPrincipalization B hRadical8 k integrable_fderiv_smul instCharZero2 X p ism analytic_implicit_graph hBase17 I hI E hE

theorem toAlgorithm_sequence (B : InductiveBuilder.{u}) (hRadical8 : SmoothCenterRadical.{u})
    (k : Type u) [Field k] [CharZero k] (X : Scheme.{u})
    (p : X ⟶ Spec (CommRingCat.of k))
    [AlgebraicGeometry.Smooth p] [AlgebraicGeometry.LocallyOfFiniteType p]
    [AlgebraicGeometry.QuasiCompact p]
    (I : X.IdealSheafData) (hI : SupportContainsNoComponent I)
    (E : List X.IdealSheafData) (hE : IsSimpleNormalCrossings p E) :
    (B.toAlgorithm hRadical8 k X p I hI E hE).toBlowupSequence2
      = (B.builtSequence k X p I E).toBlowupSequence2 :=
  MarkedBlowupSequence.toPrincipalization_tower (B.builtSequence k X p I E)
    (B.builtSequence_centersReduced hRadical8 k X p I hI E hE)

theorem toAlgorithm_finalIdeal (B : InductiveBuilder.{u}) (hRadical8 : SmoothCenterRadical.{u})
    (k : Type u) [Field k] [CharZero k] (X : Scheme.{u})
    (p : X ⟶ Spec (CommRingCat.of k))
    [AlgebraicGeometry.Smooth p] [AlgebraicGeometry.LocallyOfFiniteType p]
    [AlgebraicGeometry.QuasiCompact p]
    (I : X.IdealSheafData) (hI : SupportContainsNoComponent I)
    (E : List X.IdealSheafData) (hE : IsSimpleNormalCrossings p E) :
    (B.toAlgorithm hRadical8 k X p I hI E hE).finalIdeal
      = (B.builtSequence k X p I E).finalIdeal :=
  MarkedBlowupSequence.toPrincipalization_finalIdeal (B.builtSequence k X p I E)
    (B.builtSequence_centersReduced hRadical8 k X p I hI E hE)

private theorem builtSequence_smoothPullback_aux (B : InductiveBuilder.{u}) (hB : B.IsValid)
    (k : Type u) [Field k] [CharZero k] (X : Scheme.{u})
    (p : X ⟶ Spec (CommRingCat.of k))
    [AlgebraicGeometry.Smooth p] [AlgebraicGeometry.LocallyOfFiniteType p]
    [AlgebraicGeometry.QuasiCompact p]
    (I : X.IdealSheafData) (hI : SupportContainsNoComponent I)
    (E : List X.IdealSheafData) (hE : IsSimpleNormalCrossings p E)
    (X' : Scheme.{u}) (p' : X' ⟶ Spec (CommRingCat.of k))
    [AlgebraicGeometry.Smooth p'] [AlgebraicGeometry.LocallyOfFiniteType p']
    [AlgebraicGeometry.QuasiCompact p']
    (φ : X' ⟶ X) [AlgebraicGeometry.Smooth φ] (hφ : φ ≫ p = p')
    (hI' : SupportContainsNoComponent (I.comap φ))
    (hSnc3 : IsSimpleNormalCrossings p' (E.map fun D => D.comap φ)) :
    isPullbackAfterOmittingEmptyCenters φ
      (B.builtSequence k X' p' (I.comap φ) (E.map fun D => D.comap φ)).toBlowupSequence2
      (B.builtSequence k X p I E).toBlowupSequence2 := by
  have hV := initialProblem_isStandard k X p I hI E hE
  have hV' := initialProblem_isStandard k X' p' (I.comap φ) hI' (E.map fun D => D.comap φ) hSnc3
  have hDimLeLeft : (initialProblem k X p I E).dim ≤ max (schemeDimNat X) (schemeDimNat X') :=
    le_max_left _ _
  have hDimLeRight : (initialProblem k X' p' (I.comap φ) (E.map fun D => D.comap φ)).dim
      ≤ max (schemeDimNat X) (schemeDimNat X') := le_max_right _ _
  rw [B.builtSequence_level_independent k X p I E (le_max_left (schemeDimNat X) (schemeDimNat X')),
    B.builtSequence_level_independent k X' p' (I.comap φ) (E.map fun D => D.comap φ)
      (le_max_right (schemeDimNat X) (schemeDimNat X'))]
  exact @TowerCompatibility.smooth_pullback
    (fun d => d ≤ max (schemeDimNat X) (schemeDimNat X'))
    ((B.iterateSucc (max (schemeDimNat X) (schemeDimNat X'))).nodeData)
    ((B.iterateSucc (max (schemeDimNat X) (schemeDimNat X'))).nodePositions2)
    (B.iterateSucc_data_certified hB (max (schemeDimNat X) (schemeDimNat X')))
    (initialProblem k X p I E) hV hDimLeLeft X' p' φ
    (inferInstanceAs (AlgebraicGeometry.Smooth φ)) hφ hV' hDimLeRight

private theorem builtSequence_isPullback (B : InductiveBuilder.{u}) (hB : B.IsValid)
    (k : Type u) [Field k] [CharZero k] (X : Scheme.{u})
    (p : X ⟶ Spec (CommRingCat.of k))
    [AlgebraicGeometry.Smooth p] [AlgebraicGeometry.LocallyOfFiniteType p]
    [AlgebraicGeometry.QuasiCompact p]
    (I : X.IdealSheafData) (hI : SupportContainsNoComponent I)
    (E : List X.IdealSheafData) (hE : IsSimpleNormalCrossings p E)
    (X' : Scheme.{u}) (p' : X' ⟶ Spec (CommRingCat.of k))
    [AlgebraicGeometry.Smooth p'] [AlgebraicGeometry.LocallyOfFiniteType p']
    [AlgebraicGeometry.QuasiCompact p']
    (φ : X' ⟶ X) [AlgebraicGeometry.Smooth φ] [AlgebraicGeometry.Surjective φ]
    (hφ : φ ≫ p = p')
    (hI' : SupportContainsNoComponent (I.comap φ))
    (hSnc3 : IsSimpleNormalCrossings p' (E.map fun D => D.comap φ)) :
    IsSequencePullback φ
      (B.builtSequence k X' p' (I.comap φ) (E.map fun D => D.comap φ)).toBlowupSequence2
      (B.builtSequence k X p I E).toBlowupSequence2 := by
  have hV := initialProblem_isStandard k X p I hI E hE
  have hV' := initialProblem_isStandard k X' p' (I.comap φ) hI' (E.map fun D => D.comap φ) hSnc3
  have hDimLeLeft : (initialProblem k X p I E).dim ≤ max (schemeDimNat X) (schemeDimNat X') :=
    le_max_left _ _
  have hDimLeRight : (initialProblem k X' p' (I.comap φ) (E.map fun D => D.comap φ)).dim
      ≤ max (schemeDimNat X) (schemeDimNat X') := le_max_right _ _
  rw [B.builtSequence_level_independent k X p I E (le_max_left (schemeDimNat X) (schemeDimNat X')),
    B.builtSequence_level_independent k X' p' (I.comap φ) (E.map fun D => D.comap φ)
      (le_max_right (schemeDimNat X) (schemeDimNat X'))]
  exact @TowerCompatibility.surjective_smooth_pullback
    (fun d => d ≤ max (schemeDimNat X) (schemeDimNat X'))
    ((B.iterateSucc (max (schemeDimNat X) (schemeDimNat X'))).nodeData)
    ((B.iterateSucc (max (schemeDimNat X) (schemeDimNat X'))).nodePositions2)
    (B.iterateSucc_data_certified hB (max (schemeDimNat X) (schemeDimNat X')))
    (initialProblem k X p I E) hV hDimLeLeft X' p' φ
    (inferInstanceAs (AlgebraicGeometry.Smooth φ))
    (inferInstanceAs (AlgebraicGeometry.Surjective φ)) hφ hV' hDimLeRight

private theorem fieldExtension_compatible_aux (B : InductiveBuilder.{u}) (hB : B.IsValid)
    (k : Type u) [Field k] [CharZero k] (X : Scheme.{u})
    (p : X ⟶ Spec (CommRingCat.of k))
    [AlgebraicGeometry.Smooth p] [AlgebraicGeometry.LocallyOfFiniteType p]
    [AlgebraicGeometry.QuasiCompact p]
    (I : X.IdealSheafData) (hI : SupportContainsNoComponent I)
    (E : List X.IdealSheafData) (hE : IsSimpleNormalCrossings p E)
    (K : Type u) [Field K] [CharZero K] (f : k →+* K)
    [AlgebraicGeometry.Smooth
      (CategoryTheory.Limits.pullback.snd p (fieldSpecMap k K f))]
    [AlgebraicGeometry.LocallyOfFiniteType
      (CategoryTheory.Limits.pullback.snd p (fieldSpecMap k K f))]
    [AlgebraicGeometry.QuasiCompact
      (CategoryTheory.Limits.pullback.snd p (fieldSpecMap k K f))]
    (hI' : SupportContainsNoComponent
      (I.comap (CategoryTheory.Limits.pullback.fst p (fieldSpecMap k K f))))
    (hSnc3 : IsSimpleNormalCrossings (CategoryTheory.Limits.pullback.snd p (fieldSpecMap k K f))
      (E.map fun D => D.comap (CategoryTheory.Limits.pullback.fst p (fieldSpecMap k K f)))) :
    isPullbackAfterOmittingEmptyCenters (CategoryTheory.Limits.pullback.fst p (fieldSpecMap k K f))
      (B.builtSequence K (CategoryTheory.Limits.pullback p (fieldSpecMap k K f))
        (CategoryTheory.Limits.pullback.snd p (fieldSpecMap k K f))
        (I.comap (CategoryTheory.Limits.pullback.fst p (fieldSpecMap k K f)))
        (E.map fun D =>
          D.comap (CategoryTheory.Limits.pullback.fst p (fieldSpecMap k K f)))).toBlowupSequence2
      (B.builtSequence k X p I E).toBlowupSequence2 := by
  have hV := initialProblem_isStandard k X p I hI E hE
  have hV' := initialProblem_isStandard K (CategoryTheory.Limits.pullback p (fieldSpecMap k K f))
    (CategoryTheory.Limits.pullback.snd p (fieldSpecMap k K f))
    (I.comap (CategoryTheory.Limits.pullback.fst p (fieldSpecMap k K f))) hI'
    (E.map fun D => D.comap (CategoryTheory.Limits.pullback.fst p (fieldSpecMap k K f))) hSnc3
  have hDimLeLeft : (initialProblem k X p I E).dim
      ≤ max (schemeDimNat X)
        (schemeDimNat (CategoryTheory.Limits.pullback p (fieldSpecMap k K f))) :=
    le_max_left _ _
  have hDimLeRight : (initialProblem K (CategoryTheory.Limits.pullback p (fieldSpecMap k K f))
      (CategoryTheory.Limits.pullback.snd p (fieldSpecMap k K f))
      (I.comap (CategoryTheory.Limits.pullback.fst p (fieldSpecMap k K f)))
      (E.map fun D =>
        D.comap (CategoryTheory.Limits.pullback.fst p (fieldSpecMap k K f)))).dim
      ≤ max (schemeDimNat X)
        (schemeDimNat (CategoryTheory.Limits.pullback p (fieldSpecMap k K f))) :=
    le_max_right _ _
  rw [B.builtSequence_level_independent k X p I E
      (le_max_left (schemeDimNat X)
        (schemeDimNat (CategoryTheory.Limits.pullback p (fieldSpecMap k K f)))),
    B.builtSequence_level_independent K (CategoryTheory.Limits.pullback p (fieldSpecMap k K f))
      (CategoryTheory.Limits.pullback.snd p (fieldSpecMap k K f))
      (I.comap (CategoryTheory.Limits.pullback.fst p (fieldSpecMap k K f)))
      (E.map fun D => D.comap (CategoryTheory.Limits.pullback.fst p (fieldSpecMap k K f)))
      (le_max_right (schemeDimNat X)
        (schemeDimNat (CategoryTheory.Limits.pullback p (fieldSpecMap k K f))))]
  exact (B.iterateSucc_data_certified hB
      (max (schemeDimNat X)
        (schemeDimNat (CategoryTheory.Limits.pullback p (fieldSpecMap k K f))))).field_extension_pullback
    (initialProblem k X p I E) hV hDimLeLeft K f hV' hDimLeRight

private theorem fieldExtension_isPullback (B : InductiveBuilder.{u}) (hB : B.IsValid)
    (k : Type u) [Field k] [CharZero k] (X : Scheme.{u})
    (p : X ⟶ Spec (CommRingCat.of k))
    [AlgebraicGeometry.Smooth p] [AlgebraicGeometry.LocallyOfFiniteType p]
    [AlgebraicGeometry.QuasiCompact p]
    (I : X.IdealSheafData) (hI : SupportContainsNoComponent I)
    (E : List X.IdealSheafData) (hE : IsSimpleNormalCrossings p E)
    (K : Type u) [Field K] [CharZero K] (f : k →+* K)
    [AlgebraicGeometry.Smooth
      (CategoryTheory.Limits.pullback.snd p (fieldSpecMap k K f))]
    [AlgebraicGeometry.LocallyOfFiniteType
      (CategoryTheory.Limits.pullback.snd p (fieldSpecMap k K f))]
    [AlgebraicGeometry.QuasiCompact
      (CategoryTheory.Limits.pullback.snd p (fieldSpecMap k K f))]
    (hI' : SupportContainsNoComponent
      (I.comap (CategoryTheory.Limits.pullback.fst p (fieldSpecMap k K f))))
    (hSnc3 : IsSimpleNormalCrossings (CategoryTheory.Limits.pullback.snd p (fieldSpecMap k K f))
      (E.map fun D => D.comap (CategoryTheory.Limits.pullback.fst p (fieldSpecMap k K f)))) :
    IsSequencePullback (CategoryTheory.Limits.pullback.fst p (fieldSpecMap k K f))
      (B.builtSequence K (CategoryTheory.Limits.pullback p (fieldSpecMap k K f))
        (CategoryTheory.Limits.pullback.snd p (fieldSpecMap k K f))
        (I.comap (CategoryTheory.Limits.pullback.fst p (fieldSpecMap k K f)))
        (E.map fun D =>
          D.comap (CategoryTheory.Limits.pullback.fst p (fieldSpecMap k K f)))).toBlowupSequence2
      (B.builtSequence k X p I E).toBlowupSequence2 := by
  have hV := initialProblem_isStandard k X p I hI E hE
  have hV' := initialProblem_isStandard K (CategoryTheory.Limits.pullback p (fieldSpecMap k K f))
    (CategoryTheory.Limits.pullback.snd p (fieldSpecMap k K f))
    (I.comap (CategoryTheory.Limits.pullback.fst p (fieldSpecMap k K f))) hI'
    (E.map fun D => D.comap (CategoryTheory.Limits.pullback.fst p (fieldSpecMap k K f))) hSnc3
  have hDimLeLeft : (initialProblem k X p I E).dim
      ≤ max (schemeDimNat X)
        (schemeDimNat (CategoryTheory.Limits.pullback p (fieldSpecMap k K f))) :=
    le_max_left _ _
  have hDimLeRight : (initialProblem K (CategoryTheory.Limits.pullback p (fieldSpecMap k K f))
      (CategoryTheory.Limits.pullback.snd p (fieldSpecMap k K f))
      (I.comap (CategoryTheory.Limits.pullback.fst p (fieldSpecMap k K f)))
      (E.map fun D =>
        D.comap (CategoryTheory.Limits.pullback.fst p (fieldSpecMap k K f)))).dim
      ≤ max (schemeDimNat X)
        (schemeDimNat (CategoryTheory.Limits.pullback p (fieldSpecMap k K f))) :=
    le_max_right _ _
  rw [B.builtSequence_level_independent k X p I E
      (le_max_left (schemeDimNat X)
        (schemeDimNat (CategoryTheory.Limits.pullback p (fieldSpecMap k K f)))),
    B.builtSequence_level_independent K (CategoryTheory.Limits.pullback p (fieldSpecMap k K f))
      (CategoryTheory.Limits.pullback.snd p (fieldSpecMap k K f))
      (I.comap (CategoryTheory.Limits.pullback.fst p (fieldSpecMap k K f)))
      (E.map fun D => D.comap (CategoryTheory.Limits.pullback.fst p (fieldSpecMap k K f)))
      (le_max_right (schemeDimNat X)
        (schemeDimNat (CategoryTheory.Limits.pullback p (fieldSpecMap k K f))))]
  exact (B.iterateSucc_data_certified hB
      (max (schemeDimNat X)
        (schemeDimNat (CategoryTheory.Limits.pullback p
          (fieldSpecMap k K f))))).field_extension_stagewise_pullback
    (initialProblem k X p I E) hV hDimLeLeft K f hV' hDimLeRight

private theorem builtSequence_finalIdeal_top (B : InductiveBuilder.{u}) (hB : B.IsValid)
    (k : Type u) [Field k] [CharZero k] (X : Scheme.{u})
    (p : X ⟶ Spec (CommRingCat.of k))
    [AlgebraicGeometry.Smooth p] [AlgebraicGeometry.LocallyOfFiniteType p]
    [AlgebraicGeometry.QuasiCompact p]
    (I : X.IdealSheafData) (hI : SupportContainsNoComponent I)
    (E : List X.IdealSheafData) (hE : IsSimpleNormalCrossings p E) :
    (B.builtSequence k X p I E).finalIdeal = ⊤ := by
  have hV := initialProblem_isStandard k X p I hI E hE
  have hP : (initialProblem k X p I E).dim ≤ schemeDimNat X := le_refl _
  have hres : MarkedBlowupSequence.isResolved (B.builtSequence k X p I E) :=
    (B.iterateSucc_data_certified hB (schemeDimNat X)).output_satisfies_requirement (initialProblem k X p I E) hV hP
  have h1 : SchemeGeometry.orderLocus (B.builtSequence k X p I E).finalIdeal 1 = ∅ :=
    (MarkedBlowupSequence.is_resolved_iff_final_ideal_eq_top (B.builtSequence k X p I E)).mp hres
  apply (AlgebraicGeometry.Scheme.IdealSheafData.eq_top_iff_support_empty _).mpr
  apply Set.eq_empty_of_subset_empty
  intro x hx
  have hx' : x ∈ SchemeGeometry.orderLocus (B.builtSequence k X p I E).finalIdeal 1 :=
    (mem_order_locus_one_iff (B.builtSequence k X p I E).finalIdeal x).mpr hx
  rw [h1] at hx'
  exact hx'

theorem toAlgorithm_requirements (B : InductiveBuilder.{u}) (hB : B.IsValid)
    (hRadical8 : SmoothCenterRadical.{u}) (hClosedEmbed : BuilderPushforwardCompatible.{u} B) :
    PrincipalizationRequirements (B.toAlgorithm hRadical8) where
  pushforward := by
    intro k _ _ S X pS p _ _ _ _ _ _ j _ hJLe6 c hc hcc I hI hIX hES hDetermined
    rw [B.toAlgorithm_sequence hRadical8 k S pS I hI [] hES,
      B.toAlgorithm_sequence hRadical8 k X p (pushforwardIdeal j I) hIX [] hDetermined]
    exact hClosedEmbed k S X pS p j hJLe6 c hc hcc I hI hIX hES hDetermined
  base_change := by
    intro k _ _ X p _ _ _ I hI E hE K _ _ f _ _ _ hI' hSnc3
    rw [B.toAlgorithm_sequence hRadical8 K
        (CategoryTheory.Limits.pullback p (fieldSpecMap k K f))
        (CategoryTheory.Limits.pullback.snd p (fieldSpecMap k K f))
        (I.comap (CategoryTheory.Limits.pullback.fst p (fieldSpecMap k K f))) hI'
        (E.map fun D => D.comap (CategoryTheory.Limits.pullback.fst p (fieldSpecMap k K f))) hSnc3,
      B.toAlgorithm_sequence hRadical8 k X p I hI E hE]
    exact B.fieldExtension_compatible_aux hB k X p I hI E hE K f hI' hSnc3
  fieldExtension := by
    intro k _ _ X p _ _ _ I hI E hE K _ _ f _ _ _ hI' hSnc3
    rw [B.toAlgorithm_sequence hRadical8 K
        (CategoryTheory.Limits.pullback p (fieldSpecMap k K f))
        (CategoryTheory.Limits.pullback.snd p (fieldSpecMap k K f))
        (I.comap (CategoryTheory.Limits.pullback.fst p (fieldSpecMap k K f))) hI'
        (E.map fun D => D.comap (CategoryTheory.Limits.pullback.fst p (fieldSpecMap k K f))) hSnc3,
      B.toAlgorithm_sequence hRadical8 k X p I hI E hE]
    exact B.fieldExtension_isPullback hB k X p I hI E hE K f hI' hSnc3
  mainStep2 := by
    intro k _ _ X p _ _ _ I hI E hE
    rw [B.toAlgorithm_finalIdeal hRadical8 k X p I hI E hE]
    exact B.builtSequence_finalIdeal_top hB k X p I hI E hE
  smoothPullback := by
    intro k _ _ X p _ _ _ I hI E hE X' p' _ _ _ φ _ hφ hI' hSnc3
    rw [B.toAlgorithm_sequence hRadical8 k X' p' (I.comap φ) hI'
        (E.map fun D => D.comap φ) hSnc3,
      B.toAlgorithm_sequence hRadical8 k X p I hI E hE]
    exact B.builtSequence_smoothPullback_aux hB k X p I hI E hE X' p' φ hφ hI' hSnc3
  dimStep := by
    intro k _ _ X p _ _ _ I hI E hE X' p' _ _ _ φ _ _ hφ hI' hSnc3
    rw [B.toAlgorithm_sequence hRadical8 k X' p' (I.comap φ) hI'
        (E.map fun D => D.comap φ) hSnc3,
      B.toAlgorithm_sequence hRadical8 k X p I hI E hE]
    exact B.builtSequence_isPullback hB k X p I hI E hE X' p' φ hφ hI' hSnc3

end InductiveBuilder

end SchemeGeometry
