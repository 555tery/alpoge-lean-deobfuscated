/- Reading edition
Builds a coordinate cover resolution algorithm from an indexed family and packages
hypotheses on centers, descent along surjective local open immersions and field
extensions.
-/

import Mathlib
import R.AdditionalResults.B.BlowupSequenceComparisonRelations
import R.AdditionalResults.E.EtaleCoordinatesForNormalCrossings
import R.AdditionalResults.I.IdealSheafStalkOrdersAndLoci
import R.AdditionalResults.W.WeightedDerivativeIdealFiltration
import R.AdditionalResults.M.MarkedIdealTowerCompatibility
import R.AdditionalResults.I.InductiveCenterConditions
import R.AdditionalResults.R.RecursiveResolutionByCoordinateCovers
import R.AdditionalResults.C.CoordinateCoverResolutionEquations
import R.AdditionalResults.M.MarkedSequencePullbackCompatibility
import R.AdditionalResults.P.PrincipalizationAlgorithmRequirements
import R.AdditionalResults.E.ExplicitBlowupSequenceConversions
import R.AdditionalResults.C.ConcatenationOfBlowupSequences
import R.AdditionalResults.M.MarkedBlowupSequencesFromControlledTransforms
import R.AdditionalResults.C.ControlledBlowupSequences
import R.AdditionalResults.R.ResolutionProblemsAndMarkedBlowupSequences
import R.AdditionalResults.F.FunctorialResolutionByBlowupTowers

universe u

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry

namespace SchemeGeometry

namespace CoordinateCoverStage

@[reducible] def indexedRecursiveResolutions (A : ℕ → ResolutionAlgorithm.{u}) (T : ResolutionProblem.{u}) :
    ∀ S : ResolutionProblem.{u}, S.dim ≤ T.dim → ℕ → S.Resolution3 :=
  fun S _ j => A j S

noncomputable def coordinateCoverAlgorithm (hinv : IsoTransportAxioms.{u}) (A : ℕ → ResolutionAlgorithm.{u}) :
    ResolutionAlgorithm.{u} :=
  fun T => CoordinateCoverResolution.nodePositions hinv T (indexedRecursiveResolutions A T)

@[simp] theorem coordinate_cover_algorithm_apply (hinv : IsoTransportAxioms.{u}) (A : ℕ → ResolutionAlgorithm.{u})
    (T : ResolutionProblem.{u}) :
    coordinateCoverAlgorithm hinv A T = CoordinateCoverResolution.nodePositions hinv T (indexedRecursiveResolutions A T) := rfl

structure satisfiesStageHypotheses (P : ℕ → Prop) (T : ResolutionProblem.{u}) : Prop where
  dimProp : P T.dim
  order_bound : ∀ x : ↥T.scheme, orderAt T.ideal x ≤ (T.mult : ℕ∞)
  locusNonempty : (orderLocus T.ideal T.mult).Nonempty
  valid : T.IsStandard

theorem satisfiesStageHypotheses.order_locus_ne_empty {P : ℕ → Prop} {T : ResolutionProblem.{u}} (h : satisfiesStageHypotheses P T) :
    orderLocus T.ideal T.mult ≠ ∅ :=
  h.locusNonempty.ne_empty

def IsLocallyOpenImmersion {W' W : Scheme.{u}} (g : W' ⟶ W) : Prop :=
  ∀ x : ↥W', ∃ U : W'.Opens, x ∈ U ∧ IsOpenImmersion (U.ι ≫ g)

noncomputable abbrev coverMarkedSequence (hinv : IsoTransportAxioms.{u}) (A : ℕ → ResolutionAlgorithm.{u})
    (T : ResolutionProblem.{u}) (hWitness : T.IsStandard) :
    MarkedBlowupSequenceData (CoordinateCoverResolutionEquations.coefficientCoverProblem T hWitness).structureMap2
      (CoordinateCoverResolutionEquations.coefficientCoverProblem T hWitness).ideal (CoordinateCoverResolutionEquations.coefficientCoverProblem T hWitness).mult
      (CoordinateCoverResolutionEquations.coefficientCoverProblem T hWitness).boundary :=
  CoordinateCoverResolutionEquations.resolveCoefficientCover T hWitness hinv (indexedRecursiveResolutions A T)

structure CoverCenterHypotheses (hinv : IsoTransportAxioms.{u}) (P : ℕ → Prop)
    (A : ℕ → ResolutionAlgorithm.{u}) : Prop where
  center_ne_top_of_open_compat : ∀ (T : ResolutionProblem.{u}) (h : satisfiesStageHypotheses P T),
    ∀ i < (coverMarkedSequence hinv A T h.valid).length,
      (coverMarkedSequence hinv A T h.valid).center i ≠ ⊤
  cert : ∀ (T : ResolutionProblem.{u}) (h : satisfiesStageHypotheses P T), T.mult = 1 →
    ∀ i < (coverMarkedSequence hinv A T h.valid).length,
      AuxiliaryCenterCondition ((coverMarkedSequence hinv A T h.valid).toPrincipalization2.modelOver i)
        ((coverMarkedSequence hinv A T h.valid).toPrincipalization2.structureMap2 i ≫
          (CoordinateCoverResolutionEquations.coefficientCoverProblem T h.valid).structureMap2)
        ((coverMarkedSequence hinv A T h.valid).toPrincipalization2.ideal i) 1
        ((coverMarkedSequence hinv A T h.valid).toPrincipalization2.boundarySupport i)
        ((coverMarkedSequence hinv A T h.valid).toPrincipalization2.center i)
  three_step_transfer : ∀ (T : ResolutionProblem.{u}) (h : satisfiesStageHypotheses P T),
    ∃ d : BlowupSequenceData T.scheme,
      IsSequencePullback (CoordinateCoverResolutionEquations.coefficientCoverProjection T h.valid)
        (coverMarkedSequence hinv A T h.valid).toBlowupSequenceData.toBlowupSequence d.toBlowupSequence
  hLocalChartCover : ∀ (T : ResolutionProblem.{u}) (h : satisfiesStageHypotheses P T), T.boundary = [] → T.mult = 1 →
    ∀ (Y : Scheme.{u}) (q : Y ⟶ Spec (CommRingCat.of T.base)) (e : Y ⟶ T.scheme)
      [AlgebraicGeometry.IsClosedImmersion e], e ≫ T.structureMap2 = q →
      IsSmoothEffectiveCartierDivisor T.structureMap2 (Scheme.Hom.ker e) →
    ∀ J : Y.IdealSheafData,
      (T.subst Y q J ([] : List Y.IdealSheafData)).IsStandard →
      T.ideal = pushforwardIdeal e J →
      IsSequencePullback (CoordinateCoverResolutionEquations.coefficientCoverProjection T h.valid)
        (coverMarkedSequence hinv A T h.valid).toBlowupSequenceData.toBlowupSequence
        (A 0 (T.withBoundary [Scheme.Hom.ker e])).toBlowupSequence2
  output_satisfies_requirement : ∀ (T : ResolutionProblem.{u}) (h : satisfiesStageHypotheses P T),
    orderLocus ((coverMarkedSequence hinv A T h.valid).ideal (coverMarkedSequence hinv A T h.valid).length)
      (CoordinateCoverResolutionEquations.problemCoefficientWeight T) = ∅

structure CoverDescentHypotheses (hinv : IsoTransportAxioms.{u}) (P : ℕ → Prop)
    (A : ℕ → ResolutionAlgorithm.{u}) (B : ResolutionAlgorithm.{u}) : Prop where
  transformFormula : CoefficientIdealProperties.{u}
  schemeCompat : ∀ (k : Type u) [Field k] (W' W : Scheme.{u})
      (p : W ⟶ Spec (CommRingCat.of k)) (g : W' ⟶ W),
      IsLocallyOpenImmersion g → AlgebraicGeometry.Surjective g →
    ∀ (N : W.IdealSheafData) (μ : ℕ) (Mem : Set ↥W) (Z : W.IdealSheafData),
      AuxiliaryCenterCondition W' (g ≫ p) (N.comap g) μ (g.base ⁻¹' Mem) (Z.comap g) →
      AuxiliaryCenterCondition W p N μ Mem Z
  base_change : ∀ T : ResolutionProblem.{u}, T.IsStandard → P T.dim →
      (∀ x : ↥T.scheme, orderAt T.ideal x ≤ (T.mult : ℕ∞)) →
    ∀ (L : Type u) [Field L] [CharZero L] (f : T.base →+* L)
      (E' : List (T.baseChange2 L f).scheme.IdealSheafData),
      ResolutionProblem.BoundaryEquiv (T.baseChange2 L f).boundary E' →
      ((T.baseChange2 L f).withBoundary E').IsStandard →
      P ((T.baseChange2 L f).withBoundary E').dim →
      (∀ x : ↥((T.baseChange2 L f).withBoundary E').scheme,
        orderAt ((T.baseChange2 L f).withBoundary E').ideal x ≤ (T.mult : ℕ∞)) →
      isPullbackAfterOmittingEmptyCenters (pullback.fst T.structureMap2 (fieldSpecMap T.base L f))
        (coordinateCoverAlgorithm hinv A ((T.baseChange2 L f).withBoundary E')).toBlowupSequence2
        (coordinateCoverAlgorithm hinv A T).toBlowupSequence2
  fieldExtension : ∀ T : ResolutionProblem.{u}, T.IsStandard → P T.dim →
      (∀ x : ↥T.scheme, orderAt T.ideal x ≤ (T.mult : ℕ∞)) →
    ∀ (L : Type u) [Field L] [CharZero L] (f : T.base →+* L)
      (E' : List (T.baseChange2 L f).scheme.IdealSheafData),
      ResolutionProblem.BoundaryEquiv (T.baseChange2 L f).boundary E' →
      ((T.baseChange2 L f).withBoundary E').IsStandard →
      P ((T.baseChange2 L f).withBoundary E').dim →
      (∀ x : ↥((T.baseChange2 L f).withBoundary E').scheme,
        orderAt ((T.baseChange2 L f).withBoundary E').ideal x ≤ (T.mult : ℕ∞)) →
      IsSequencePullback (pullback.fst T.structureMap2 (fieldSpecMap T.base L f))
        (coordinateCoverAlgorithm hinv A ((T.baseChange2 L f).withBoundary E')).toBlowupSequence2
        (coordinateCoverAlgorithm hinv A T).toBlowupSequence2
  stageDataCompat : ∀ (T : ResolutionProblem.{u}) (h : satisfiesStageHypotheses P T) (d : BlowupSequenceData T.scheme)
      (D : SequencePullbackData (CoordinateCoverResolutionEquations.coefficientCoverProjection T h.valid)
        (coverMarkedSequence hinv A T h.valid).toPrincipalization2.toBlowupSequence2 d.toBlowupSequence)
      (i : ℕ) (hi : i ≤ (coverMarkedSequence hinv A T h.valid).length),
      IsLocallyOpenImmersion
        (D.comp i ((coverMarkedSequence hinv A T h.valid).le_principalization_length hi))
  pullbackCondition : ∀ (T : ResolutionProblem.{u}) (h : satisfiesStageHypotheses P T) (d : BlowupSequenceData T.scheme),
      IsSequencePullback (CoordinateCoverResolutionEquations.coefficientCoverProjection T h.valid)
        (coverMarkedSequence hinv A T h.valid).toBlowupSequenceData.toBlowupSequence d.toBlowupSequence →
      (∀ i ≤ d.length, IsLocallyNoetherian (d.obj i)) ∧
      (∀ i ≤ (coverMarkedSequence hinv A T h.valid).length,
        IsLocallyNoetherian ((coverMarkedSequence hinv A T h.valid).obj i))
  underlying_marked_admissible : ∀ (T : ResolutionProblem.{u}) (h : satisfiesStageHypotheses P T) (d : BlowupSequenceData T.scheme),
      IsSequencePullback (CoordinateCoverResolutionEquations.coefficientCoverProjection T h.valid)
        (coverMarkedSequence hinv A T h.valid).toBlowupSequenceData.toBlowupSequence d.toBlowupSequence →
      d.MarkedAdmissible T.structureMap2 (CoordinateCoverResolutionEquations.problemCoefficientIdeal T h.valid)
        (CoordinateCoverResolutionEquations.problemCoefficientWeight T) T.boundary
  idealCondition : ∀ (T : ResolutionProblem.{u}), T.IsStandard →
    ∀ (d : BlowupSequenceData T.scheme) (I : T.scheme.IdealSheafData) (m : ℕ),
      d.MarkedAdmissible T.structureMap2 I m (CoordinateCoverResolution.removeUnitBoundary T).boundary →
      d.MarkedAdmissible T.structureMap2 I m T.boundary
  order_le : ∀ T : ResolutionProblem.{u}, T.IsStandard →
      (∀ x : ↥T.scheme, orderAt T.ideal x ≤ (T.mult : ℕ∞)) →
    ∀ (s : T.Resolution3) (i : ℕ), i ≤ s.length →
      ∀ x : ↥(s.toBlowupSequence2.modelOver i), orderAt (s.ideal i) x ≤ (T.mult : ℕ∞)
  smoothPullback : ∀ T : ResolutionProblem.{u}, T.IsStandard → P T.dim →
      (∀ x : ↥T.scheme, orderAt T.ideal x ≤ (T.mult : ℕ∞)) →
    ∀ (Y : Scheme.{u}) (q : Y ⟶ Spec (CommRingCat.of T.base)) (g : Y ⟶ T.scheme)
      [AlgebraicGeometry.Smooth g], g ≫ T.structureMap2 = q →
    ∀ E' : List Y.IdealSheafData,
      ResolutionProblem.BoundaryEquiv (T.pullbackAlong Y q g).boundary E' →
      ((T.pullbackAlong Y q g).withBoundary E').IsStandard →
      P ((T.pullbackAlong Y q g).withBoundary E').dim →
      (∀ x : ↥((T.pullbackAlong Y q g).withBoundary E').scheme,
        orderAt ((T.pullbackAlong Y q g).withBoundary E').ideal x ≤ (T.mult : ℕ∞)) →
      isPullbackAfterOmittingEmptyCenters g
        (coordinateCoverAlgorithm hinv A ((T.pullbackAlong Y q g).withBoundary E')).toBlowupSequence2
        (coordinateCoverAlgorithm hinv A T).toBlowupSequence2
  dimStep : ∀ T : ResolutionProblem.{u}, T.IsStandard → P T.dim →
      (∀ x : ↥T.scheme, orderAt T.ideal x ≤ (T.mult : ℕ∞)) →
    ∀ (Y : Scheme.{u}) (q : Y ⟶ Spec (CommRingCat.of T.base)) (g : Y ⟶ T.scheme)
      [AlgebraicGeometry.Smooth g] [AlgebraicGeometry.Surjective g], g ≫ T.structureMap2 = q →
    ∀ E' : List Y.IdealSheafData,
      ResolutionProblem.BoundaryEquiv (T.pullbackAlong Y q g).boundary E' →
      ((T.pullbackAlong Y q g).withBoundary E').IsStandard →
      P ((T.pullbackAlong Y q g).withBoundary E').dim →
      (∀ x : ↥((T.pullbackAlong Y q g).withBoundary E').scheme,
        orderAt ((T.pullbackAlong Y q g).withBoundary E').ideal x ≤ (T.mult : ℕ∞)) →
      IsSequencePullback g
        (coordinateCoverAlgorithm hinv A ((T.pullbackAlong Y q g).withBoundary E')).toBlowupSequence2
        (coordinateCoverAlgorithm hinv A T).toBlowupSequence2
  projectionFlat : ∀ (T : ResolutionProblem.{u}) (h : satisfiesStageHypotheses P T),
      AlgebraicGeometry.Flat (CoordinateCoverResolutionEquations.coefficientCoverProjection T h.valid)
  coefficient_cover_projection_surjective : ∀ (T : ResolutionProblem.{u}) (h : satisfiesStageHypotheses P T),
      AlgebraicGeometry.Surjective (CoordinateCoverResolutionEquations.coefficientCoverProjection T h.valid)
  substCompat : ∀ (T : ResolutionProblem.{u}), T.IsStandard →
    ∀ (Y : Scheme.{u}) (q : Y ⟶ Spec (CommRingCat.of T.base)) (e : Y ⟶ T.scheme)
      [AlgebraicGeometry.IsClosedImmersion e], e ≫ T.structureMap2 = q →
    ∀ J : Y.IdealSheafData, (T.subst Y q J ([] : List Y.IdealSheafData)).IsStandard →
    ∀ (ε : Y ⟶ (Scheme.Hom.ker e).subscheme),
      ε ≫ (Scheme.Hom.ker e).subschemeι = e →
      (T.subst (Scheme.Hom.ker e).subscheme
          ((Scheme.Hom.ker e).subschemeι ≫ T.structureMap2) (pushforwardIdeal ε J)
          ([] : List (Scheme.Hom.ker e).subscheme.IdealSheafData)).IsStandard ∧
      (T.subst (Scheme.Hom.ker e).subscheme
          ((Scheme.Hom.ker e).subschemeι ≫ T.structureMap2) (pushforwardIdeal ε J)
          ([] : List (Scheme.Hom.ker e).subscheme.IdealSheafData)).dim =
        (T.subst Y q J ([] : List Y.IdealSheafData)).dim
  multOne : ∀ (T : ResolutionProblem.{u}) (hWitness : T.IsStandard), T.mult = 1 →
      CoordinateCoverResolutionEquations.problemCoefficientIdeal T hWitness = T.ideal
  preservesStandard : ∀ T : ResolutionProblem.{u}, T.IsStandard → (CoordinateCoverResolution.removeUnitBoundary T).IsStandard
  emptyBoundary : ∀ T : ResolutionProblem.{u}, T.IsStandard → T.boundary = [] →
    ∀ (Y : Scheme.{u}) (q : Y ⟶ Spec (CommRingCat.of T.base)) (e : Y ⟶ T.scheme)
      [AlgebraicGeometry.IsClosedImmersion e], e ≫ T.structureMap2 = q →
      IsSmoothEffectiveCartierDivisor T.structureMap2 (Scheme.Hom.ker e) →
      (T.withBoundary [Scheme.Hom.ker e]).IsStandard

end CoordinateCoverStage

end SchemeGeometry
