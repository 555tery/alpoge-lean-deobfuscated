/- Reading edition
Defines local boundary monomiality along the order locus and derives smooth pullback
comparisons for everywhere monomial problems from comparisons under this weaker
hypothesis.
-/

import Mathlib
import R.AdditionalResults.B.BlowupSequenceComparisonRelations
import R.AdditionalResults.I.IdealSheafStalkOrdersAndLoci
import R.AdditionalResults.M.MarkedIdealTowerCompatibility
import R.AdditionalResults.I.InductiveCenterConditions
import R.AdditionalResults.B.BoundaryIntersectionCenterAlgorithm
import R.AdditionalResults.M.MonomialBoundaryInvariantOrder
import R.AdditionalResults.P.PrincipalizationAlgorithmRequirements
import R.AdditionalResults.C.ControlledBlowupSequences
import R.AdditionalResults.R.ResolutionProblemsAndMarkedBlowupSequences
import R.AdditionalResults.F.FunctorialResolutionByBlowupTowers

universe u

open CategoryTheory AlgebraicGeometry

noncomputable section

namespace SchemeGeometry

namespace MonomialInvariant

def IsBoundaryMonomialAt {X : Scheme.{u}} (E : List X.IdealSheafData) (M : X.IdealSheafData)
    (x : ↥X) : Prop :=
  ∃ U : X.Opens, x ∈ U ∧ ∃ a : Fin E.length → ℕ,
    M.comap U.ι =
      (List.ofFn (fun i : Fin E.length => (E.get i).comap U.ι ^ a i)).foldr (· * ·) ⊤

structure IsMonomialOnOrderLocus (T : ResolutionProblem.{u}) : Prop where
  valid : T.IsStandard
  localBoundaryCondition : ∀ x ∈ orderLocus T.ideal T.mult, IsBoundaryMonomialAt T.boundary T.ideal x

theorem IsMonomialOnOrderLocus.of_monomial {T : ResolutionProblem.{u}}
    (h : MonomialInput T) : IsMonomialOnOrderLocus T :=
  ⟨h.valid, fun x _ => h.monomial x⟩

structure OrderLocusMonomialResolutionSpec (P : ℕ → Prop) (F : ResolutionAlgorithm.{u}) : Prop where
  dimensionInduction :
    ∀ (T : ResolutionProblem.{u}), IsMonomialOnOrderLocus T → P T.dim →
      ∀ i < (F T).length,
        (↑((F T).center i).support : Set ↥((F T).modelOver i)) ⊆
          MarkedBlowupSequence.boundarySupport (F T) i
  cert :
    ∀ (T : ResolutionProblem.{u}), IsMonomialOnOrderLocus T → P T.dim →
      ∀ i < (F T).length,
        CenterCondition ((F T).modelOver i) (MarkedBlowupSequence.stageStructureMap (F T) i) ((F T).ideal i) T.mult
          (MarkedBlowupSequence.boundarySupport (F T) i) ((F T).center i)
  base_change :
    ∀ (T : ResolutionProblem.{u}), IsMonomialOnOrderLocus T → P T.dim →
      ∀ (L : Type u) [Field L] [CharZero L] (f : T.base →+* L)
        (E' : List (T.baseChange2 L f).scheme.IdealSheafData),
        ResolutionProblem.BoundaryEquiv (T.baseChange2 L f).boundary E' →
          IsMonomialOnOrderLocus ((T.baseChange2 L f).withBoundary E') →
            P ((T.baseChange2 L f).withBoundary E').dim →
              isPullbackAfterOmittingEmptyCenters
                (Limits.pullback.fst T.structureMap2 (fieldSpecMap T.base L f))
                (F ((T.baseChange2 L f).withBoundary E')).toBlowupSequence2 (F T).toBlowupSequence2
  fieldExtension :
    ∀ (T : ResolutionProblem.{u}), IsMonomialOnOrderLocus T → P T.dim →
      ∀ (L : Type u) [Field L] [CharZero L] (f : T.base →+* L)
        (E' : List (T.baseChange2 L f).scheme.IdealSheafData),
        ResolutionProblem.BoundaryEquiv (T.baseChange2 L f).boundary E' →
          IsMonomialOnOrderLocus ((T.baseChange2 L f).withBoundary E') →
            P ((T.baseChange2 L f).withBoundary E').dim →
              IsSequencePullback
                (Limits.pullback.fst T.structureMap2 (fieldSpecMap T.base L f))
                (F ((T.baseChange2 L f).withBoundary E')).toBlowupSequence2 (F T).toBlowupSequence2
  center_eq :
    ∀ (T : ResolutionProblem.{u}), IsMonomialOnOrderLocus T → P T.dim →
      ∀ i < (F T).length,
        (F T).center i = selectedBoundaryCenter ((F T).ideal i) T.mult ((F T).boundary i)
  stageProperty :
    ∀ (T : ResolutionProblem.{u}), IsMonomialOnOrderLocus T → P T.dim →
      ∀ i < (F T).length, minBoundaryCardinality ((F T).ideal i) T.mult ((F T).boundary i) ≠ 0
  centerValid :
    ∀ (T : ResolutionProblem.{u}), IsMonomialOnOrderLocus T → P T.dim →
      ∀ t, t + 1 < (F T).length →
        (change_support_weight_bound ((F T).ideal t) T.mult ((F T).boundary t)).Le
          (change_support_weight_bound ((F T).ideal (t + 1)) T.mult ((F T).boundary (t + 1)))
  centerProperty :
    ∀ (T : ResolutionProblem.{u}), IsMonomialOnOrderLocus T → P T.dim →
      ∀ i ≤ (F T).length, ∀ x ∈ orderLocus ((F T).ideal i) T.mult,
        IsBoundaryMonomialAt ((F T).boundary i) ((F T).ideal i) x
  center_nonempty :
    ∀ (T : ResolutionProblem.{u}), IsMonomialOnOrderLocus T → P T.dim →
      ∀ i < (F T).length, (↑((F T).center i).support : Set ↥((F T).modelOver i)).Nonempty
  output_satisfies_requirement :
    ∀ (T : ResolutionProblem.{u}), IsMonomialOnOrderLocus T → P T.dim →
      MarkedBlowupSequence.isResolved (F T)
  smoothPullback :
    ∀ (T : ResolutionProblem.{u}), IsMonomialOnOrderLocus T → P T.dim →
      ∀ (Y : Scheme.{u}) (q : Y ⟶ Spec (CommRingCat.of T.base)) (h : Y ⟶ T.scheme)
        [AlgebraicGeometry.Smooth h], h ≫ T.structureMap2 = q →
        ∀ (E' : List Y.IdealSheafData),
          ResolutionProblem.BoundaryEquiv (T.pullbackAlong Y q h).boundary E' →
            IsMonomialOnOrderLocus ((T.pullbackAlong Y q h).withBoundary E') →
              P ((T.pullbackAlong Y q h).withBoundary E').dim →
                isPullbackAfterOmittingEmptyCenters h
                  (F ((T.pullbackAlong Y q h).withBoundary E')).toBlowupSequence2 (F T).toBlowupSequence2
  dimStep :
    ∀ (T : ResolutionProblem.{u}), IsMonomialOnOrderLocus T → P T.dim →
      ∀ (Y : Scheme.{u}) (q : Y ⟶ Spec (CommRingCat.of T.base)) (h : Y ⟶ T.scheme)
        [AlgebraicGeometry.Smooth h] [AlgebraicGeometry.Surjective h], h ≫ T.structureMap2 = q →
        ∀ (E' : List Y.IdealSheafData),
          ResolutionProblem.BoundaryEquiv (T.pullbackAlong Y q h).boundary E' →
            IsMonomialOnOrderLocus ((T.pullbackAlong Y q h).withBoundary E') →
              P ((T.pullbackAlong Y q h).withBoundary E').dim →
                IsSequencePullback h
                  (F ((T.pullbackAlong Y q h).withBoundary E')).toBlowupSequence2 (F T).toBlowupSequence2
  invariance :
    ∀ (T : ResolutionProblem.{u}), IsMonomialOnOrderLocus T → P T.dim →
      orderLocus T.ideal T.mult = ∅ → (F T).length = 0

def OrderLocusMonomialPullbackComparison : Prop :=
  ∀ (T : ResolutionProblem.{u}), IsMonomialOnOrderLocus T →
    ∀ (Y : Scheme.{u}) (q : Y ⟶ Spec (CommRingCat.of T.base)) (h : Y ⟶ T.scheme)
      [AlgebraicGeometry.Smooth h], h ≫ T.structureMap2 = q →
      IsMonomialOnOrderLocus (T.pullbackAlong Y q h) →
      ((minBoundaryCardinality (T.ideal.comap h) T.mult (T.boundary.map fun D => D.comap h) = 0 ∨
          (change_support_weight_bound T.ideal T.mult T.boundary).Le
            (change_support_weight_bound (T.ideal.comap h) T.mult (T.boundary.map fun D => D.comap h))) ∧
        (((change_support_weight_bound T.ideal T.mult T.boundary).rank =
              (change_support_weight_bound (T.ideal.comap h) T.mult (T.boundary.map fun D => D.comap h)).rank ∧
            (change_support_weight_bound T.ideal T.mult T.boundary).value =
              (change_support_weight_bound (T.ideal.comap h) T.mult (T.boundary.map fun D => D.comap h)).value ∧
            (change_support_weight_bound T.ideal T.mult T.boundary).sortedPositions =
              (change_support_weight_bound (T.ideal.comap h) T.mult
                (T.boundary.map fun D => D.comap h)).sortedPositions) →
          selectedBoundaryCenter (T.ideal.comap h) T.mult (T.boundary.map fun D => D.comap h) =
            (selectedBoundaryCenter T.ideal T.mult T.boundary).comap h) ∧
        ((selectedBoundaryCenter T.ideal T.mult T.boundary).comap h = ⊤ →
          (change_support_weight_bound T.ideal T.mult T.boundary).AuxVar2
              (change_support_weight_bound (T.ideal.comap h) T.mult (T.boundary.map fun D => D.comap h)) ∨
            minBoundaryCardinality (T.ideal.comap h) T.mult (T.boundary.map fun D => D.comap h) = 0))

theorem monomial_comparison_of_order_locus (H : OrderLocusMonomialPullbackComparison.{u}) : smoothPullbackInvariantComparison.{u} := by
  intro T hT Y q h _ hq hT'
  exact H T (IsMonomialOnOrderLocus.of_monomial hT) Y q h hq
    (IsMonomialOnOrderLocus.of_monomial hT')

end MonomialInvariant

end SchemeGeometry

end
