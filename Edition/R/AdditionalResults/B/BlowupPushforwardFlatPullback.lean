/- Reading edition
Proves that pushing blowup sequences forward along closed immersions preserves ordinary
and reindexed pullback relations in a flat Cartesian square when centers avoid components.
-/

import Mathlib
import R.AdditionalResults.B.BlowupProperOverNoetherian
import R.AdditionalResults.B.BlowupAndBoundaryRestrictionHypotheses
import R.AdditionalResults.N.NoetherianBlowupSequenceLevels
import R.AdditionalResults.R.RemoveTrivialBlowupSteps
import R.AdditionalResults.B.BlowupSequenceComparisonRelations
import R.AdditionalResults.S.SequenceTowerTransitionIdentities
import R.AdditionalResults.F.FlatPullbackOfBlowupSequences
import R.AdditionalResults.R.RetainedCentersInSequencePullbacks
import R.AdditionalResults.U.UniquenessOfReindexedSequencePullbacks
import R.AdditionalResults.B.BlowupSequenceBaseChangeProperties
import R.AdditionalResults.S.SequencePushforwardTrimUnitCenters
import R.AdditionalResults.P.PushforwardSequenceComposition
import R.AdditionalResults.F.FlatPullbackOfSequencePushforward
import R.AdditionalResults.B.BlowupSequencePushforwardUniqueness
import R.AdditionalResults.B.BoundaryResolutionByDimensionDescent
import R.AdditionalResults.B.BlowupSequenceClosedImmersionPushforward
import R.AdditionalResults.E.ExplicitBlowupSequenceConversions
import R.AdditionalResults.C.ControlledBlowupSequences
import R.AdditionalResults.F.FunctorialResolutionByBlowupTowers

universe u

open CategoryTheory AlgebraicGeometry CategoryTheory.Limits

noncomputable section

namespace SchemeGeometry

theorem pushforward_sequence_pullback
    (hres : BlowupRestrictionProperty.{u})
    (hno : BlowupPreservesNoetherian.{u})
    {X Y S S' : Scheme.{u}} (ι : S ⟶ X) (ι' : S' ⟶ Y) (h : Y ⟶ X) (h' : S' ⟶ S)
    [AlgebraicGeometry.IsClosedImmersion ι] [AlgebraicGeometry.IsClosedImmersion ι']
    [AlgebraicGeometry.Flat h]
    [AlgebraicGeometry.IsNoetherian X] [AlgebraicGeometry.IsNoetherian Y]
    (hsq : IsPullback ι' h' h ι)
    (s : BlowupSequenceData S) (s' : BlowupSequenceData S')
    (hs : s.CentersAvoidComponents) (hs' : s'.CentersAvoidComponents)
    (hpb : IsSequencePullback h' s'.toBlowupSequence s.toBlowupSequence) :
    IsSequencePullback h (pushforwardBlowupSequence ι' s' hres hno hs').toBlowupSequence
      (pushforwardBlowupSequence ι s hres hno hs).toBlowupSequence := by
  have hstrict : IsSequencePullback h
      (((pushforwardBlowupSequence ι s hres hno hs).toBlowupSequence).flatPullback h)
      ((pushforwardBlowupSequence ι s hres hno hs).toBlowupSequence) :=
    is_sequence_pullback_flat_pullback ((pushforwardBlowupSequence ι s hres hno hs).toBlowupSequence) h
  have hN : ∀ i : ℕ, i ≤ ((pushforwardBlowupSequence ι s hres hno hs).toBlowupSequence).length →
      AlgebraicGeometry.IsLocallyNoetherian (((pushforwardBlowupSequence ι s hres hno hs).toBlowupSequence).modelOver i) := by
    intro i hi
    have : AlgebraicGeometry.IsNoetherian (((pushforwardBlowupSequence ι s hres hno hs).toBlowupSequence).modelOver i) :=
      pushforward_stage_is_noetherian ι s hres hno hs i hi
    infer_instance
  have hN' : ∀ i : ℕ, i ≤ (((pushforwardBlowupSequence ι s hres hno hs).toBlowupSequence).flatPullback h).length →
      AlgebraicGeometry.IsLocallyNoetherian
        ((((pushforwardBlowupSequence ι s hres hno hs).toBlowupSequence).flatPullback h).modelOver i) := by
    intro i hi
    have : AlgebraicGeometry.IsNoetherian
        ((((pushforwardBlowupSequence ι s hres hno hs).toBlowupSequence).flatPullback h).modelOver i) :=
      noetherian_model_over
        (((pushforwardBlowupSequence ι s hres hno hs).toBlowupSequence).flatPullback h) i hi
    infer_instance
  have hRestrictCompat : IsSequencePushforward ι' s'.toBlowupSequence
      (((pushforwardBlowupSequence ι s hres hno hs).toBlowupSequence).flatPullback h) :=
    IsSequencePushforward.isSequencePushforward_of_flat_pullback ι ι' h h' hsq s.toBlowupSequence
      ((pushforwardBlowupSequence ι s hres hno hs).toBlowupSequence) s'.toBlowupSequence
      (((pushforwardBlowupSequence ι s hres hno hs).toBlowupSequence).flatPullback h) hN hN'
      (pushforward_blowup_sequence_spec ι s hres hno hs) hpb hstrict
  have hequiv : ((((pushforwardBlowupSequence ι s hres hno hs).toBlowupSequence).flatPullback h)).IsSequenceIso
      ((pushforwardBlowupSequence ι' s' hres hno hs').toBlowupSequence) :=
    IsSequencePushforward.unique_up_to_sequence_iso ι' hRestrictCompat
      (pushforward_blowup_sequence_spec ι' s' hres hno hs')
  exact IsSequencePullback.of_source_iso hstrict hequiv

theorem pushforward_reindexed_pullback
    (hres : BlowupRestrictionProperty.{u})
    (hno : BlowupPreservesNoetherian.{u})
    {X Y S S' : Scheme.{u}} (ι : S ⟶ X) (ι' : S' ⟶ Y) (h : Y ⟶ X) (h' : S' ⟶ S)
    [AlgebraicGeometry.IsClosedImmersion ι] [AlgebraicGeometry.IsClosedImmersion ι']
    [AlgebraicGeometry.Flat h]
    [AlgebraicGeometry.IsNoetherian X] [AlgebraicGeometry.IsNoetherian Y]
    (hsq : IsPullback ι' h' h ι)
    (s : BlowupSequenceData S) (s' : BlowupSequenceData S')
    (hs : s.CentersAvoidComponents) (hs' : s'.CentersAvoidComponents)
    (hpb : isPullbackAfterOmittingEmptyCenters h' s'.toBlowupSequence s.toBlowupSequence) :
    isPullbackAfterOmittingEmptyCenters h (pushforwardBlowupSequence ι' s' hres hno hs').toBlowupSequence
      (pushforwardBlowupSequence ι s hres hno hs).toBlowupSequence := by
  have : AlgebraicGeometry.Flat h' := by
    rw [← hsq.isoPullback_hom_snd]
    infer_instance
  have hRestrictedTower : IsSequencePullback h' (s.toBlowupSequence.flatPullback h') s.toBlowupSequence :=
    is_sequence_pullback_flat_pullback s.toBlowupSequence h'
  have hstrict : IsSequencePullback h
      (((pushforwardBlowupSequence ι s hres hno hs).toBlowupSequence).flatPullback h)
      ((pushforwardBlowupSequence ι s hres hno hs).toBlowupSequence) :=
    is_sequence_pullback_flat_pullback ((pushforwardBlowupSequence ι s hres hno hs).toBlowupSequence) h
  have hN : ∀ i : ℕ, i ≤ ((pushforwardBlowupSequence ι s hres hno hs).toBlowupSequence).length →
      AlgebraicGeometry.IsLocallyNoetherian (((pushforwardBlowupSequence ι s hres hno hs).toBlowupSequence).modelOver i) := by
    intro i hi
    have : AlgebraicGeometry.IsNoetherian (((pushforwardBlowupSequence ι s hres hno hs).toBlowupSequence).modelOver i) :=
      pushforward_stage_is_noetherian ι s hres hno hs i hi
    infer_instance
  have hN' : ∀ i : ℕ, i ≤ (((pushforwardBlowupSequence ι s hres hno hs).toBlowupSequence).flatPullback h).length →
      AlgebraicGeometry.IsLocallyNoetherian
        ((((pushforwardBlowupSequence ι s hres hno hs).toBlowupSequence).flatPullback h).modelOver i) := by
    intro i hi
    have : AlgebraicGeometry.IsNoetherian
        ((((pushforwardBlowupSequence ι s hres hno hs).toBlowupSequence).flatPullback h).modelOver i) :=
      noetherian_model_over
        (((pushforwardBlowupSequence ι s hres hno hs).toBlowupSequence).flatPullback h) i hi
    infer_instance
  have hRestrictCompat : IsSequencePushforward ι' (s.toBlowupSequence.flatPullback h')
      (((pushforwardBlowupSequence ι s hres hno hs).toBlowupSequence).flatPullback h) :=
    IsSequencePushforward.isSequencePushforward_of_flat_pullback ι ι' h h' hsq s.toBlowupSequence
      ((pushforwardBlowupSequence ι s hres hno hs).toBlowupSequence) (s.toBlowupSequence.flatPullback h')
      (((pushforwardBlowupSequence ι s hres hno hs).toBlowupSequence).flatPullback h) hN hN'
      (pushforward_blowup_sequence_spec ι s hres hno hs) hRestrictedTower hstrict
  have hTruncateCompat : IsSequencePushforward ι' (s.toBlowupSequence.flatPullback h').trimUnitCenters
      ((((pushforwardBlowupSequence ι s hres hno hs).toBlowupSequence).flatPullback h)).trimUnitCenters :=
    trim_unit_centers_pushforward ι' (s.toBlowupSequence.flatPullback h')
      (((pushforwardBlowupSequence ι s hres hno hs).toBlowupSequence).flatPullback h) hN' hRestrictCompat
  have heq : ((s.toBlowupSequence.flatPullback h').trimUnitCenters).IsSequenceIso s'.toBlowupSequence :=
    isPullbackAfterOmittingEmptyCenters.equiv_reindex hRestrictedTower.trim_unit_centers hpb
  have hTowerCompat : IsSequencePushforward ι' s'.toBlowupSequence
      ((((pushforwardBlowupSequence ι s hres hno hs).toBlowupSequence).flatPullback h)).trimUnitCenters :=
    IsSequencePushforward.of_iso_left ι' heq hTruncateCompat
  have hTruncatedTowerSpec : (((((pushforwardBlowupSequence ι s hres hno hs).toBlowupSequence).flatPullback h)).trimUnitCenters).IsSequenceIso
      ((pushforwardBlowupSequence ι' s' hres hno hs').toBlowupSequence) :=
    IsSequencePushforward.unique_up_to_sequence_iso ι' hTowerCompat
      (pushforward_blowup_sequence_spec ι' s' hres hno hs')
  exact isPullbackAfterOmittingEmptyCenters.of_equiv3 hstrict.trim_unit_centers hTruncatedTowerSpec

end SchemeGeometry
