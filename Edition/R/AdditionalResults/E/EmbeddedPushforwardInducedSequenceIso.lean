/- Reading edition
Combines isomorphisms of strict subschemes and accumulated dropped components to show that
embedded pushforward preserves induced and normalized blowup sequences up to isomorphism.
-/

import Mathlib
import R.AdditionalResults.B.BlowupUniversalPropertyBasics
import R.AdditionalResults.B.BlowupsAndMorphismsOnSchemeCoproducts
import R.AdditionalResults.B.BlowupSequenceComparisonRelations
import R.AdditionalResults.E.EmbeddedSequencePushforwardIsomorphisms
import R.AdditionalResults.E.EmbeddedPushforwardComponentTransport
import R.AdditionalResults.T.TrimmingUnitCentersFunctoriality
import R.AdditionalResults.E.EmbeddedSequencesInduceIntrinsicBlowups
import R.AdditionalResults.E.EmbeddedSequenceStageMaps
import R.AdditionalResults.A.AffineSpaceEmbeddingPrincipalization
import R.AdditionalResults.B.BlowupSequenceIsoInvariance

universe u

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry

noncomputable section

namespace SchemeGeometry

namespace EmbeddedSequencePushforward

variable {k : Type u} [Field k] [CharZero k] {Y : Scheme.{u}} [AlgebraicGeometry.IsAffine Y]
  {hDimY : Y ⟶ Spec (CommRingCat.of k)} [AlgebraicGeometry.LocallyOfFiniteType hDimY]
  {S S' : EmbeddedSequenceData k Y hDimY}

theorem le_target_residue_count (P : EmbeddedSequencePushforward S S') {i : ℕ} (hi : i ≤ S.residueCount) : i ≤ S'.residueCount := by
  rw [← P.lengthEq2]; exact hi

theorem lt_target_residue_count (P : EmbeddedSequencePushforward S S') {i : ℕ} (hi : i < S.residueCount) : i < S'.residueCount := by
  rw [← P.lengthEq2]; exact hi

private def droppedAccumIsoRec (P : EmbeddedSequencePushforward S S') [AlgebraicGeometry.IsReduced Y] :
    ∀ i : ℕ, i ≤ S'.residueCount → (S.droppedAccum i ≅ S'.droppedAccum i) := fun i =>
  Nat.rec (motive := fun n => n ≤ S'.residueCount → (S.droppedAccum n ≅ S'.droppedAccum n))
    (fun _ => eqToIso (S.droppedAccum_zero.trans S'.droppedAccum_zero.symm))
    (fun n ih hn => coprod.mapIso (ih (Nat.le_of_succ_le hn))
      (P.droppedSubschemeIso n (lt_of_lt_of_le (Nat.lt_succ_self n) hn))) i

theorem exists_compatible_dropped_accum_iso (P : EmbeddedSequencePushforward S S')
    [AlgebraicGeometry.IsReduced Y] :
    ∃ e : ∀ i : ℕ, i ≤ S'.residueCount → (S.droppedAccum i ≅ S'.droppedAccum i),
      (∀ h : (0 : ℕ) ≤ S'.residueCount,
          (e 0 h).hom = eqToHom (S.droppedAccum_zero.trans S'.droppedAccum_zero.symm)) ∧
      (∀ (i : ℕ) (hi : i < S'.residueCount),
          S.accumInl i ≫ (e (i + 1) hi).hom = (e i hi.le).hom ≫ S'.accumInl i) ∧
      (∀ (i : ℕ) (hi : i < S'.residueCount),
          S.accumInr i ≫ (e (i + 1) hi).hom =
            (P.droppedSubschemeIso i hi).hom ≫ S'.accumInr i) := by
  refine ⟨droppedAccumIsoRec P, fun _ => rfl, ?_, ?_⟩
  · intro i hi
    show (coprod.inl : S.droppedAccum i ⟶ S.droppedAccum i ⨿ S.droppedSubscheme i) ≫
        coprod.map (droppedAccumIsoRec P i hi.le).hom (P.droppedSubschemeIso i hi).hom =
      (droppedAccumIsoRec P i hi.le).hom ≫
        (coprod.inl : S'.droppedAccum i ⟶ S'.droppedAccum i ⨿ S'.droppedSubscheme i)
    simp
  · intro i hi
    show (coprod.inr : S.droppedSubscheme i ⟶ S.droppedAccum i ⨿ S.droppedSubscheme i) ≫
        coprod.map (droppedAccumIsoRec P i hi.le).hom (P.droppedSubschemeIso i hi).hom =
      (P.droppedSubschemeIso i hi).hom ≫
        (coprod.inr : S'.droppedSubscheme i ⟶ S'.droppedAccum i ⨿ S'.droppedSubscheme i)
    simp

def droppedAccumIso (P : EmbeddedSequencePushforward S S') [AlgebraicGeometry.IsReduced Y] (i : ℕ)
    (hi : i ≤ S'.residueCount) : S.droppedAccum i ≅ S'.droppedAccum i :=
  P.exists_compatible_dropped_accum_iso.choose i hi

theorem dropped_accum_iso_zero_hom (P : EmbeddedSequencePushforward S S') [AlgebraicGeometry.IsReduced Y]
    (h : (0 : ℕ) ≤ S'.residueCount) :
    (P.droppedAccumIso 0 h).hom =
      eqToHom (S.droppedAccum_zero.trans S'.droppedAccum_zero.symm) :=
  P.exists_compatible_dropped_accum_iso.choose_spec.1 h

@[reassoc]
theorem accum_inl_dropped_accum_iso (P : EmbeddedSequencePushforward S S')
    [AlgebraicGeometry.IsReduced Y] (i : ℕ) (hi : i < S'.residueCount) :
    S.accumInl i ≫ (P.droppedAccumIso (i + 1) hi).hom =
      (P.droppedAccumIso i hi.le).hom ≫ S'.accumInl i :=
  P.exists_compatible_dropped_accum_iso.choose_spec.2.1 i hi

@[reassoc]
theorem accum_inr_dropped_accum_iso (P : EmbeddedSequencePushforward S S')
    [AlgebraicGeometry.IsReduced Y] (i : ℕ) (hi : i < S'.residueCount) :
    S.accumInr i ≫ (P.droppedAccumIso (i + 1) hi).hom =
      (P.droppedSubschemeIso i hi).hom ≫ S'.accumInr i :=
  P.exists_compatible_dropped_accum_iso.choose_spec.2.2 i hi

def totalStageIso (P : EmbeddedSequencePushforward S S') [AlgebraicGeometry.IsReduced Y] (i : ℕ)
    (hi : i ≤ S'.residueCount) : S.totalStage i ≅ S'.totalStage i :=
  coprod.mapIso (P.strictSubschemeIso i hi) (P.droppedAccumIso i hi)

theorem total_stage_iso_hom (P : EmbeddedSequencePushforward S S') [AlgebraicGeometry.IsReduced Y] (i : ℕ)
    (hi : i ≤ S'.residueCount) :
    (P.totalStageIso i hi).hom =
      coprod.map (P.strictSubschemeIso i hi).hom (P.droppedAccumIso i hi).hom := rfl

@[reassoc]
theorem inl_total_stage_iso_hom (P : EmbeddedSequencePushforward S S') [AlgebraicGeometry.IsReduced Y] (i : ℕ)
    (hi : i ≤ S'.residueCount) :
    (coprod.inl : S.strictSubscheme i ⟶ S.totalStage i) ≫ (P.totalStageIso i hi).hom =
      (P.strictSubschemeIso i hi).hom ≫ (coprod.inl : S'.strictSubscheme i ⟶ S'.totalStage i) := by
  rw [P.total_stage_iso_hom i hi]
  simp

@[reassoc]
theorem inr_total_stage_iso_hom (P : EmbeddedSequencePushforward S S') [AlgebraicGeometry.IsReduced Y] (i : ℕ)
    (hi : i ≤ S'.residueCount) :
    (coprod.inr : S.droppedAccum i ⟶ S.totalStage i) ≫ (P.totalStageIso i hi).hom =
      (P.droppedAccumIso i hi).hom ≫ (coprod.inr : S'.droppedAccum i ⟶ S'.totalStage i) := by
  rw [P.total_stage_iso_hom i hi]
  simp

private theorem comap_iso_hom_inv3 {A B : Scheme.{u}} (e : A ≅ B) (I : B.IdealSheafData) :
    (I.comap e.hom).comap e.inv = I := by
  rw [← Scheme.IdealSheafData.comap_comp, e.inv_hom_id, Scheme.IdealSheafData.comap_id]

private theorem comap_iso_inv_hom {A B : Scheme.{u}} (e : A ≅ B) (I : A.IdealSheafData) :
    (I.comap e.inv).comap e.hom = I := by
  rw [← Scheme.IdealSheafData.comap_comp, e.hom_inv_id, Scheme.IdealSheafData.comap_id]

private theorem comap_map_of_iso_square {A B A' B' : Scheme.{u}} (eA : A ≅ A') (eB : B ≅ B')
    (u : A ⟶ B) (u' : A' ⟶ B') (hcomm : u ≫ eB.hom = eA.hom ≫ u')
    (J : A'.IdealSheafData) :
    (J.map u').comap eB.hom = (J.comap eA.hom).map u := by
  have hcomm' : u' ≫ eB.inv = eA.inv ≫ u := by
    rw [Iso.eq_inv_comp, ← Category.assoc, ← hcomm, Category.assoc, eB.hom_inv_id,
      Category.comp_id]
  refine le_antisymm ?_ ?_
  · rw [Scheme.IdealSheafData.le_map_iff_comap_le, ← Scheme.IdealSheafData.comap_comp, hcomm,
      Scheme.IdealSheafData.comap_comp]
    exact Scheme.IdealSheafData.comap_mono _
      (Scheme.IdealSheafData.le_map_iff_comap_le.mp le_rfl)
  · have key : ((J.comap eA.hom).map u).comap eB.inv ≤ J.map u' := by
      rw [Scheme.IdealSheafData.le_map_iff_comap_le, ← Scheme.IdealSheafData.comap_comp, hcomm',
        Scheme.IdealSheafData.comap_comp]
      have h2 : (((J.comap eA.hom).map u).comap u).comap eA.inv ≤
          (J.comap eA.hom).comap eA.inv :=
        Scheme.IdealSheafData.comap_mono eA.inv
          (Scheme.IdealSheafData.le_map_iff_comap_le.mp
            (le_rfl : (J.comap eA.hom).map u ≤ (J.comap eA.hom).map u))
      rw [comap_iso_hom_inv3 eA J] at h2
      exact h2
    have h3 : (((J.comap eA.hom).map u).comap eB.inv).comap eB.hom ≤
        (J.map u').comap eB.hom :=
      Scheme.IdealSheafData.comap_mono eB.hom key
    rwa [comap_iso_inv_hom eB] at h3

theorem comap_total_center (P : EmbeddedSequencePushforward S S') [AlgebraicGeometry.IsReduced Y] (i : ℕ)
    (hi : i < S'.residueCount) :
    (S'.totalCenter i).comap (P.totalStageIso i hi.le).hom = S.totalCenter i := by
  have h := comap_map_of_iso_square (P.strictSubschemeIso i hi.le) (P.totalStageIso i hi.le)
      (coprod.inl : S.strictSubscheme i ⟶ S.totalStage i)
      (coprod.inl : S'.strictSubscheme i ⟶ S'.totalStage i)
      (P.inl_total_stage_iso_hom i hi.le) (S'.closureCenterIdeal i)
  rw [P.comap_closureCenterIdeal i hi] at h
  exact h

private theorem total_stage_iso_step_comp (P : EmbeddedSequencePushforward S S')
    [AlgebraicGeometry.IsReduced Y] (i : ℕ) (hi : i < S'.residueCount) :
    (P.totalStageIso (i + 1) hi).hom ≫ S'.totalStep i
      = S.totalStep i ≫ (P.totalStageIso i hi.le).hom := by
  refine coprod.hom_ext ?_ ?_
  · rw [P.inl_total_stage_iso_hom_assoc (i + 1) hi, S'.inl_comp_totalStep i, S.inl_totalStep_assoc2 i,
      P.inl_total_stage_iso_hom i hi.le]
    exact P.strict_iso_hom_comp_step_assoc i hi _
  · refine S.accum_succ_hom_ext i ?_ ?_
    · rw [P.inr_total_stage_iso_hom_assoc (i + 1) hi, P.accum_inl_dropped_accum_iso_assoc i hi,
        S'.accumInl_totalStep2 i, S.accumInl_totalStep_assoc i,
        P.inr_total_stage_iso_hom i hi.le]
    · rw [P.inr_total_stage_iso_hom_assoc (i + 1) hi, P.accum_inr_dropped_accum_iso_assoc i hi,
        S'.accumInr_totalStep2 i, S.accumInr_totalStep_assoc i,
        P.inl_total_stage_iso_hom i hi.le]
      exact P.droppedSubschemeIso_hom_inclusion_assoc i hi _

theorem induced_sequence_iso (P : EmbeddedSequencePushforward S S') [AlgebraicGeometry.IsReduced Y]
    (h : S.totalStepsAreBlowups) (h' : S'.totalStepsAreBlowups) :
    (S.inducedSequence h).IsSequenceIso (S'.inducedSequence h') := by
  refine ⟨P.lengthEq2, fun i hi => P.totalStageIso i (P.le_target_residue_count hi), ?_, ?_, ?_⟩
  · show (P.totalStageIso 0 (Nat.zero_le _)).hom ≫ S'.totalStageZeroIso.hom = S.totalStageZeroIso.hom
    refine coprod.hom_ext ?_ ?_
    · rw [P.inl_total_stage_iso_hom_assoc 0 (Nat.zero_le _), S'.inl_totalStageZeroIso_hom,
        S.inl_totalStageZeroIso_hom]
      exact P.strict_iso_hom_comp_zero
    · have hB : IsInitial (S.droppedAccum 0) := initialIsInitial
      exact hB.hom_ext _ _
  · intro i hi
    rw [inducedSequence_step S' h' i, inducedSequence_step S h i]
    exact P.total_stage_iso_step_comp i (P.lt_target_residue_count hi)
  · intro i hi
    exact P.comap_total_center i (P.lt_target_residue_count hi)

theorem induced_sequence_normalized_iso (P : EmbeddedSequencePushforward S S') [AlgebraicGeometry.IsReduced Y]
    (h : S.totalStepsAreBlowups) (h' : S'.totalStepsAreBlowups) :
    (S.inducedSequenceNormalized h).IsSequenceIso (S'.inducedSequenceNormalized h') :=
  (P.induced_sequence_iso h h').trimUnitCenters

end EmbeddedSequencePushforward

end SchemeGeometry

end
