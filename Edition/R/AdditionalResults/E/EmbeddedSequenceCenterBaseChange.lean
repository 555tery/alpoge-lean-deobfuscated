/- Reading edition
Shows that centers on strict transforms and their closure ideals pull back along the
reindexed stage maps of an embedded sequence base change.
-/

import Mathlib
import R.AdditionalResults.E.EmbeddedSequenceFlatBaseChange
import R.AdditionalResults.D.DroppedSubschemesUnderEmbeddedBaseChange
import R.AdditionalResults.F.FlatBaseChangeAndIdealSheafDescent
import R.AdditionalResults.E.EmbeddedSequencesInduceIntrinsicBlowups
import R.AdditionalResults.A.AffineSpaceEmbeddingPrincipalization

universe u

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry TopologicalSpace Opposite

noncomputable section

namespace SchemeGeometry

namespace EmbeddedSequenceBaseChange

variable {k : Type u} [Field k] [CharZero k] {Y : Scheme.{u}} [AlgebraicGeometry.IsAffine Y]
  {hDimY : Y ⟶ Spec (CommRingCat.of k)} [AlgebraicGeometry.LocallyOfFiniteType hDimY]
  {k' : Type u} [Field k'] [CharZero k'] {Y' : Scheme.{u}} [AlgebraicGeometry.IsAffine Y']
  {hOrthPrime : Y' ⟶ Spec (CommRingCat.of k')} [AlgebraicGeometry.LocallyOfFiniteType hOrthPrime]
  {S : EmbeddedSequenceData k Y hDimY} {S' : EmbeddedSequenceData k' Y' hOrthPrime}

private theorem map_eq_ker_subscheme_comp2 {X Y : Scheme.{u}} (f : X ⟶ Y) (I : X.IdealSheafData) :
    I.map f = Scheme.Hom.ker (I.subschemeι ≫ f) := rfl

theorem center_on_strict_eq_comap (F : EmbeddedSequenceBaseChange S S') (j : ℕ) (hj : j < S'.residueCount) :
    S'.centerOnStrict j =
      (S.centerOnStrict (F.reindex j)).comap (F.strictMap j hj.le) := by
  have h1 : S'.centerAt2 j
      = (S.centerAt2 (F.reindex j)).comap (F.stageMap j hj.le) := F.center_eq j hj
  have h2 : F.strictMap j hj.le ≫ S.strictInclusion (F.reindex j)
      = S'.strictInclusion j ≫ F.stageMap j hj.le := F.strict_map_comp_inclusion j hj.le
  calc S'.centerOnStrict j = (S'.centerAt2 j).comap (S'.strictInclusion j) := rfl
    _ = ((S.centerAt2 (F.reindex j)).comap (F.stageMap j hj.le)).comap (S'.strictInclusion j) := by
        rw [h1]
    _ = (S.centerAt2 (F.reindex j)).comap (S'.strictInclusion j ≫ F.stageMap j hj.le) := by
        simp [Scheme.IdealSheafData.comap_comp]
    _ = (S.centerAt2 (F.reindex j)).comap
          (F.strictMap j hj.le ≫ S.strictInclusion (F.reindex j)) := by rw [h2]
    _ = ((S.centerAt2 (F.reindex j)).comap (S.strictInclusion (F.reindex j))).comap
          (F.strictMap j hj.le) := by simp [Scheme.IdealSheafData.comap_comp]
    _ = (S.centerOnStrict (F.reindex j)).comap (F.strictMap j hj.le) := rfl

theorem closure_center_ideal_eq_comap (F : EmbeddedSequenceBaseChange S S') (j : ℕ) (hj : j < S'.residueCount) :
    S'.closureCenterIdeal j =
      (S.closureCenterIdeal (F.reindex j)).comap (F.strictMap j hj.le) := by
  have hFlat3 : AlgebraicGeometry.Flat (F.strictMap j hj.le) := F.flat_strict_map j hj.le
  have hNoethStalk : TopologicalSpace.NoetherianSpace ↥(S.strictSubscheme (F.reindex j)) :=
    S.strict_subscheme_noetherian_space3 (F.reindex j) (F.reindex_le_length hj.le)
  have hqc : AlgebraicGeometry.QuasiCompact (S.keptOpen (F.reindex j)).ι :=
    ⟨fun _ _ _ => TopologicalSpace.NoetherianSpace.isCompact _⟩
  have hpb : IsPullback (F.strictMap j hj.le ∣_ S.keptOpen (F.reindex j))
      ((F.strictMap j hj.le ⁻¹ᵁ S.keptOpen (F.reindex j)).ι)
      (S.keptOpen (F.reindex j)).ι (F.strictMap j hj.le) :=
    AlgebraicGeometry.isPullback_morphismRestrict _ _
  have key := comap_map_of_flat_pullback hpb
      ((S.centerOnStrict (F.reindex j)).comap (S.keptOpen (F.reindex j)).ι)
  have htrace : S'.centerOnStrict j
      = (S.centerOnStrict (F.reindex j)).comap (F.strictMap j hj.le) :=
    F.center_on_strict_eq_comap j hj
  have hcomap :
      ((S.centerOnStrict (F.reindex j)).comap (S.keptOpen (F.reindex j)).ι).comap
          (F.strictMap j hj.le ∣_ S.keptOpen (F.reindex j))
        = (S'.centerOnStrict j).comap
            ((F.strictMap j hj.le ⁻¹ᵁ S.keptOpen (F.reindex j)).ι) := by
    rw [htrace, ← Scheme.IdealSheafData.comap_comp, ← Scheme.IdealSheafData.comap_comp, hpb.w]
  rw [S'.closureCenterIdeal_eq j, S.closureCenterIdeal_eq (F.reindex j),
    ← map_eq_ker_subscheme_comp2 (S'.keptOpen j).ι, ← map_eq_ker_subscheme_comp2 (S.keptOpen (F.reindex j)).ι,
    F.kept_open_eq_preimage j hj, key, hcomap]

end EmbeddedSequenceBaseChange

end SchemeGeometry

end
