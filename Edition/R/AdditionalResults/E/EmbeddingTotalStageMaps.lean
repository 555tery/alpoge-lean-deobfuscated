/- Reading edition
Defines composite maps from total stages of an embedded blowup sequence to the base,
computes them recursively, matches them with the induced sequence, and derives that
dropped centers map into the singular locus.
-/

import Mathlib
import R.AdditionalResults.B.BlowupsAndMorphismsOnSchemeCoproducts
import R.AdditionalResults.S.SequenceTowerTransitionIdentities
import R.AdditionalResults.C.ControlledBlowupSequences
import R.AdditionalResults.A.AffineEmbeddingResolutionAssembly
import R.AdditionalResults.A.AffineSpaceEmbeddingPrincipalization
import R.AdditionalResults.F.FunctorialResolutionByBlowupTowers

universe u

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry TopologicalSpace Opposite

noncomputable section

namespace SchemeGeometry

namespace AffineSpaceEmbedding

variable {k : Type u} [Field k] [CharZero k] {Y : Scheme.{u}} [AlgebraicGeometry.IsAffine Y]
  {hDimY : Y ⟶ Spec (CommRingCat.of k)} [AlgebraicGeometry.LocallyOfFiniteType hDimY]
  (S : AffineSpaceEmbedding k Y hDimY)

def centersInSingularLocus : Prop :=
  ∀ i, i < S.residueCount → ∀ p : ↥(S.strictSubscheme i),
    p ∈ (((S.closureCenterIdeal i).support : TopologicalSpace.Closeds ↥(S.strictSubscheme i)) :
        Set ↥(S.strictSubscheme i)) →
      (S.strictCompose i ≫ S.strictZeroToY).base p ∈
        ((nonSmoothLocus hDimY : TopologicalSpace.Closeds ↥Y) : Set ↥Y)

def totalToBase (j : ℕ) : S.totalStage j ⟶ Y :=
  Nat.rec (motive := fun j => S.totalStage j ⟶ Y) S.totalStageZeroIso.hom
    (fun j ih => S.totalStep j ≫ ih) j

@[simp] theorem total_to_base_zero : S.totalToBase 0 = S.totalStageZeroIso.hom := rfl

@[simp] theorem total_to_base_succ (j : ℕ) :
    S.totalToBase (j + 1) = S.totalStep j ≫ S.totalToBase j := rfl

theorem total_to_base_eq_induced (h : S.totalStepsAreBlowups) (j : ℕ) :
    S.totalToBase j = (S.inducedSequence h).structureMap2 j := by
  induction j with
  | zero =>
      show S.totalStageZeroIso.hom = (S.inducedSequence h).structureMap2 0
      rw [(S.inducedSequence h).stage_map_zero]
      rfl
  | succ j ih =>
      have hb : (S.inducedSequence h).stepMap2 j = S.totalStep j := S.totalTower_map_succ j
      rw [total_to_base_succ, ih, (S.inducedSequence h).stage_map_succ, hb]
      rfl

theorem inl_comp_total_to_base (j : ℕ) :
    (coprod.inl : S.strictSubscheme j ⟶ S.totalStage j) ≫ S.totalToBase j =
      S.strictCompose j ≫ S.strictZeroToY := by
  induction j with
  | zero =>
      show (coprod.inl : S.strictSubscheme 0 ⟶ S.totalStage 0) ≫ S.totalStageZeroIso.hom
          = 𝟙 (S.strictSubscheme 0) ≫ S.strictZeroToY
      rw [Category.id_comp, strictZeroToY_eq]
  | succ j ih =>
      rw [total_to_base_succ, ← Category.assoc, S.inl_comp_totalStep j, Category.assoc, ih,
        strictCompose_succ, Category.assoc]

theorem centers_in_singular_locus_of_compat (h : S.totalStepsAreBlowups)
    (hc : S.InducedSingularCompatible h) : S.centersInSingularLocus := by
  intro i hi p hp
  have : AlgebraicGeometry.QuasiCompact (S.closureCenterIdeal i).subschemeι := inferInstance
  have : AlgebraicGeometry.QuasiCompact
      ((S.closureCenterIdeal i).subschemeι ≫ (coprod.inl : S.strictSubscheme i ⟶ S.totalStage i)) :=
    inferInstance
  have hcomap : (S.totalCenter i).comap (coprod.inl : S.strictSubscheme i ⟶ S.totalStage i)
      = S.closureCenterIdeal i := by
    have hk := comp_inl_ker_comap_inl (Y := S.droppedAccum i) (S.closureCenterIdeal i).subschemeι
    rw [Scheme.IdealSheafData.ker_subschemeι] at hk
    exact hk
  have hp2 : p ∈ ((S.totalCenter i).comap
      (coprod.inl : S.strictSubscheme i ⟶ S.totalStage i)).support := by
    rw [hcomap]
    exact hp
  have hp3 : (coprod.inl : S.strictSubscheme i ⟶ S.totalStage i).base p
      ∈ (S.totalCenter i).support :=
    AlgebraicGeometry.Scheme.IdealSheafData.mem_support_comap_iff.mp hp2
  have hmem := hc i hi _ hp3
  have e : (coprod.inl : S.strictSubscheme i ⟶ S.totalStage i) ≫ (S.inducedSequence h).structureMap2 i
      = S.strictCompose i ≫ S.strictZeroToY := by
    rw [← S.total_to_base_eq_induced h i]
    exact S.inl_comp_total_to_base i
  have key : ((S.inducedSequence h).structureMap2 i).base
      ((coprod.inl : S.strictSubscheme i ⟶ S.totalStage i).base p)
      = (S.strictCompose i ≫ S.strictZeroToY).base p :=
    congrArg (fun g : S.strictSubscheme i ⟶ Y => g.base p) e
  rw [← key]
  exact hmem

end AffineSpaceEmbedding

end SchemeGeometry

end
