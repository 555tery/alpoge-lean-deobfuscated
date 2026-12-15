/- Reading edition
Shows that two sequences satisfying the same compatibility condition on every surjective
étale cover are related by the specified sequence comparison.
-/

import Mathlib
import R.AdditionalResults.B.BlowupSequenceComparisonRelations
import R.AdditionalResults.A.AffineEmbeddingsAndSequenceDescent
import R.AdditionalResults.F.FlatDescentOfBlowupSequenceIsos
import R.AdditionalResults.A.AffineEtaleCoversByOpenCoproducts
import R.AdditionalResults.F.FunctorialResolutionByBlowupTowers

universe u

open CategoryTheory AlgebraicGeometry

noncomputable section

namespace SchemeGeometry

theorem sequence_equiv_of_etale_compat (R : AffineBlowupSequenceRule.{u}) :
    ∀ (k : Type u) [Field k] [CharZero k] (Y : Scheme.{u})
      (p : Y ⟶ Spec (CommRingCat.of k)) [AlgebraicGeometry.LocallyOfFiniteType p]
      [AlgebraicGeometry.QuasiCompact p] [AlgebraicGeometry.IsReduced Y]
      (B B' : BlowupSequence2 Y),
      IsEtaleDescentOfAffineRule R k Y p B → IsEtaleDescentOfAffineRule R k Y p B' → B.IsSequenceIso B' := by
  intro k hk hkReal Y p hft hqc hReductionBound B B' hB hB'
  obtain ⟨W, q, g, hCover3, hReduced, hNormBound3, hQCAux, hLimit, hAuxiliary4, hcomp⟩ :=
    exists_reduced_affine_etale_cover Y p
  have : AlgebraicGeometry.IsAffine W := hCover3
  have : AlgebraicGeometry.IsReduced W := hReduced
  have : AlgebraicGeometry.LocallyOfFiniteType q := hNormBound3
  have : AlgebraicGeometry.QuasiCompact q := hQCAux
  have : AlgebraicGeometry.Etale g := hLimit
  have : AlgebraicGeometry.Surjective g := hAuxiliary4
  have : AlgebraicGeometry.Flat g := inferInstance
  have hs : ∀ y : ↥Y, ∃ w : ↥W, g.base w = y := fun y => hAuxiliary4.surj y
  exact (hB W q g hcomp hs).exists_factor_of_surjective (hB' W q g hcomp hs) (BlowupSequence2.sequenceIso_refl _)

end SchemeGeometry

end
