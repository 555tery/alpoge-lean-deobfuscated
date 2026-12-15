/- Reading edition
Shows that enlarging a smooth affine ambient scheme by a closed immersion of positive
coordinate codimension pushes forward principalization sequences and preserves induced
reduced sequences up to isomorphism.
-/

import Mathlib
import R.AdditionalResults.B.BlowupExistenceByAffineGluing
import R.AdditionalResults.B.BlowupSequenceComparisonRelations
import R.AdditionalResults.L.LocallyCoordinateClosedEmbeddings
import R.AdditionalResults.E.EtaleCoordinatesForNormalCrossings
import R.AdditionalResults.E.EmbeddedSequencePushforwardIsomorphisms
import R.AdditionalResults.E.EmbeddedPushforwardInducedSequenceIso
import R.AdditionalResults.E.EmbeddingDataAndFieldBaseChange
import R.AdditionalResults.P.PrincipalizationAlgorithmRequirements
import R.AdditionalResults.E.EmbeddedSequencesInduceIntrinsicBlowups
import R.AdditionalResults.A.AffineSpaceEmbeddingPrincipalization
import R.AdditionalResults.B.BlowupSequenceIsoInvariance

universe u

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry

noncomputable section

namespace SchemeGeometry

namespace EmbeddingDatum

variable {k : Type u} [Field k] [CharZero k] {Y : Scheme.{u}}
  {p : Y ⟶ Spec (CommRingCat.of k)}

private theorem enlarged_embedding_comp_structure (G : EmbeddingDatum k Y p) {A' : Scheme.{u}}
    (q : A' ⟶ Spec (CommRingCat.of k)) (τ : G.ambient2 ⟶ A')
    (hτ : τ ≫ q = G.ambientStructureMap) :
    (G.emb ≫ τ) ≫ q = p := by
  rw [Category.assoc, hτ, G.comp_eq]

def enlargeRing (G : EmbeddingDatum k Y p) (A' : Scheme.{u}) [AlgebraicGeometry.IsAffine A']
    (q : A' ⟶ Spec (CommRingCat.of k)) [AlgebraicGeometry.Smooth q]
    [AlgebraicGeometry.LocallyOfFiniteType q] [AlgebraicGeometry.QuasiCompact q]
    (τ : G.ambient2 ⟶ A') [AlgebraicGeometry.IsClosedImmersion τ]
    (hτ : τ ≫ q = G.ambientStructureMap)
    (hKerEq14 : SupportContainsNoComponent (G.emb ≫ τ).ker)
    (hNormalCrossings2 : IsSimpleNormalCrossings q ([] : List A'.IdealSheafData)) :
    EmbeddingDatum k Y p :=
  ofClosedImmersion A' q (G.emb ≫ τ) hKerEq14 (enlarged_embedding_comp_structure G q τ hτ) hNormalCrossings2

@[simp]
theorem enlarge_ring_ambient (G : EmbeddingDatum k Y p) (A' : Scheme.{u})
    [AlgebraicGeometry.IsAffine A'] (q : A' ⟶ Spec (CommRingCat.of k))
    [AlgebraicGeometry.Smooth q] [AlgebraicGeometry.LocallyOfFiniteType q]
    [AlgebraicGeometry.QuasiCompact q] (τ : G.ambient2 ⟶ A')
    [AlgebraicGeometry.IsClosedImmersion τ] (hτ : τ ≫ q = G.ambientStructureMap)
    (hKerEq14 : SupportContainsNoComponent (G.emb ≫ τ).ker)
    (hNormalCrossings2 : IsSimpleNormalCrossings q ([] : List A'.IdealSheafData)) :
    (G.enlargeRing A' q τ hτ hKerEq14 hNormalCrossings2).ambient2 = A' := rfl

@[simp]
theorem enlarge_ring_structure_map (G : EmbeddingDatum k Y p) (A' : Scheme.{u})
    [AlgebraicGeometry.IsAffine A'] (q : A' ⟶ Spec (CommRingCat.of k))
    [AlgebraicGeometry.Smooth q] [AlgebraicGeometry.LocallyOfFiniteType q]
    [AlgebraicGeometry.QuasiCompact q] (τ : G.ambient2 ⟶ A')
    [AlgebraicGeometry.IsClosedImmersion τ] (hτ : τ ≫ q = G.ambientStructureMap)
    (hKerEq14 : SupportContainsNoComponent (G.emb ≫ τ).ker)
    (hNormalCrossings2 : IsSimpleNormalCrossings q ([] : List A'.IdealSheafData)) :
    (G.enlargeRing A' q τ hτ hKerEq14 hNormalCrossings2).ambientStructureMap = q := rfl

@[simp]
theorem enlarge_ring_emb (G : EmbeddingDatum k Y p) (A' : Scheme.{u})
    [AlgebraicGeometry.IsAffine A'] (q : A' ⟶ Spec (CommRingCat.of k))
    [AlgebraicGeometry.Smooth q] [AlgebraicGeometry.LocallyOfFiniteType q]
    [AlgebraicGeometry.QuasiCompact q] (τ : G.ambient2 ⟶ A')
    [AlgebraicGeometry.IsClosedImmersion τ] (hτ : τ ≫ q = G.ambientStructureMap)
    (hKerEq14 : SupportContainsNoComponent (G.emb ≫ τ).ker)
    (hNormalCrossings2 : IsSimpleNormalCrossings q ([] : List A'.IdealSheafData)) :
    (G.enlargeRing A' q τ hτ hKerEq14 hNormalCrossings2).emb = G.emb ≫ τ := rfl

private theorem pushforward_ker_closed_immersion {closedScheme A A' : Scheme.{u}} (e : closedScheme ⟶ A)
    [AlgebraicGeometry.IsClosedImmersion e] (σ : A ⟶ A') :
    pushforwardIdeal σ (Scheme.Hom.ker e) = Scheme.Hom.ker (e ≫ σ) :=
  (Scheme.Hom.ker_comp e σ).symm

theorem enlarge_ring_sequence_pushforward [AlgebraicGeometry.IsAffine Y]
    [AlgebraicGeometry.LocallyOfFiniteType p]
    (G : EmbeddingDatum k Y p) (algorithm3 : PrincipalizationAlgorithm.{u}) (hAlg : PrincipalizationRequirements algorithm3)
    (A' : Scheme.{u}) [AlgebraicGeometry.IsAffine A']
    (q : A' ⟶ Spec (CommRingCat.of k)) [AlgebraicGeometry.Smooth q]
    [AlgebraicGeometry.LocallyOfFiniteType q] [AlgebraicGeometry.QuasiCompact q]
    (τ : G.ambient2 ⟶ A') [AlgebraicGeometry.IsClosedImmersion τ]
    (hτ : τ ≫ q = G.ambientStructureMap)
    (hKerEq14 : SupportContainsNoComponent (G.emb ≫ τ).ker)
    (hNormalCrossings2 : IsSimpleNormalCrossings q ([] : List A'.IdealSheafData))
    (c : ℕ) (hc : 1 ≤ c) (hcodim : IsLocallyCoordinateSubspace q τ c) :
    IsSequencePushforward τ (G.toEmbeddedData algorithm3).blowupSequence
      ((G.enlargeRing A' q τ hτ hKerEq14 hNormalCrossings2).toEmbeddedData algorithm3).blowupSequence := by
  have hCompat : pushforwardIdeal τ (Scheme.Hom.ker G.emb) = Scheme.Hom.ker (G.emb ≫ τ) :=
    pushforward_ker_closed_immersion G.emb τ
  have hIndexJ : SupportContainsNoComponent (pushforwardIdeal τ (Scheme.Hom.ker G.emb)) := by
    rw [hCompat]; exact hKerEq14
  have key : ∀ (J : A'.IdealSheafData) (hJ' : SupportContainsNoComponent J),
      J = Scheme.Hom.ker (G.emb ≫ τ) →
      IsSequencePushforward τ (G.toEmbeddedData algorithm3).blowupSequence
        (algorithm3 k A' q J hJ' ([] : List A'.IdealSheafData) hNormalCrossings2).toBlowupSequence2 →
      IsSequencePushforward τ (G.toEmbeddedData algorithm3).blowupSequence
        ((G.enlargeRing A' q τ hτ hKerEq14 hNormalCrossings2).toEmbeddedData algorithm3).blowupSequence := by
    rintro J hJ' rfl h
    exact h
  exact key _ hIndexJ hCompat
    (hAlg.pushforward k G.ambient2 A' G.ambientStructureMap q τ hτ c hc hcodim
      (Scheme.Hom.ker G.emb) G.kernel_eq hIndexJ G.evalCompat hNormalCrossings2)

theorem enlarge_ring_reduced_sequence_iso [AlgebraicGeometry.IsAffine Y]
    [AlgebraicGeometry.IsReduced Y] [AlgebraicGeometry.LocallyOfFiniteType p]
    [AlgebraicGeometry.QuasiCompact p]
    (G : EmbeddingDatum k Y p) (algorithm3 : PrincipalizationAlgorithm.{u}) (hAlg : PrincipalizationRequirements algorithm3)
    (hw : inducesBlowups algorithm3)
    (A' : Scheme.{u}) [AlgebraicGeometry.IsAffine A']
    (q : A' ⟶ Spec (CommRingCat.of k)) [AlgebraicGeometry.Smooth q]
    [AlgebraicGeometry.LocallyOfFiniteType q] [AlgebraicGeometry.QuasiCompact q]
    (τ : G.ambient2 ⟶ A') [AlgebraicGeometry.IsClosedImmersion τ]
    (hτ : τ ≫ q = G.ambientStructureMap)
    (hKerEq14 : SupportContainsNoComponent (G.emb ≫ τ).ker)
    (hNormalCrossings2 : IsSimpleNormalCrossings q ([] : List A'.IdealSheafData))
    (c : ℕ) (hc : 1 ≤ c) (hcodim : IsLocallyCoordinateSubspace q τ c) :
    (inducedReducedAlgorithm algorithm3 hw k Y p G).IsSequenceIso
      (inducedReducedAlgorithm algorithm3 hw k Y p (G.enlargeRing A' q τ hτ hKerEq14 hNormalCrossings2)) := by
  have P : EmbeddedSequencePushforward (G.toEmbeddedData algorithm3)
      ((G.enlargeRing A' q τ hτ hKerEq14 hNormalCrossings2).toEmbeddedData algorithm3) :=
    @EmbeddedSequencePushforward.ofSequencePushforward k _ _ Y _ p _ (G.toEmbeddedData algorithm3)
      ((G.enlargeRing A' q τ hτ hKerEq14 hNormalCrossings2).toEmbeddedData algorithm3) τ
      (inferInstanceAs (AlgebraicGeometry.IsClosedImmersion τ)) rfl
      (enlarge_ring_sequence_pushforward G algorithm3 hAlg A' q τ hτ hKerEq14 hNormalCrossings2 c hc hcodim)
  exact P.induced_sequence_normalized_iso (hw k Y p G) (hw k Y p (G.enlargeRing A' q τ hτ hKerEq14 hNormalCrossings2))

private theorem embedded_data_emb_comp_enlargement [AlgebraicGeometry.IsAffine Y]
    [AlgebraicGeometry.LocallyOfFiniteType p]
    (G : EmbeddingDatum k Y p) (algorithm3 : PrincipalizationAlgorithm.{u})
    (A' : Scheme.{u}) [AlgebraicGeometry.IsAffine A']
    (q : A' ⟶ Spec (CommRingCat.of k)) [AlgebraicGeometry.Smooth q]
    [AlgebraicGeometry.LocallyOfFiniteType q] [AlgebraicGeometry.QuasiCompact q]
    (τ : G.ambient2 ⟶ A') [AlgebraicGeometry.IsClosedImmersion τ]
    (hτ : τ ≫ q = G.ambientStructureMap)
    (hKerEq14 : SupportContainsNoComponent (G.emb ≫ τ).ker)
    (hNormalCrossings2 : IsSimpleNormalCrossings q ([] : List A'.IdealSheafData)) :
    (G.toEmbeddedData algorithm3).emb ≫
        (show (G.toEmbeddedData algorithm3).ambient2 ⟶
            ((G.enlargeRing A' q τ hτ hKerEq14 hNormalCrossings2).toEmbeddedData algorithm3).ambient2 from τ) =
      ((G.enlargeRing A' q τ hτ hKerEq14 hNormalCrossings2).toEmbeddedData algorithm3).emb := rfl

private theorem enlargement_is_closed_immersion [AlgebraicGeometry.IsAffine Y]
    [AlgebraicGeometry.LocallyOfFiniteType p]
    (G : EmbeddingDatum k Y p) (algorithm3 : PrincipalizationAlgorithm.{u})
    (A' : Scheme.{u}) [AlgebraicGeometry.IsAffine A']
    (q : A' ⟶ Spec (CommRingCat.of k)) [AlgebraicGeometry.Smooth q]
    [AlgebraicGeometry.LocallyOfFiniteType q] [AlgebraicGeometry.QuasiCompact q]
    (τ : G.ambient2 ⟶ A') [AlgebraicGeometry.IsClosedImmersion τ]
    (hτ : τ ≫ q = G.ambientStructureMap)
    (hKerEq14 : SupportContainsNoComponent (G.emb ≫ τ).ker)
    (hNormalCrossings2 : IsSimpleNormalCrossings q ([] : List A'.IdealSheafData)) :
    AlgebraicGeometry.IsClosedImmersion
      (show (G.toEmbeddedData algorithm3).ambient2 ⟶
          ((G.enlargeRing A' q τ hτ hKerEq14 hNormalCrossings2).toEmbeddedData algorithm3).ambient2 from τ) :=
  inferInstanceAs (AlgebraicGeometry.IsClosedImmersion τ)

def enlargeRingComparison [AlgebraicGeometry.IsAffine Y]
    [AlgebraicGeometry.LocallyOfFiniteType p]
    (G : EmbeddingDatum k Y p) (algorithm3 : PrincipalizationAlgorithm.{u}) (hAlg : PrincipalizationRequirements algorithm3)
    (A' : Scheme.{u}) [AlgebraicGeometry.IsAffine A']
    (q : A' ⟶ Spec (CommRingCat.of k)) [AlgebraicGeometry.Smooth q]
    [AlgebraicGeometry.LocallyOfFiniteType q] [AlgebraicGeometry.QuasiCompact q]
    (τ : G.ambient2 ⟶ A') [AlgebraicGeometry.IsClosedImmersion τ]
    (hτ : τ ≫ q = G.ambientStructureMap)
    (hKerEq14 : SupportContainsNoComponent (G.emb ≫ τ).ker)
    (hNormalCrossings2 : IsSimpleNormalCrossings q ([] : List A'.IdealSheafData))
    (c : ℕ) (hc : 1 ≤ c) (hcodim : IsLocallyCoordinateSubspace q τ c) :
    EmbeddedSequencePushforward (G.toEmbeddedData algorithm3)
      ((G.enlargeRing A' q τ hτ hKerEq14 hNormalCrossings2).toEmbeddedData algorithm3) :=
  @EmbeddedSequencePushforward.ofSequencePushforward k _ _ Y _ p _ (G.toEmbeddedData algorithm3)
    ((G.enlargeRing A' q τ hτ hKerEq14 hNormalCrossings2).toEmbeddedData algorithm3) τ
    (enlargement_is_closed_immersion G algorithm3 A' q τ hτ hKerEq14 hNormalCrossings2)
    (embedded_data_emb_comp_enlargement G algorithm3 A' q τ hτ hKerEq14 hNormalCrossings2)
    (enlarge_ring_sequence_pushforward G algorithm3 hAlg A' q τ hτ hKerEq14 hNormalCrossings2 c hc hcodim)

theorem enlarge_ring_comparison_base_map [AlgebraicGeometry.IsAffine Y]
    [AlgebraicGeometry.LocallyOfFiniteType p]
    (G : EmbeddingDatum k Y p) (algorithm3 : PrincipalizationAlgorithm.{u}) (hAlg : PrincipalizationRequirements algorithm3)
    (A' : Scheme.{u}) [AlgebraicGeometry.IsAffine A']
    (q : A' ⟶ Spec (CommRingCat.of k)) [AlgebraicGeometry.Smooth q]
    [AlgebraicGeometry.LocallyOfFiniteType q] [AlgebraicGeometry.QuasiCompact q]
    (τ : G.ambient2 ⟶ A') [AlgebraicGeometry.IsClosedImmersion τ]
    (hτ : τ ≫ q = G.ambientStructureMap)
    (hKerEq14 : SupportContainsNoComponent (G.emb ≫ τ).ker)
    (hNormalCrossings2 : IsSimpleNormalCrossings q ([] : List A'.IdealSheafData))
    (c : ℕ) (hc : 1 ≤ c) (hcodim : IsLocallyCoordinateSubspace q τ c) :
    (G.enlargeRingComparison algorithm3 hAlg A' q τ hτ hKerEq14 hNormalCrossings2 c hc hcodim).baseMap2 =
      (show (G.toEmbeddedData algorithm3).ambient2 ⟶
          ((G.enlargeRing A' q τ hτ hKerEq14 hNormalCrossings2).toEmbeddedData algorithm3).ambient2 from τ) :=
  @EmbeddedSequencePushforward.of_sequence_pushforward_baseMap k _ _ Y _ p _ (G.toEmbeddedData algorithm3)
    ((G.enlargeRing A' q τ hτ hKerEq14 hNormalCrossings2).toEmbeddedData algorithm3) τ
    (enlargement_is_closed_immersion G algorithm3 A' q τ hτ hKerEq14 hNormalCrossings2)
    (embedded_data_emb_comp_enlargement G algorithm3 A' q τ hτ hKerEq14 hNormalCrossings2)
    (enlarge_ring_sequence_pushforward G algorithm3 hAlg A' q τ hτ hKerEq14 hNormalCrossings2 c hc hcodim)

end EmbeddingDatum

end SchemeGeometry

end
