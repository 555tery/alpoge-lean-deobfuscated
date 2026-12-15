/- Reading edition
Defines a characteristic zero principalization algorithm and its compatibility
requirements, and proves that field homomorphisms induce flat surjective morphisms of
spectra.
-/

import Mathlib
import R.AdditionalResults.B.BlowupSequenceComparisonRelations
import R.AdditionalResults.L.LocallyCoordinateClosedEmbeddings
import R.AdditionalResults.E.EtaleCoordinatesForNormalCrossings
import R.AdditionalResults.C.ControlledBlowupSequences
import R.AdditionalResults.F.FunctorialResolutionByBlowupTowers

universe u

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry

noncomputable section

namespace SchemeGeometry

abbrev PrincipalizationAlgorithm : Type (u + 1) :=
  ∀ (k : Type u) [Field k] [CharZero k] (X : Scheme.{u})
    (p : X ⟶ Spec (CommRingCat.of k))
    [AlgebraicGeometry.Smooth p] [AlgebraicGeometry.LocallyOfFiniteType p]
    [AlgebraicGeometry.QuasiCompact p]
    (I : X.IdealSheafData), SupportContainsNoComponent I →
      ∀ E : List X.IdealSheafData, IsSimpleNormalCrossings p E → ControlledBlowupSequence p I E

abbrev fieldSpecMap (k K : Type u) [Field k] [Field K] (f : k →+* K) :
    Spec (CommRingCat.of K) ⟶ Spec (CommRingCat.of k) :=
  Spec.map (CommRingCat.ofHom f)

theorem fieldSpecMap_eq (k K : Type u) [Field k] [Field K] (f : k →+* K) :
    fieldSpecMap k K f = Spec.map (CommRingCat.ofHom f) := rfl

instance fieldSpecMapSurjective (k K : Type u) [Field k] [Field K] (f : k →+* K) :
    Surjective (fieldSpecMap k K f) := by
  have hk : Subsingleton (PrimeSpectrum k) := by
    refine ⟨fun x y => ?_⟩
    have hx : x.asIdeal = ⊥ := x.asIdeal.eq_bot_or_top.resolve_right x.isPrime.ne_top
    have hy : y.asIdeal = ⊥ := y.asIdeal.eq_bot_or_top.resolve_right y.isPrime.ne_top
    exact PrimeSpectrum.ext (hx.trans hy.symm)
  obtain ⟨x⟩ : Nonempty (PrimeSpectrum K) := inferInstance
  refine ⟨fun y => ⟨x, ?_⟩⟩
  exact Subsingleton.elim (α := PrimeSpectrum k) _ _

instance fieldSpecMapFlat (k K : Type u) [Field k] [Field K] (f : k →+* K) :
    Flat (fieldSpecMap k K f) := by
  show Flat (Spec.map (CommRingCat.ofHom f))
  let _inst : Algebra k K := f.toAlgebra
  have hFlat : Module.Flat k K := inferInstance
  have hf : RingHom.Flat (CommRingCat.ofHom f).hom := hFlat
  exact HasRingHomProperty.Spec_iff.mpr hf

structure PrincipalizationRequirements (A : PrincipalizationAlgorithm.{u}) : Prop where
  pushforward :
    ∀ (k : Type u) [Field k] [CharZero k] (S X : Scheme.{u})
      (pS : S ⟶ Spec (CommRingCat.of k)) (p : X ⟶ Spec (CommRingCat.of k))
      [AlgebraicGeometry.Smooth pS] [AlgebraicGeometry.LocallyOfFiniteType pS]
      [AlgebraicGeometry.QuasiCompact pS]
      [AlgebraicGeometry.Smooth p] [AlgebraicGeometry.LocallyOfFiniteType p]
      [AlgebraicGeometry.QuasiCompact p]
      (j : S ⟶ X) [IsClosedImmersion j] (_ : j ≫ p = pS)
      (c : ℕ) (_ : 1 ≤ c) (_ : IsLocallyCoordinateSubspace p j c)
      (I : S.IdealSheafData) (hI : SupportContainsNoComponent I)
      (hIX : SupportContainsNoComponent (pushforwardIdeal j I))
      (hES : IsSimpleNormalCrossings pS ([] : List S.IdealSheafData))
      (hSnc2 : IsSimpleNormalCrossings p ([] : List X.IdealSheafData)),
      IsSequencePushforward j (A k S pS I hI [] hES).toBlowupSequence2
        (A k X p (pushforwardIdeal j I) hIX [] hSnc2).toBlowupSequence2
  base_change :
    ∀ (k : Type u) [Field k] [CharZero k] (X : Scheme.{u})
      (p : X ⟶ Spec (CommRingCat.of k))
      [AlgebraicGeometry.Smooth p] [AlgebraicGeometry.LocallyOfFiniteType p]
      [AlgebraicGeometry.QuasiCompact p]
      (I : X.IdealSheafData) (hI : SupportContainsNoComponent I)
      (E : List X.IdealSheafData) (hE : IsSimpleNormalCrossings p E)
      (K : Type u) [Field K] [CharZero K] (f : k →+* K)
      [AlgebraicGeometry.Smooth (pullback.snd p (fieldSpecMap k K f))]
      [AlgebraicGeometry.LocallyOfFiniteType (pullback.snd p (fieldSpecMap k K f))]
      [AlgebraicGeometry.QuasiCompact (pullback.snd p (fieldSpecMap k K f))]
      (hI' : SupportContainsNoComponent (I.comap (pullback.fst p (fieldSpecMap k K f))))
      (hSnc3 : IsSimpleNormalCrossings (pullback.snd p (fieldSpecMap k K f))
        (E.map fun D => D.comap (pullback.fst p (fieldSpecMap k K f)))),
      isPullbackAfterOmittingEmptyCenters (pullback.fst p (fieldSpecMap k K f))
        (A K (pullback p (fieldSpecMap k K f)) (pullback.snd p (fieldSpecMap k K f))
          (I.comap (pullback.fst p (fieldSpecMap k K f))) hI'
          (E.map fun D => D.comap (pullback.fst p (fieldSpecMap k K f))) hSnc3).toBlowupSequence2
        (A k X p I hI E hE).toBlowupSequence2
  fieldExtension :
    ∀ (k : Type u) [Field k] [CharZero k] (X : Scheme.{u})
      (p : X ⟶ Spec (CommRingCat.of k))
      [AlgebraicGeometry.Smooth p] [AlgebraicGeometry.LocallyOfFiniteType p]
      [AlgebraicGeometry.QuasiCompact p]
      (I : X.IdealSheafData) (hI : SupportContainsNoComponent I)
      (E : List X.IdealSheafData) (hE : IsSimpleNormalCrossings p E)
      (K : Type u) [Field K] [CharZero K] (f : k →+* K)
      [AlgebraicGeometry.Smooth (pullback.snd p (fieldSpecMap k K f))]
      [AlgebraicGeometry.LocallyOfFiniteType (pullback.snd p (fieldSpecMap k K f))]
      [AlgebraicGeometry.QuasiCompact (pullback.snd p (fieldSpecMap k K f))]
      (hI' : SupportContainsNoComponent (I.comap (pullback.fst p (fieldSpecMap k K f))))
      (hSnc3 : IsSimpleNormalCrossings (pullback.snd p (fieldSpecMap k K f))
        (E.map fun D => D.comap (pullback.fst p (fieldSpecMap k K f)))),
      IsSequencePullback (pullback.fst p (fieldSpecMap k K f))
        (A K (pullback p (fieldSpecMap k K f)) (pullback.snd p (fieldSpecMap k K f))
          (I.comap (pullback.fst p (fieldSpecMap k K f))) hI'
          (E.map fun D => D.comap (pullback.fst p (fieldSpecMap k K f))) hSnc3).toBlowupSequence2
        (A k X p I hI E hE).toBlowupSequence2
  mainStep2 :
    ∀ (k : Type u) [Field k] [CharZero k] (X : Scheme.{u})
      (p : X ⟶ Spec (CommRingCat.of k))
      [AlgebraicGeometry.Smooth p] [AlgebraicGeometry.LocallyOfFiniteType p]
      [AlgebraicGeometry.QuasiCompact p]
      (I : X.IdealSheafData) (hI : SupportContainsNoComponent I)
      (E : List X.IdealSheafData) (hE : IsSimpleNormalCrossings p E),
      (A k X p I hI E hE).finalIdeal = ⊤
  smoothPullback :
    ∀ (k : Type u) [Field k] [CharZero k] (X : Scheme.{u})
      (p : X ⟶ Spec (CommRingCat.of k))
      [AlgebraicGeometry.Smooth p] [AlgebraicGeometry.LocallyOfFiniteType p]
      [AlgebraicGeometry.QuasiCompact p]
      (I : X.IdealSheafData) (hI : SupportContainsNoComponent I)
      (E : List X.IdealSheafData) (hE : IsSimpleNormalCrossings p E)
      (X' : Scheme.{u}) (p' : X' ⟶ Spec (CommRingCat.of k))
      [AlgebraicGeometry.Smooth p'] [AlgebraicGeometry.LocallyOfFiniteType p']
      [AlgebraicGeometry.QuasiCompact p']
      (φ : X' ⟶ X) [AlgebraicGeometry.Smooth φ] (_ : φ ≫ p = p')
      (hI' : SupportContainsNoComponent (I.comap φ))
      (hSnc3 : IsSimpleNormalCrossings p' (E.map fun D => D.comap φ)),
      isPullbackAfterOmittingEmptyCenters φ
        (A k X' p' (I.comap φ) hI' (E.map fun D => D.comap φ) hSnc3).toBlowupSequence2
        (A k X p I hI E hE).toBlowupSequence2
  dimStep :
    ∀ (k : Type u) [Field k] [CharZero k] (X : Scheme.{u})
      (p : X ⟶ Spec (CommRingCat.of k))
      [AlgebraicGeometry.Smooth p] [AlgebraicGeometry.LocallyOfFiniteType p]
      [AlgebraicGeometry.QuasiCompact p]
      (I : X.IdealSheafData) (hI : SupportContainsNoComponent I)
      (E : List X.IdealSheafData) (hE : IsSimpleNormalCrossings p E)
      (X' : Scheme.{u}) (p' : X' ⟶ Spec (CommRingCat.of k))
      [AlgebraicGeometry.Smooth p'] [AlgebraicGeometry.LocallyOfFiniteType p']
      [AlgebraicGeometry.QuasiCompact p']
      (φ : X' ⟶ X) [AlgebraicGeometry.Smooth φ] [AlgebraicGeometry.Surjective φ]
      (_ : φ ≫ p = p')
      (hI' : SupportContainsNoComponent (I.comap φ))
      (hSnc3 : IsSimpleNormalCrossings p' (E.map fun D => D.comap φ)),
      IsSequencePullback φ
        (A k X' p' (I.comap φ) hI' (E.map fun D => D.comap φ) hSnc3).toBlowupSequence2
        (A k X p I hI E hE).toBlowupSequence2

namespace PrincipalizationRequirements

theorem output_satisfies_requirement {A : PrincipalizationAlgorithm.{u}} (h : PrincipalizationRequirements A)
    (k : Type u) [Field k] [CharZero k] (X : Scheme.{u})
    (p : X ⟶ Spec (CommRingCat.of k))
    [AlgebraicGeometry.Smooth p] [AlgebraicGeometry.LocallyOfFiniteType p]
    [AlgebraicGeometry.QuasiCompact p]
    (I : X.IdealSheafData) (hI : SupportContainsNoComponent I)
    (E : List X.IdealSheafData) (hE : IsSimpleNormalCrossings p E) :
    (A k X p I hI E hE).isResolved :=
  (ControlledBlowupSequence.is_resolved_iff_final_ideal_eq_top _).mpr (h.mainStep2 k X p I hI E hE)

end PrincipalizationRequirements

end SchemeGeometry
