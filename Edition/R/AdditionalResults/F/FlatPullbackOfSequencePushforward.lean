/- Reading edition
Shows closed immersions are stable under pullback, that compatible stage maps commute with
structure maps, and that pushforward relations of blowup sequences along closed immersions
persist under flat base change.
-/

import Mathlib
import R.AdditionalResults.B.BlowupUniversalPropertyBasics
import R.AdditionalResults.B.BlowupExistenceByAffineGluing
import R.AdditionalResults.B.BlowupSequenceComparisonRelations
import R.AdditionalResults.S.SequenceTowerTransitionIdentities
import R.AdditionalResults.S.StrictTransformsAndExceptionalFactors
import R.AdditionalResults.F.FlatBaseChangeOfStrictTransforms
import R.AdditionalResults.F.FlatBaseChangeAndIdealSheafDescent
import R.AdditionalResults.B.BlowupSequenceBaseChangeProperties
import R.AdditionalResults.K.KernelIdealSheafFlatBaseChange
import R.AdditionalResults.C.ControlledBlowupSequences
import R.AdditionalResults.F.FunctorialResolutionByBlowupTowers

universe u

open CategoryTheory AlgebraicGeometry CategoryTheory.Limits

namespace SchemeGeometry

private theorem flat_of_isPullback {A B C D : Scheme.{u}}
    {a : A ⟶ B} {b : A ⟶ C} {c : B ⟶ D} {d : C ⟶ D}
    (sq : IsPullback a b c d) (hd : AlgebraicGeometry.Flat d) :
    AlgebraicGeometry.Flat a := by
  have := hd
  have : AlgebraicGeometry.Flat (pullback.snd d c) := inferInstance
  rw [← sq.flip.isoPullback_hom_snd]
  infer_instance

private theorem isClosedImmersion_of_isPullback {A B C D : Scheme.{u}}
    {a : A ⟶ B} {b : A ⟶ C} {c : B ⟶ D} {d : C ⟶ D}
    (sq : IsPullback a b c d) (hd : IsClosedImmersion d) : IsClosedImmersion a := by
  have := hd
  have : IsClosedImmersion (pullback.snd d c) := inferInstance
  rw [← sq.flip.isoPullback_hom_snd]
  infer_instance

theorem stageMaps_commute_of_comparison {S X : Scheme.{u}} (s : BlowupSequence2 S) (t : BlowupSequence2 X)
    (L : ℕ) (j : S ⟶ X) (σ : ∀ i : ℕ, i ≤ L → (s.modelOver i ⟶ t.modelOver i))
    (hResidualZero : σ 0 (Nat.zero_le _) ≫ t.isoZero.hom = s.isoZero.hom ≫ j)
    (hIndexLe9 : ∀ i : ℕ, ∀ hi : i < L,
      σ (i + 1) hi ≫ t.stepMap2 i = s.stepMap2 i ≫ σ i hi.le) :
    ∀ b : ℕ, ∀ hb : b ≤ L, σ b hb ≫ t.structureMap2 b = s.structureMap2 b ≫ j := by
  intro b
  induction b with
  | zero =>
    intro hb
    rw [BlowupSequence2.stage_map_zero, BlowupSequence2.stage_map_zero]
    exact hResidualZero
  | succ n ih =>
    intro hb
    have hn : n < L := hb
    have h1 := hIndexLe9 n hn
    rw [BlowupSequence2.stage_map_succ, BlowupSequence2.stage_map_succ, ← Category.assoc, h1,
      Category.assoc, ih hn.le, Category.assoc]

namespace IsSequencePushforward

theorem isSequencePushforward_of_flat_pullback {S X S' X' : Scheme.{u}}
    (j : S ⟶ X) (j' : S' ⟶ X') (g : X' ⟶ X) (p : S' ⟶ S)
    [IsClosedImmersion j] [IsClosedImmersion j'] [AlgebraicGeometry.Flat g]
    (hsq : IsPullback j' p g j)
    (s : BlowupSequence2 S) (t : BlowupSequence2 X) (s' : BlowupSequence2 S') (t' : BlowupSequence2 X')
    (hNoetherianSource : ∀ i : ℕ, i ≤ t.length → IsLocallyNoetherian (t.modelOver i))
    (hLocallyNoetherian : ∀ i : ℕ, i ≤ t'.length → IsLocallyNoetherian (t'.modelOver i))
    (hPushforward2 : IsSequencePushforward j s t)
    (hs' : IsSequencePullback p s' s)
    (ht' : IsSequencePullback g t' t) :
    IsSequencePushforward j' s' t' := by
  obtain ⟨hLengthBound3, σ, hSigmaSpec7, hSigma, hProjCompat, hProjStep, hProjFinal⟩ := hPushforward2
  obtain ⟨hLenEq, τ, hTauNonneg, hFNextWeight, hTauCompat⟩ := hs'
  obtain ⟨rhoLength, ρ, hRhoPos, hRhoStep, hRhoCompat⟩ := ht'
  have hA : ∀ i : ℕ, i ≤ s'.length → i ≤ s.length := fun i hi => by omega
  have hB : ∀ i : ℕ, i ≤ s'.length → i ≤ t'.length := fun i hi => by omega
  have CoordinateFamily := isPullback_projection g t' t t'.length ρ hRhoPos hRhoStep
  have Ps := isPullback_projection p s' s s'.length τ hTauNonneg hFNextWeight
  have hLeS := stageMaps_commute_of_comparison s t s.length j σ hSigma hProjCompat
  have hRhoFlat : ∀ i : ℕ, ∀ hi : i ≤ t'.length, AlgebraicGeometry.Flat (ρ i hi) := fun i hi =>
    flat_of_isPullback (CoordinateFamily i hi) inferInstance
  have hw : ∀ i : ℕ, ∀ hi : i ≤ s'.length,
      (τ i hi ≫ σ i (hA i hi)) ≫ t.structureMap2 i = (s'.structureMap2 i ≫ j') ≫ g := by
    intro i hi
    rw [Category.assoc, hLeS i (hA i hi), ← Category.assoc, (Ps i hi).w, Category.assoc,
      ← hsq.w, Category.assoc]
  obtain ⟨σ', hSizeEstimate3, hNormBound15⟩ :
      ∃ σ' : ∀ i : ℕ, i ≤ s'.length → (s'.modelOver i ⟶ t'.modelOver i),
        (∀ i : ℕ, ∀ hi : i ≤ s'.length,
          σ' i hi ≫ ρ i (hB i hi) = τ i hi ≫ σ i (hA i hi)) ∧
        (∀ i : ℕ, ∀ hi : i ≤ s'.length,
          σ' i hi ≫ t'.structureMap2 i = s'.structureMap2 i ≫ j') :=
    ⟨fun i hi => (CoordinateFamily i (hB i hi)).lift (τ i hi ≫ σ i (hA i hi)) (s'.structureMap2 i ≫ j') (hw i hi),
      fun i hi => (CoordinateFamily i (hB i hi)).lift_fst _ _ (hw i hi),
      fun i hi => (CoordinateFamily i (hB i hi)).lift_snd _ _ (hw i hi)⟩
  have hSquare : ∀ i : ℕ, ∀ hi : i ≤ s'.length,
      IsPullback (σ' i hi) (τ i hi) (ρ i (hB i hi)) (σ i (hA i hi)) := by
    intro i hi
    refine IsPullback.of_right ?_ (hSizeEstimate3 i hi) (CoordinateFamily i (hB i hi)).flip
    rw [hNormBound15 i hi, hLeS i (hA i hi)]
    exact ((Ps i hi).flip).paste_horiz hsq
  have hCoord8 : ∀ i : ℕ, ∀ hi : i ≤ s'.length, IsClosedImmersion (σ' i hi) := fun i hi =>
    isClosedImmersion_of_isPullback (hSquare i hi) (hSigmaSpec7 i (hA i hi))
  have hzero' : σ' 0 (Nat.zero_le _) ≫ t'.isoZero.hom = s'.isoZero.hom ≫ j' := by
    have h := hNormBound15 0 (Nat.zero_le _)
    rwa [BlowupSequence2.stage_map_zero, BlowupSequence2.stage_map_zero] at h
  have hStepBound13 : ∀ i : ℕ, ∀ hi : i < s'.length,
      σ' (i + 1) hi ≫ t'.stepMap2 i = s'.stepMap2 i ≫ σ' i hi.le := by
    intro i hi
    have hiLtLength3 : i < t'.length := by omega
    have his : i < s.length := by omega
    refine (CoordinateFamily i (hB i hi.le)).hom_ext ?_ ?_
    · simp only [Category.assoc]
      rw [← (hRhoStep i hiLtLength3).w, hSizeEstimate3 i hi.le, ← Category.assoc, hSizeEstimate3 (i + 1) hi,
        Category.assoc, hProjCompat i his, ← Category.assoc, (hFNextWeight i hi).w, Category.assoc]
    · simp only [Category.assoc]
      rw [← BlowupSequence2.stage_map_succ, hNormBound15 (i + 1) hi, hNormBound15 i hi.le,
        BlowupSequence2.stage_map_succ, Category.assoc]
  have hYInvariant : ∀ i : ℕ, ∀ hi : i < s'.length,
      t'.center i = pushforwardIdeal (σ' i hi.le) (s'.center i) := by
    intro i hi
    have hiLtLength3 : i < t'.length := by omega
    have his : i < s.length := by omega
    have := hSigmaSpec7 i (hA i hi.le)
    have : QuasiCompact (σ i (hA i hi.le)) := inferInstance
    have := hRhoFlat i (hB i hi.le)
    rw [hRhoCompat i hiLtLength3, hTauCompat i hi, hProjStep i his, ← map_eq_pushforwardIdeal, ← map_eq_pushforwardIdeal]
    exact comap_map_of_flat_pullback (hSquare i hi.le).flip (s.center i)
  have hKerEq : ∀ i : ℕ, ∀ hi : i < s'.length,
      (σ' (i + 1) hi).ker =
        strictTransformIdeal (t'.stepMap2 i) (t'.center i) (σ' i hi.le).ker := by
    intro i hi
    have hiLtLength3 : i < t'.length := by omega
    have his : i < s.length := by omega
    have hiLtLength : i < t.length := by omega
    have := hSigmaSpec7 i (hA i hi.le)
    have := hSigmaSpec7 (i + 1) (hA (i + 1) hi)
    have := hCoord8 i hi.le
    have := hCoord8 (i + 1) hi
    have := hRhoFlat i (hB i hi.le)
    have := hRhoFlat (i + 1) (hB (i + 1) hi)
    have : IsLocallyNoetherian (t.modelOver (i + 1)) := hNoetherianSource (i + 1) (by omega)
    have : IsLocallyNoetherian (t'.modelOver (i + 1)) := hLocallyNoetherian (i + 1) (by omega)
    rw [ker_eq_comap_of_flat_pullback (hSquare (i + 1) hi).flip,
      ker_eq_comap_of_flat_pullback (hSquare i hi.le).flip, hProjFinal i his, hRhoCompat i hiLtLength3]
    exact strictTransform_comap_flat (t.stepMap2 i)
      (ρ i (hB i hi.le)) (t'.stepMap2 i) (ρ (i + 1) (hB (i + 1) hi)) (hRhoStep i hiLtLength3)
      (t.center i) (σ i (hA i hi.le)).ker (t.step_center_spec i hiLtLength)
  have hlen : s'.length = t'.length := by omega
  exact And.intro hlen (Exists.intro σ' ⟨hCoord8, hzero', hStepBound13, hYInvariant, hKerEq⟩)

end IsSequencePushforward

end SchemeGeometry
