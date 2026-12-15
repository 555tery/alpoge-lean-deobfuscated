/- Reading edition
Shows that surjective refinement preserves nonemptiness of pulled-back ideal supports and
extends the given sequence compatibility condition to the composite morphism.
-/

import Mathlib
import R.AdditionalResults.B.BlowupSequenceComparisonRelations
import R.AdditionalResults.S.SequenceTowerTransitionIdentities
import R.AdditionalResults.B.BlowupSequenceBaseChangeProperties
import R.AdditionalResults.C.ControlledBlowupSequences
import R.AdditionalResults.B.BlowupSequenceIsoInvariance
import R.AdditionalResults.F.FunctorialResolutionByBlowupTowers

universe u

open CategoryTheory AlgebraicGeometry

namespace SchemeGeometry

private theorem mem_support_comap_iff {A B : Scheme.{u}} (f : A ⟶ B) (I : B.IdealSheafData)
    (x : ↥A) : x ∈ (I.comap f).support ↔ f.base x ∈ I.support := by
  rw [AlgebraicGeometry.Scheme.IdealSheafData.support_comap]
  exact Iff.rfl

private theorem support_nonempty_iff_surjective_refine {W V Y T : Scheme.{u}} (u : V ⟶ Y) (c : W ⟶ V)
    [AlgebraicGeometry.Surjective c] (g : T ⟶ Y) (I : T.IdealSheafData) :
    (∃ x, x ∈ (I.comap (Limits.pullback.snd (c ≫ u) g)).support) ↔
      (∃ x, x ∈ (I.comap (Limits.pullback.snd u g)).support) := by
  obtain ⟨q, hqLower, hTwoLe7⟩ :
      ∃ q : Limits.pullback (c ≫ u) g ⟶ Limits.pullback u g,
        q ≫ Limits.pullback.fst u g = Limits.pullback.fst (c ≫ u) g ≫ c ∧
          q ≫ Limits.pullback.snd u g = Limits.pullback.snd (c ≫ u) g :=
    ⟨Limits.pullback.lift (Limits.pullback.fst (c ≫ u) g ≫ c)
        (Limits.pullback.snd (c ≫ u) g)
        (by rw [Category.assoc]; exact Limits.pullback.condition),
      Limits.pullback.lift_fst _ _ _, Limits.pullback.lift_snd _ _ _⟩
  have hA : IsPullback (Limits.pullback.fst (c ≫ u) g) q c (Limits.pullback.fst u g) := by
    refine IsPullback.of_bot ?_ hqLower.symm (IsPullback.of_hasPullback u g)
    rw [hTwoLe7]
    exact IsPullback.of_hasPullback (c ≫ u) g
  have hqs : AlgebraicGeometry.Surjective q := by
    rw [← hA.isoPullback_hom_snd]
    infer_instance
  have hbase : ∀ x : ↥(Limits.pullback (c ≫ u) g),
      (Limits.pullback.snd (c ≫ u) g).base x =
        (Limits.pullback.snd u g).base (q.base x) := by
    intro x
    rw [← hTwoLe7]
    simp
  constructor
  · rintro ⟨x, hx⟩
    rw [mem_support_comap_iff] at hx
    refine ⟨q.base x, ?_⟩
    rw [mem_support_comap_iff, ← hbase x]
    exact hx
  · rintro ⟨y, hy⟩
    rw [mem_support_comap_iff] at hy
    obtain ⟨x, hx⟩ := hqs.surj y
    refine ⟨x, ?_⟩
    rw [mem_support_comap_iff, hbase x, hx]
    exact hy

namespace isPullbackAfterOmittingEmptyCenters

theorem comp_surjective_sequence_pullback {W V Y : Scheme.{u}} {u : V ⟶ Y} {c : W ⟶ V}
    [AlgebraicGeometry.Surjective c]
    {s : BlowupSequence2 Y} {s' : BlowupSequence2 V} {t : BlowupSequence2 W}
    (h : isPullbackAfterOmittingEmptyCenters u s' s) (hc : IsSequencePullback c t s') :
    isPullbackAfterOmittingEmptyCenters (c ≫ u) t s := by
  unfold SchemeGeometry.isPullbackAfterOmittingEmptyCenters at h ⊢
  unfold SchemeGeometry.IsSequencePullback at hc
  obtain ⟨r, e, hr1, hR5, hCube, hrFourth, hFst2, heComm, heFinal⟩ := h
  obtain ⟨hlen, σ, hZeroTerm, hStep17, hCenterAux3⟩ := hc
  have hle : ∀ i : ℕ, i ≤ t.length → i ≤ s'.length := by
    intro i hi
    omega
  have hsq : ∀ (i : ℕ) (hi : i ≤ t.length),
      IsPullback (σ i hi) (t.structureMap2 i) (s'.structureMap2 i) c :=
    isPullback_projection c t s' t.length σ hZeroTerm hStep17
  have hPaste : ∀ (i : ℕ) (hi : i ≤ t.length),
      IsPullback (t.structureMap2 i)
        (σ i hi ≫ (e i (hle i hi)).hom ≫ Limits.pullback.snd u (s.structureMap2 (r i)))
        (c ≫ u) (s.structureMap2 (r i)) := by
    intro i hi
    have hcomm : s'.structureMap2 i ≫ u =
        ((e i (hle i hi)).hom ≫ Limits.pullback.snd u (s.structureMap2 (r i))) ≫
          s.structureMap2 (r i) := by
      rw [← hFst2 i (hle i hi), Category.assoc, Category.assoc, Limits.pullback.condition]
    exact (hsq i hi).flip.paste_vert
      (IsPullback.of_iso_pullback ⟨hcomm⟩ (e i (hle i hi)) (hFst2 i (hle i hi)) rfl)
  have hIsoPullbackFst : ∀ (i : ℕ) (hi : i ≤ t.length),
      ((hPaste i hi).isoPullback).hom ≫
          Limits.pullback.fst (c ≫ u) (s.structureMap2 (r i)) = t.structureMap2 i :=
    fun i hi => (hPaste i hi).isoPullback_hom_fst
  have hIsoPullbackSnd : ∀ (i : ℕ) (hi : i ≤ t.length),
      ((hPaste i hi).isoPullback).hom ≫
          Limits.pullback.snd (c ≫ u) (s.structureMap2 (r i)) =
        σ i hi ≫ (e i (hle i hi)).hom ≫ Limits.pullback.snd u (s.structureMap2 (r i)) :=
    fun i hi => (hPaste i hi).isoPullback_hom_snd
  have hPostcomp : ∀ (i : ℕ) (hi : i ≤ t.length) {Z : Scheme.{u}} (k : s.modelOver (r i) ⟶ Z),
      ((hPaste i hi).isoPullback).hom ≫
          Limits.pullback.snd (c ≫ u) (s.structureMap2 (r i)) ≫ k =
        σ i hi ≫ (e i (hle i hi)).hom ≫
          Limits.pullback.snd u (s.structureMap2 (r i)) ≫ k := by
    intro i hi Z k
    rw [← Category.assoc, hIsoPullbackSnd, Category.assoc, Category.assoc]
  have hc1 : ∀ i < t.length, r i < s.length := by
    intro i hi
    exact hr1 i (by omega)
  have hcBound3 : ∀ (i j : ℕ), j ≤ t.length → i < j → r i < r j := by
    intro i j hj hij
    exact hR5 i j (by omega) hij
  have hc3 : r t.length = s.length := by
    rw [hlen]
    exact hCube
  have hcFour : ∀ i < s.length,
      (∃ x, x ∈ ((s.center i).comap
        (Limits.pullback.snd (c ≫ u) (s.structureMap2 i))).support) ↔
        ∃ j < t.length, r j = i := by
    intro i hi
    refine (support_nonempty_iff_surjective_refine u c (s.structureMap2 i) (s.center i)).trans ?_
    refine (hrFourth i hi).trans ?_
    constructor
    · rintro ⟨j, hj, hji⟩
      exact ⟨j, by omega, hji⟩
    · rintro ⟨j, hj, hji⟩
      exact ⟨j, by omega, hji⟩
  have hSixAux : ∀ (i : ℕ) (hi : i < t.length) (hrLe8 : r i ≤ r (i + 1)),
      t.stepMap2 i ≫ ((hPaste i (Nat.le_of_lt hi)).isoPullback).hom =
        ((hPaste (i + 1) hi).isoPullback).hom ≫ s.pullbackTransition (c ≫ u) hrLe8 := by
    intro i hi hrLe8
    apply Limits.pullback.hom_ext
    · simp only [Category.assoc, BlowupSequence2.base_change_transition_comp_fst, hIsoPullbackFst]
      rw [t.step_eq_transition]
      exact t.transition_comp_structure_map _
    · simp only [Category.assoc, BlowupSequence2.base_change_transition_comp_snd, hIsoPullbackSnd, hPostcomp]
      rw [← Category.assoc, ← (hStep17 i hi).w, Category.assoc,
        ← Category.assoc (s'.stepMap2 i), heComm i (by omega) hrLe8, Category.assoc,
        BlowupSequence2.base_change_transition_comp_snd]
  have hSeventhBound : ∀ (i : ℕ) (hi : i < t.length),
      t.center i = (s.center (r i)).comap
        (((hPaste i (Nat.le_of_lt hi)).isoPullback).hom ≫
          Limits.pullback.snd (c ≫ u) (s.structureMap2 (r i))) := by
    intro i hi
    rw [hCenterAux3 i hi, heFinal i (by omega), hIsoPullbackSnd,
      ← Scheme.IdealSheafData.comap_comp]
  exact ⟨r, fun i hi => (hPaste i hi).isoPullback, hc1, hcBound3, hc3, hcFour, hIsoPullbackFst, hSixAux, hSeventhBound⟩

end isPullbackAfterOmittingEmptyCenters

end SchemeGeometry
