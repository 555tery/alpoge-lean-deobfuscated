/- Reading edition
Shows that trimming preserves the structure maps at retained indices and retains every
nonunit center, then derives pullback compatibility for the trimmed source sequence.
-/

import Mathlib
import R.AdditionalResults.B.BlowupUniversalPropertyBasics
import R.AdditionalResults.R.RemoveTrivialBlowupSteps
import R.AdditionalResults.B.BlowupSequenceComparisonRelations
import R.AdditionalResults.S.SequenceTowerTransitionIdentities
import R.AdditionalResults.B.BlowupSequenceBaseChangeProperties
import R.AdditionalResults.C.ControlledBlowupSequences
import R.AdditionalResults.B.BlowupSequenceIsoInvariance
import R.AdditionalResults.F.FunctorialResolutionByBlowupTowers

universe u

open CategoryTheory AlgebraicGeometry

namespace SchemeGeometry

private theorem support_nonempty_iff_ne_top {A : Scheme.{u}} (I : A.IdealSheafData) :
    (∃ x, x ∈ I.support) ↔ I ≠ ⊤ := by
  constructor
  · rintro ⟨x, hx⟩ rfl
    rw [Scheme.IdealSheafData.support_top] at hx
    exact hx
  · intro hNonzero
    by_contra hc
    push Not at hc
    exact hNonzero ((Scheme.IdealSheafData.support_eq_bot_iff I).mp
      (SetLike.ext fun x => iff_of_false (hc x) (fun hmem => hmem)))

private theorem comap_iso_eq_top_iff {A B : Scheme.{u}} (e : A ≅ B) (J : B.IdealSheafData) :
    J.comap e.hom = ⊤ ↔ J = ⊤ := by
  constructor
  · intro hIndexJ
    have h1 : (J.comap e.hom).comap e.inv = J := by
      rw [← Scheme.IdealSheafData.comap_comp, e.inv_hom_id, Scheme.IdealSheafData.comap_id]
    rw [← h1, hIndexJ]
    simp
  · rintro rfl
    simp

namespace BlowupSequence2

variable {X : Scheme.{u}}

theorem trim_unit_centers_to_base (s : BlowupSequence2 X) (j : ℕ) :
    s.trimUnitCenters.structureMap2 j = s.structureMap2 (s.retainedIndex j) := by
  have h0 : s.trimUnitCenters.isoZero.hom = s.structureMap2 (s.retainedIndex 0) := s.trimmed_iso_zero_hom
  rw [stage_map_eq_transition_comp_iso, trim_unit_centers_transition, h0]
  exact s.transition_comp_structure_map (s.monotone_retained_index (Nat.zero_le j))

theorem exists_retained_index_of_ne_top (s : BlowupSequence2 X) {i : ℕ} (hi : i < s.length)
    (h : s.center i ≠ ⊤) :
    ∃ j, j < s.trimmedLength ∧ s.retainedIndex j = i := by
  have hex : ∃ n, i < s.retainedIndex n :=
    ⟨s.trimmedLength, by rw [s.retained_trimmed_length_eq_length]; exact hi⟩
  obtain ⟨n, hn1, hn2, hn3⟩ :
      ∃ n, i < s.retainedIndex n ∧ (∀ m, m < n → ¬ (i < s.retainedIndex m)) ∧ n ≤ s.trimmedLength :=
    ⟨Nat.find hex, Nat.find_spec hex, fun m hm => Nat.find_min hex hm,
      Nat.find_le (by rw [s.retained_trimmed_length_eq_length]; exact hi)⟩
  cases n with
  | zero => exact absurd (s.center_eq_top_before_first hn1) h
  | succ m =>
      have hmi : s.retainedIndex m ≤ i := not_lt.mp (hn2 m (Nat.lt_succ_self m))
      refine ⟨m, by omega, ?_⟩
      rcases eq_or_lt_of_le hmi with heq | hlt
      · exact heq
      · exact absurd (s.center_eq_top_between_retained hlt hn1) h

end BlowupSequence2

namespace IsSequencePullback

theorem trim_unit_centers {X' X : Scheme.{u}} {φ : X' ⟶ X}
    {t : BlowupSequence2 X'} {s : BlowupSequence2 X}
    (h : IsSequencePullback φ t s) :
    isPullbackAfterOmittingEmptyCenters φ t.trimUnitCenters s := by
  obtain ⟨hlen, σ, hZeroTerm, hStep17, hInvariant3⟩ := h
  have hStagePullback : ∀ (i : ℕ) (hi : i ≤ t.length),
      IsPullback (σ i hi) (t.structureMap2 i) (s.structureMap2 i) φ :=
    isPullback_projection φ t s t.length σ hZeroTerm hStep17
  have hIntervalPullback : ∀ (a b : ℕ) (hab : a ≤ b) (hb : b ≤ t.length),
      IsPullback (σ b hb) (t.dropUnit hab) (s.dropUnit hab) (σ a (hab.trans hb)) :=
    isPullback_transition t s t.length σ hStep17
  obtain ⟨e, he1, hESq⟩ :
      ∃ e : ∀ i : ℕ, i ≤ t.trimUnitCenters.length →
          (t.trimUnitCenters.modelOver i ≅ Limits.pullback φ (s.structureMap2 (t.retainedIndex i))),
        (∀ (i : ℕ) (hi : i ≤ t.trimUnitCenters.length),
            (e i hi).hom ≫ Limits.pullback.fst φ (s.structureMap2 (t.retainedIndex i))
              = t.structureMap2 (t.retainedIndex i)) ∧
        (∀ (i : ℕ) (hi : i ≤ t.trimUnitCenters.length),
            (e i hi).hom ≫ Limits.pullback.snd φ (s.structureMap2 (t.retainedIndex i))
              = σ (t.retainedIndex i)
                  (t.retained_index_le_length (show i ≤ t.trimmedLength from hi))) := by
    refine ⟨fun i hi => ((hStagePullback (t.retainedIndex i)
        (t.retained_index_le_length (show i ≤ t.trimmedLength from hi))).flip).isoPullback, ?_, ?_⟩
    · intro i hi
      exact ((hStagePullback (t.retainedIndex i)
        (t.retained_index_le_length (show i ≤ t.trimmedLength from hi))).flip).isoPullback_hom_fst
    · intro i hi
      exact ((hStagePullback (t.retainedIndex i)
        (t.retained_index_le_length (show i ≤ t.trimmedLength from hi))).flip).isoPullback_hom_snd
  refine ⟨t.retainedIndex, e, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro i hi
    have h1 := t.retained_index_lt_length hi
    omega
  · intro i j _ hij
    exact t.strict_mono_retained_index hij
  · exact t.retained_trimmed_length_eq_length.trans hlen
  · intro i hi
    have hi' : i < t.length := by omega
    have hcomap : ((s.center i).comap (Limits.pullback.snd φ (s.structureMap2 i))).comap
        (((hStagePullback i hi'.le).flip).isoPullback.hom) = t.center i := by
      rw [← Scheme.IdealSheafData.comap_comp,
        ((hStagePullback i hi'.le).flip).isoPullback_hom_snd]
      exact (hInvariant3 i hi').symm
    rw [support_nonempty_iff_ne_top]
    constructor
    · intro hNonzero
      refine t.exists_retained_index_of_ne_top hi' ?_
      intro htop
      exact hNonzero ((comap_iso_eq_top_iff _ _).mp (hcomap.trans htop))
    · rintro ⟨j, hj, rfl⟩
      intro htop
      refine t.retained_center_ne_top hj ?_
      rw [← hcomap, htop]
      simp
  · intro i hi
    rw [he1 i hi, t.trim_unit_centers_to_base]
  · intro i hi hr
    have hbIntegrable : t.retainedIndex (i + 1) ≤ t.length :=
      t.retained_index_le_length (show i + 1 ≤ t.trimmedLength from hi)
    apply Limits.pullback.hom_ext
    · rw [Category.assoc, Category.assoc, he1, s.base_change_transition_comp_fst, he1, t.trim_unit_centers_step i]
      exact t.transition_comp_structure_map (t.monotone_retained_index (Nat.le_succ i))
    · rw [Category.assoc, Category.assoc, hESq, s.base_change_transition_comp_snd, ← Category.assoc, hESq,
        t.trim_unit_centers_step i]
      exact (hIntervalPullback (t.retainedIndex i) (t.retainedIndex (i + 1))
        (t.monotone_retained_index (Nat.le_succ i)) hbIntegrable).w.symm
  · intro i hi
    rw [hESq i hi.le]
    exact hInvariant3 (t.retainedIndex i) (t.retained_index_lt_length hi)

end IsSequencePullback

end SchemeGeometry
