/- Reading edition
Proves that trimming unit centers is idempotent up to sequence isomorphism and preserves
sequence isomorphisms and pullbacks along surjective morphisms.
-/

import Mathlib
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

namespace BlowupSequence2

private theorem next_nonunit_or_end_le_of_unit_iff {X' X : Scheme.{u}} (t : BlowupSequence2 X')
    (s : BlowupSequence2 X) (hlen : t.length = s.length)
    (centerCompat4 : ∀ i : ℕ, i < s.length → (t.center i = ⊤ ↔ s.center i = ⊤)) (a : ℕ) :
    t.nextNonunitOrEnd a ≤ s.nextNonunitOrEnd a := by
  refine t.next_nonunit_or_end_min (s.le_next_nonunit_or_end a) ?_
  rcases s.next_center_ne_top_or_end a with hd | hd
  · by_cases hlt : s.nextNonunitOrEnd a < s.length
    · exact Or.inl fun hc => hd ((centerCompat4 _ hlt).mp hc)
    · exact Or.inr (by omega)
  · exact Or.inr (by omega)

theorem next_nonunit_or_end_eq_of_unit_iff {X' X : Scheme.{u}} (t : BlowupSequence2 X') (s : BlowupSequence2 X)
    (hlen : t.length = s.length)
    (centerCompat4 : ∀ i : ℕ, i < s.length → (t.center i = ⊤ ↔ s.center i = ⊤)) (a : ℕ) :
    t.nextNonunitOrEnd a = s.nextNonunitOrEnd a :=
  le_antisymm (next_nonunit_or_end_le_of_unit_iff t s hlen centerCompat4 a)
    (next_nonunit_or_end_le_of_unit_iff s t hlen.symm (fun i hi => (centerCompat4 i (by omega)).symm) a)

theorem retained_index_eq_of_unit_iff {X' X : Scheme.{u}} (t : BlowupSequence2 X') (s : BlowupSequence2 X)
    (hlen : t.length = s.length)
    (centerCompat4 : ∀ i : ℕ, i < s.length → (t.center i = ⊤ ↔ s.center i = ⊤)) (j : ℕ) :
    t.retainedIndex j = s.retainedIndex j := by
  induction j with
  | zero =>
      rw [retained_index_zero, retained_index_zero]
      exact next_nonunit_or_end_eq_of_unit_iff t s hlen centerCompat4 0
  | succ j ih =>
      rw [retained_index_succ, retained_index_succ, ih]
      exact next_nonunit_or_end_eq_of_unit_iff t s hlen centerCompat4 _

private theorem trimmed_length_le_of_unit_iff {X' X : Scheme.{u}} (t : BlowupSequence2 X')
    (s : BlowupSequence2 X) (hlen : t.length = s.length)
    (centerCompat4 : ∀ i : ℕ, i < s.length → (t.center i = ⊤ ↔ s.center i = ⊤)) :
    t.trimmedLength ≤ s.trimmedLength := by
  by_contra hc
  push Not at hc
  have h1 : t.retainedIndex s.trimmedLength < t.length := t.retained_index_lt_length hc
  have h2 : s.retainedIndex s.trimmedLength = s.length := s.retained_trimmed_length_eq_length
  have h3 := retained_index_eq_of_unit_iff t s hlen centerCompat4 s.trimmedLength
  omega

theorem trimmed_length_eq_of_unit_iff {X' X : Scheme.{u}} (t : BlowupSequence2 X') (s : BlowupSequence2 X)
    (hlen : t.length = s.length)
    (centerCompat4 : ∀ i : ℕ, i < s.length → (t.center i = ⊤ ↔ s.center i = ⊤)) :
    t.trimmedLength = s.trimmedLength :=
  le_antisymm (trimmed_length_le_of_unit_iff t s hlen centerCompat4)
    (trimmed_length_le_of_unit_iff s t hlen.symm (fun i hi => (centerCompat4 i (by omega)).symm))

private theorem drop_unit_eq_eq_to_hom {X : Scheme.{u}} (s : BlowupSequence2 X) {a b : ℕ} (h : a ≤ b)
    (h' : a = b) : s.dropUnit h = eqToHom (congrArg s.modelOver h'.symm) := by
  subst h'
  rw [s.transition_refl h, eqToHom_refl]

private theorem eq_to_hom_drop_unit_comm {X : Scheme.{u}} (s : BlowupSequence2 X) {a b a' b' : ℕ}
    (ha : a = a') (hb : b = b') (h : a ≤ b) (h' : a' ≤ b') :
    eqToHom (congrArg s.modelOver hb) ≫ s.dropUnit h' = s.dropUnit h ≫ eqToHom (congrArg s.modelOver ha) := by
  subst ha
  subst hb
  rw [eqToHom_refl, eqToHom_refl, Category.id_comp, Category.comp_id]

private theorem eq_to_hom_comp_projection {X : Scheme.{u}} (s : BlowupSequence2 X) {a b : ℕ} (h : a = b) :
    eqToHom (congrArg s.modelOver h) ≫ s.structureMap2 b = s.structureMap2 a := by
  subst h
  rw [eqToHom_refl, Category.id_comp]

private theorem center_comap_eq_to_hom {X : Scheme.{u}} (s : BlowupSequence2 X) {a b : ℕ} (h : a = b) :
    (s.center b).comap (eqToHom (congrArg s.modelOver h)) = s.center a := by
  subst h
  simp

theorem trim_iso_of_centers_ne_top {X : Scheme.{u}} (t : BlowupSequence2 X)
    (h : ∀ i : ℕ, i < t.length → t.center i ≠ ⊤) : t.trimUnitCenters.IsSequenceIso t := by
  have hnext : ∀ a : ℕ, t.nextNonunitOrEnd a = a := by
    intro a
    refine le_antisymm (t.next_nonunit_or_end_min le_rfl ?_) (t.le_next_nonunit_or_end a)
    by_cases ha : a < t.length
    · exact Or.inl (h a ha)
    · exact Or.inr (by omega)
  have hRetainedEq2 : ∀ j : ℕ, t.retainedIndex j = j := by
    intro j
    induction j with
    | zero => rw [t.retained_index_zero, hnext]
    | succ j ih => rw [t.retained_index_succ, hnext, ih]
  have hSequenceInvariantEq : t.trimUnitCenters.length = t.length := by
    have h2 := t.retained_trimmed_length_eq_length
    rw [hRetainedEq2] at h2
    exact h2
  have h1 : (eqToIso (congrArg t.modelOver (hRetainedEq2 0))).hom ≫ t.isoZero.hom = t.trimUnitCenters.isoZero.hom := by
    rw [t.trim_unit_centers_iso_zero, t.trimmed_iso_zero_hom, t.stage_map_eq_transition_comp_iso,
      t.drop_unit_eq_eq_to_hom _ (hRetainedEq2 0).symm]
    rfl
  have h2 : ∀ i : ℕ, i < t.trimUnitCenters.length →
      (eqToIso (congrArg t.modelOver (hRetainedEq2 (i + 1)))).hom ≫ t.stepMap2 i
        = t.trimUnitCenters.stepMap2 i ≫ (eqToIso (congrArg t.modelOver (hRetainedEq2 i))).hom := by
    intro i _
    rw [t.trim_unit_centers_step, t.step_eq_transition]
    exact t.eq_to_hom_drop_unit_comm (hRetainedEq2 i) (hRetainedEq2 (i + 1)) _ _
  have h3 : ∀ i : ℕ, i < t.trimUnitCenters.length →
      (t.center i).comap (eqToIso (congrArg t.modelOver (hRetainedEq2 i))).hom = t.trimUnitCenters.center i := by
    intro i _
    exact t.center_comap_eq_to_hom (hRetainedEq2 i)
  unfold BlowupSequence2.IsSequenceIso
  exact ⟨hSequenceInvariantEq, fun i _ => eqToIso (congrArg t.modelOver (hRetainedEq2 i)), h1, h2, h3⟩

theorem trim_unit_centers_idempotent {X : Scheme.{u}} (t : BlowupSequence2 X) :
    t.trimUnitCenters.trimUnitCenters.IsSequenceIso t.trimUnitCenters :=
  t.trimUnitCenters.trim_iso_of_centers_ne_top (fun _ hi => t.trim_unit_centers_center_ne_top hi)

end BlowupSequence2

private theorem is_pullback_transport_right {P Y X Z X' Z' : Scheme.{u}}
    {fst : P ⟶ X} {snd : P ⟶ Y} {f : X ⟶ Z} {g : Y ⟶ Z}
    (h : IsPullback fst snd f g) (hX : X = X') (hDataZ : Z = Z') {f' : X' ⟶ Z'}
    (hf : eqToHom hX ≫ f' = f ≫ eqToHom hDataZ) :
    IsPullback (fst ≫ eqToHom hX) snd f' (g ≫ eqToHom hDataZ) := by
  subst hX
  subst hDataZ
  simp only [eqToHom_refl, Category.comp_id, Category.id_comp] at hf ⊢
  rw [hf]
  exact h

private theorem center_comap_transport_target {X' X : Scheme.{u}} (t : BlowupSequence2 X')
    (s : BlowupSequence2 X) {a b : ℕ} (hab : a = b) (f : t.modelOver a ⟶ s.modelOver a)
    (hf : t.center a = (s.center a).comap f) :
    t.center a = (s.center b).comap (f ≫ eqToHom (congrArg s.modelOver hab)) := by
  subst hab
  simp only [eqToHom_refl, Category.comp_id]
  exact hf

theorem IsSequencePullback.trimUnitCenters {X' X : Scheme.{u}} {g : X' ⟶ X}
    [AlgebraicGeometry.Surjective g] {t : BlowupSequence2 X'} {s : BlowupSequence2 X}
    (h : IsSequencePullback g t s) :
    IsSequencePullback g t.trimUnitCenters s.trimUnitCenters := by
  have hiff : ∀ i : ℕ, i < s.length → (t.center i = ⊤ ↔ s.center i = ⊤) :=
    fun i hi => h.center_eq_top_iff_of_surjective i hi
  have hlen : t.length = s.length := h.length_eq2
  have hRetainedEq2 : ∀ j : ℕ, t.retainedIndex j = s.retainedIndex j := BlowupSequence2.retained_index_eq_of_unit_iff t s hlen hiff
  have hSequenceInvariantEq : t.trimmedLength = s.trimmedLength := BlowupSequence2.trimmed_length_eq_of_unit_iff t s hlen hiff
  unfold IsSequencePullback at h ⊢
  obtain ⟨-, σ, hResidualZero, hIndexLe9, centerCompat4⟩ := h
  have hInitialComp := isPullback_projection g t s t.length σ hResidualZero hIndexLe9
  have hCompare2 := isPullback_transition t s t.length σ hIndexLe9
  have h1 : (σ (t.retainedIndex 0) (t.retained_index_le_length (Nat.zero_le _)) ≫
        eqToHom (congrArg s.modelOver (hRetainedEq2 0))) ≫ s.trimUnitCenters.isoZero.hom
      = t.trimUnitCenters.isoZero.hom ≫ g := by
    rw [s.trim_unit_centers_iso_zero, t.trim_unit_centers_iso_zero, s.trimmed_iso_zero_hom, t.trimmed_iso_zero_hom,
      Category.assoc, BlowupSequence2.eq_to_hom_comp_projection s (hRetainedEq2 0)]
    exact (hInitialComp (t.retainedIndex 0) (t.retained_index_le_length (Nat.zero_le _))).w
  have h2 : ∀ j : ℕ, ∀ hj : j < t.trimUnitCenters.length,
      IsPullback
        (σ (t.retainedIndex (j + 1)) (t.retained_index_le_length hj) ≫
          eqToHom (congrArg s.modelOver (hRetainedEq2 (j + 1))))
        (t.trimUnitCenters.stepMap2 j) (s.trimUnitCenters.stepMap2 j)
        (σ (t.retainedIndex j) (t.retained_index_le_length (le_of_lt hj)) ≫
          eqToHom (congrArg s.modelOver (hRetainedEq2 j))) := by
    intro j hj
    rw [t.trim_unit_centers_step, s.trim_unit_centers_step]
    exact is_pullback_transport_right
      (hCompare2 (t.retainedIndex j) (t.retainedIndex (j + 1)) (t.monotone_retained_index (Nat.le_succ j))
        (t.retained_index_le_length hj))
      (congrArg s.modelOver (hRetainedEq2 (j + 1))) (congrArg s.modelOver (hRetainedEq2 j))
      (BlowupSequence2.eq_to_hom_drop_unit_comm s (hRetainedEq2 j) (hRetainedEq2 (j + 1))
        (t.monotone_retained_index (Nat.le_succ j)) (s.monotone_retained_index (Nat.le_succ j)))
  have h3 : ∀ j : ℕ, ∀ hj : j < t.trimUnitCenters.length,
      t.trimUnitCenters.center j = (s.trimUnitCenters.center j).comap
        (σ (t.retainedIndex j) (t.retained_index_le_length (le_of_lt hj)) ≫
          eqToHom (congrArg s.modelOver (hRetainedEq2 j))) := by
    intro j hj
    exact center_comap_transport_target t s (hRetainedEq2 j)
      (σ (t.retainedIndex j) (t.retained_index_le_length (le_of_lt hj)))
      (centerCompat4 (t.retainedIndex j) (t.retained_index_lt_length hj))
  exact ⟨hSequenceInvariantEq, fun j hj => σ (t.retainedIndex j) (t.retained_index_le_length hj) ≫
    eqToHom (congrArg s.modelOver (hRetainedEq2 j)), h1, h2, h3⟩

private theorem is_sequence_pullback_id_of_iso {X : Scheme.{u}} {B B' : BlowupSequence2 X}
    (h : B.IsSequenceIso B') : IsSequencePullback (𝟙 X) B B' := by
  unfold BlowupSequence2.IsSequenceIso at h
  unfold IsSequencePullback
  obtain ⟨hlen, e, hResidualZero, hIndexLe9, centerCompat4⟩ := h
  refine ⟨hlen, fun i hi => (e i hi).hom, ?_, ?_, ?_⟩
  · rw [Category.comp_id]
    exact hResidualZero
  · intro i hi
    exact IsPullback.of_horiz_isIso ⟨hIndexLe9 i hi⟩
  · intro i hi
    exact (centerCompat4 i hi).symm

theorem BlowupSequence2.IsSequenceIso.trimUnitCenters {X : Scheme.{u}} {t₁ t₂ : BlowupSequence2 X}
    (h : t₁.IsSequenceIso t₂) : t₁.trimUnitCenters.IsSequenceIso t₂.trimUnitCenters :=
  ((is_sequence_pullback_id_of_iso h).trimUnitCenters).unique2
    (is_sequence_pullback_id_of_iso (BlowupSequence2.sequenceIso_refl t₂.trimUnitCenters))

end SchemeGeometry
