/- Reading edition
Shows pushforward along a closed immersion is the unit ideal exactly for the unit ideal,
transports structure along index equalities, and deduces that trimming unit centers
preserves sequence pushforward relations.
-/

import Mathlib
import R.AdditionalResults.B.BlowupUniversalPropertyBasics
import R.AdditionalResults.R.RemoveTrivialBlowupSteps
import R.AdditionalResults.B.BlowupTrimmingAndStrictTransformIso
import R.AdditionalResults.B.BlowupSequenceComparisonRelations
import R.AdditionalResults.S.SequenceTowerTransitionIdentities
import R.AdditionalResults.S.StrictTransformsAndExceptionalFactors
import R.AdditionalResults.C.ControlledBlowupSequences
import R.AdditionalResults.F.FunctorialResolutionByBlowupTowers

universe u

open CategoryTheory AlgebraicGeometry

noncomputable section

namespace SchemeGeometry

private theorem pushforward_top2 {S X : Scheme.{u}} (σ : S ⟶ X) :
    pushforwardIdeal σ (⊤ : S.IdealSheafData) = ⊤ := by
  have hemp : IsEmpty ↥(⊤ : S.IdealSheafData).subscheme := inferInstance
  have hqc : QuasiCompact ((⊤ : S.IdealSheafData).subschemeι ≫ σ) := by
    constructor
    intro U _ _
    convert isCompact_empty
    exact Set.eq_empty_of_isEmpty _
  rw [pushforwardIdeal_eq_ker, ← Scheme.IdealSheafData.support_eq_bot_iff]
  have hs := Scheme.Hom.support_ker ((⊤ : S.IdealSheafData).subschemeι ≫ σ)
  rw [Set.range_eq_empty, closure_empty] at hs
  refine SetLike.coe_injective ?_
  rw [hs]
  simp

private theorem pushforward_eq_top_iff {S X : Scheme.{u}} (σ : S ⟶ X) [IsClosedImmersion σ]
    (I : S.IdealSheafData) : pushforwardIdeal σ I = ⊤ ↔ I = ⊤ := by
  constructor
  · intro hI
    have h2 : (pushforwardIdeal σ I).comap σ = I := comap_scheme_image_ideal σ I
    rw [hI] at h2
    rw [← h2]
    simp
  · rintro rfl
    exact pushforward_top2 σ

private theorem eq_to_hom_comp_projection {Sc : Scheme.{u}} (t : BlowupSequence2 Sc) {a a' : ℕ} (ha : a = a') :
    eqToHom (congrArg t.modelOver ha) ≫ t.structureMap2 a' = t.structureMap2 a := by
  subst ha
  simp

private theorem transport_square_eqToHom {Sc A C : Scheme.{u}} (t : BlowupSequence2 Sc) {a b a' b' : ℕ}
    (ha : a = a') (hb : b = b') (hab : a ≤ b) (hab' : a' ≤ b')
    (g : C ⟶ t.modelOver b) (f : A ⟶ t.modelOver a) (u : C ⟶ A)
    (H : g ≫ t.dropUnit hab = u ≫ f) :
    (g ≫ eqToHom (congrArg t.modelOver hb)) ≫ t.dropUnit hab'
      = u ≫ (f ≫ eqToHom (congrArg t.modelOver ha)) := by
  subst ha
  subst hb
  simpa using H

private theorem isClosedImmersion_comp_eqToHom {Sc A : Scheme.{u}} (t : BlowupSequence2 Sc) {a a' : ℕ}
    (ha : a = a') (f : A ⟶ t.modelOver a) (hf : IsClosedImmersion f) :
    IsClosedImmersion (f ≫ eqToHom (congrArg t.modelOver ha)) := by
  subst ha
  simpa using hf

private theorem center_eq_pushforward_transport {Sc A : Scheme.{u}} (t : BlowupSequence2 Sc)
    (I : A.IdealSheafData) {a a' : ℕ} (ha : a = a') (f : A ⟶ t.modelOver a)
    (hf : t.center a = pushforwardIdeal f I) :
    t.center a' = pushforwardIdeal (f ≫ eqToHom (congrArg t.modelOver ha)) I := by
  subst ha
  simpa using hf

private theorem ker_strict_transform_transport {Sc A C : Scheme.{u}} (t : BlowupSequence2 Sc)
    {a b a' b' : ℕ} (ha : a = a') (hb : b = b') (hab : a ≤ b) (hab' : a' ≤ b')
    (g : C ⟶ t.modelOver b) (f : A ⟶ t.modelOver a)
    (H : g.ker = strictTransformIdeal (t.dropUnit hab) (t.center a) f.ker) :
    (g ≫ eqToHom (congrArg t.modelOver hb)).ker
      = strictTransformIdeal (t.dropUnit hab') (t.center a') (f ≫ eqToHom (congrArg t.modelOver ha)).ker := by
  subst ha
  subst hb
  simpa using H

theorem trim_unit_centers_pushforward {S X : Scheme.{u}} (j : S ⟶ X) [IsClosedImmersion j]
    (B : BlowupSequence2 S) (t : BlowupSequence2 X)
    (hN : ∀ i : ℕ, i ≤ t.length → IsLocallyNoetherian (t.modelOver i))
    (h : IsSequencePushforward j B t) :
    IsSequencePushforward j B.trimUnitCenters t.trimUnitCenters := by
  obtain ⟨hlen, σ, hci, h0, hsq, hInvariant3, hKer⟩ := h
  have trivialData2 : ∀ i : ℕ, i < B.length → (B.center i = ⊤ ↔ t.center i = ⊤) := by
    intro i hi
    have := hci i hi.le
    rw [hInvariant3 i hi]
    exact (pushforward_eq_top_iff (σ i hi.le) (B.center i)).symm
  have hSequenceDataEq : B.retainedIndex = t.retainedIndex :=
    BlowupSequence2.retainedIndex_eq_of_top_iff B t hlen trivialData2
  have hSequenceInvariantEq : B.trimmedLength = t.trimmedLength :=
    BlowupSequence2.trimmedLength_eq_of_top_iff B t hlen trivialData2
  have hSeqEq : ∀ i : ℕ, B.retainedIndex i = t.retainedIndex i := fun i => congrFun hSequenceDataEq i
  have hCompare2 : ∀ (a b : ℕ) (hab : a ≤ b) (hb : b ≤ B.length),
      σ b hb ≫ t.dropUnit hab = B.dropUnit hab ≫ σ a (le_trans hab hb) := by
    intro a b hab
    induction b, hab using Nat.le_induction with
    | base =>
        intro hb
        rw [t.transition_refl, B.transition_refl, Category.comp_id, Category.id_comp]
    | succ b hab ih =>
        intro hb
        have hbl : b < B.length := hb
        have e1 : t.stepMap2 b ≫ t.dropUnit hab = t.dropUnit (le_trans hab (Nat.le_succ b)) := by
          rw [BlowupSequence2.step_eq_transition]
          exact t.transition_comp hab (Nat.le_succ b)
        have e2 : B.stepMap2 b ≫ B.dropUnit hab = B.dropUnit (le_trans hab (Nat.le_succ b)) := by
          rw [BlowupSequence2.step_eq_transition]
          exact B.transition_comp hab (Nat.le_succ b)
        rw [← e1, ← Category.assoc, hsq b hbl, Category.assoc, ih hbl.le, ← Category.assoc, e2]
  have hInitialComp : ∀ (i : ℕ) (hi : i ≤ B.length),
      σ i hi ≫ t.structureMap2 i = B.structureMap2 i ≫ j := by
    intro i hi
    have hd := hCompare2 0 i (Nat.zero_le i) hi
    rw [BlowupSequence2.stage_map_eq_transition_comp_iso, BlowupSequence2.stage_map_eq_transition_comp_iso, ← Category.assoc (σ i hi), hd]
    simp only [Category.assoc, h0]
  have key : ∀ (a c : ℕ) (hac : a + 1 ≤ c), (∀ d : ℕ, a + 1 ≤ d → d < c → t.center d = ⊤) →
      ∀ (hc : c ≤ B.length) (ha : a < B.length),
      (σ c hc).ker
        = strictTransformIdeal (t.dropUnit (Nat.le_of_succ_le hac)) (t.center a) (σ a ha.le).ker := by
    intro a c hac
    induction c, hac using Nat.le_induction with
    | base =>
        intro _ hc ha
        have hk := hKer a ha
        rw [BlowupSequence2.step_eq_transition] at hk
        exact hk
    | succ c hac ih =>
        intro htop hc ha
        have hClosed4 : c < B.length := hc
        have hc' : c ≤ B.length := le_of_lt hClosed4
        have hIntermediate4 : ∀ d : ℕ, a + 1 ≤ d → d < c → t.center d = ⊤ :=
          fun d hSuccLe7 hdLt3 => htop d hSuccLe7 (Nat.lt_succ_of_lt hdLt3)
        have hCTop : t.center c = ⊤ := htop c hac (Nat.lt_succ_self c)
        have : IsLocallyNoetherian (t.modelOver c) := hN c (by omega)
        have : IsLocallyNoetherian (t.modelOver (c + 1)) := hN (c + 1) (by omega)
        have hInduction := ih hIntermediate4 hc' ha
        have hk := hKer c hClosed4
        rw [hCTop, strictTransformIdeal_top_center (t.stepMap2 c) ((σ c hClosed4.le).ker), hInduction] at hk
        have hiso : IsIso (t.stepMap2 c) := by
          have hB := t.step_center_spec c (by omega)
          rw [hCTop] at hB
          exact hB.isIso_of_top
        have hbl : isBlowup (t.dropUnit (Nat.le_of_succ_le hac)) (t.center a) := by
          have : IsIso (t.dropUnit hac) := t.is_iso_transition_of_centers_eq_top hac (by omega) hIntermediate4
          have hB : isBlowup (t.stepMap2 a) (t.center a) := t.step_center_spec a (by omega)
          have hcomp := hB.comp_iso (asIso (t.dropUnit hac))
          have heq2 : (asIso (t.dropUnit hac)).hom ≫ t.stepMap2 a
              = t.dropUnit (Nat.le_of_succ_le hac) := by
            rw [BlowupSequence2.step_eq_transition]
            exact t.transition_comp (Nat.le_succ a) hac
          rw [heq2] at hcomp
          exact hcomp
        have heq : t.stepMap2 c ≫ t.dropUnit (Nat.le_of_succ_le hac)
            = t.dropUnit (Nat.le_of_succ_le (le_trans hac (Nat.le_succ c))) := by
          rw [BlowupSequence2.step_eq_transition]
          exact t.transition_comp (Nat.le_of_succ_le hac) (Nat.le_succ c)
        rw [hk, ← strictTransformIdeal_precomp_iso (t.stepMap2 c) (t.dropUnit (Nat.le_of_succ_le hac))
          (t.center a) ((σ a ha.le).ker) hbl, heq]
  have h1 : ∀ (i : ℕ) (hi : i ≤ B.trimmedLength),
      IsClosedImmersion (σ (B.retainedIndex i) (B.retained_index_le_length hi) ≫
        eqToHom (congrArg t.modelOver (hSeqEq i))) := by
    intro i hi
    exact isClosedImmersion_comp_eqToHom t (hSeqEq i) _ (hci _ _)
  have h2 : (σ (B.retainedIndex 0) (B.retained_index_le_length (Nat.zero_le B.trimmedLength)) ≫
      eqToHom (congrArg t.modelOver (hSeqEq 0))) ≫ t.trimUnitCenters.isoZero.hom
      = B.trimUnitCenters.isoZero.hom ≫ j := by
    simp only [BlowupSequence2.trim_unit_centers_iso_zero, BlowupSequence2.trimmed_iso_zero_hom]
    rw [Category.assoc, eq_to_hom_comp_projection t (hSeqEq 0)]
    exact hInitialComp (B.retainedIndex 0) (B.retained_index_le_length (Nat.zero_le B.trimmedLength))
  have h3 : ∀ (i : ℕ) (hi : i < B.trimmedLength),
      (σ (B.retainedIndex (i + 1)) (B.retained_index_le_length hi) ≫
          eqToHom (congrArg t.modelOver (hSeqEq (i + 1)))) ≫ t.trimUnitCenters.stepMap2 i
        = B.trimUnitCenters.stepMap2 i ≫
          (σ (B.retainedIndex i) (B.retained_index_le_length (le_of_lt hi)) ≫
            eqToHom (congrArg t.modelOver (hSeqEq i))) := by
    intro i hi
    simp only [BlowupSequence2.trim_unit_centers_step]
    exact transport_square_eqToHom t (hSeqEq i) (hSeqEq (i + 1))
      (B.monotone_retained_index (Nat.le_succ i) : B.retainedIndex i ≤ B.retainedIndex (i + 1))
      (t.monotone_retained_index (Nat.le_succ i) : t.retainedIndex i ≤ t.retainedIndex (i + 1)) _ _ _
      (hCompare2 (B.retainedIndex i) (B.retainedIndex (i + 1))
        (B.monotone_retained_index (Nat.le_succ i) : B.retainedIndex i ≤ B.retainedIndex (i + 1))
        (B.retained_index_le_length hi))
  have h4 : ∀ (i : ℕ) (hi : i < B.trimmedLength),
      t.trimUnitCenters.center i = pushforwardIdeal (σ (B.retainedIndex i) (B.retained_index_le_length (le_of_lt hi)) ≫
        eqToHom (congrArg t.modelOver (hSeqEq i))) (B.trimUnitCenters.center i) := by
    intro i hi
    simp only [BlowupSequence2.trim_unit_centers_center]
    exact center_eq_pushforward_transport t (B.center (B.retainedIndex i)) (hSeqEq i) _
      (hInvariant3 (B.retainedIndex i) (B.retained_index_lt_length hi))
  have h5 : ∀ (i : ℕ) (hi : i < B.trimmedLength),
      (σ (B.retainedIndex (i + 1)) (B.retained_index_le_length hi) ≫
          eqToHom (congrArg t.modelOver (hSeqEq (i + 1)))).ker
        = strictTransformIdeal (t.trimUnitCenters.stepMap2 i) (t.trimUnitCenters.center i)
          (σ (B.retainedIndex i) (B.retained_index_le_length (le_of_lt hi)) ≫
            eqToHom (congrArg t.modelOver (hSeqEq i))).ker := by
    intro i hi
    have hRoots11 : ∀ d : ℕ, B.retainedIndex i + 1 ≤ d → d < B.retainedIndex (i + 1) → t.center d = ⊤ := by
      intro d hSuccLe7 hdLt3
      have hLtBound : d < B.length := lt_of_lt_of_le hdLt3 (B.retained_index_le_length hi)
      exact (trivialData2 d hLtBound).1 (B.center_eq_top_between_retained (Nat.lt_of_succ_le hSuccLe7) hdLt3)
    simp only [BlowupSequence2.trim_unit_centers_step, BlowupSequence2.trim_unit_centers_center]
    exact ker_strict_transform_transport t (hSeqEq i) (hSeqEq (i + 1))
      (B.monotone_retained_index (Nat.le_succ i))
      (t.monotone_retained_index (Nat.le_succ i)) _ _
      (key (B.retainedIndex i) (B.retainedIndex (i + 1)) (B.succ_retained_index_le i) hRoots11
        (B.retained_index_le_length hi) (B.retained_index_lt_length hi))
  exact ⟨hSequenceInvariantEq, fun i hi => σ (B.retainedIndex i) (B.retained_index_le_length hi) ≫
    eqToHom (congrArg t.modelOver (hSeqEq i)), h1, h2, h3, h4, h5⟩

end SchemeGeometry
