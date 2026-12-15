/- Reading edition
Defines pullback compatibility allowing skipped centers with empty pulled back support and
proves that trimming both sequences yields the stronger pullback condition, which implies
the original condition.
-/

import Mathlib
import R.AdditionalResults.B.BlowupUniversalPropertyBasics
import R.AdditionalResults.B.BlowupExistenceByAffineGluing
import R.AdditionalResults.R.RemoveTrivialBlowupSteps
import R.AdditionalResults.S.SequenceTowerTransitionIdentities
import R.AdditionalResults.R.RetainedCentersInSequencePullbacks
import R.AdditionalResults.C.ControlledBlowupSequences
import R.AdditionalResults.B.BlowupSequenceIsoInvariance
import R.AdditionalResults.F.FunctorialResolutionByBlowupTowers

universe u

open CategoryTheory AlgebraicGeometry CategoryTheory.Limits Opposite

namespace SchemeGeometry

def IsReindexedSequencePullback {X X' : Scheme.{u}} (φ : X' ⟶ X) (s' : BlowupSequence2 X')
    (s : BlowupSequence2 X) : Prop :=
  ∃ (r : ℕ → ℕ) (e : ∀ i, i ≤ s'.length → (s'.modelOver i ≅ pullback φ (s.structureMap2 (r i)))),
    (∀ i < s'.length, r i < s.length) ∧
    (∀ i j : ℕ, j ≤ s'.length → i < j → r i < r j) ∧
    r s'.length = s.length ∧
    (∀ i < s.length, (¬ ∃ j < s'.length, r j = i) →
      ¬ ∃ x, x ∈ ((s.center i).comap (pullback.snd φ (s.structureMap2 i))).support) ∧
    (∀ (i : ℕ) (hi : i ≤ s'.length),
      (e i hi).hom ≫ pullback.fst φ (s.structureMap2 (r i)) = s'.structureMap2 i) ∧
    (∀ (i : ℕ) (hi : i < s'.length) (hr : r i ≤ r (i + 1)),
      s'.stepMap2 i ≫ (e i (Nat.le_of_lt hi)).hom =
        (e (i + 1) (Nat.succ_le_of_lt hi)).hom ≫ s.pullbackTransition φ hr) ∧
    (∀ (i : ℕ) (hi : i < s'.length),
      s'.center i =
        (s.center (r i)).comap
          ((e i (Nat.le_of_lt hi)).hom ≫ pullback.snd φ (s.structureMap2 (r i))))

private theorem ne_top_iff_support_nonempty {X : Scheme.{u}} (I : X.IdealSheafData) :
    I ≠ ⊤ ↔ ∃ x, x ∈ I.support := by
  have hiff : I.support = ⊥ ↔ I = ⊤ := by simp
  constructor
  · intro hNonzero
    by_contra hx
    refine hNonzero (hiff.mp (SetLike.ext fun y => ⟨fun hy => ?_, fun hy => (hy : False).elim⟩))
    exact absurd (⟨y, hy⟩ : ∃ x, x ∈ I.support) hx
  · rintro ⟨x, hx⟩ hI
    rw [hiff.mpr hI] at hx
    exact hx

private theorem comap_iso_ne_top {X Y : Scheme.{u}} (E : X ≅ Y) (J : Y.IdealSheafData)
    (h : J ≠ ⊤) : J.comap E.hom ≠ ⊤ := by
  intro hc
  apply h
  have hIndexJ : J = (J.comap E.hom).comap E.inv := by
    rw [← Scheme.IdealSheafData.comap_comp, E.inv_hom_id, Scheme.IdealSheafData.comap_id]
  rw [hIndexJ, hc, Scheme.IdealSheafData.comap_top]

private theorem comp_eq_of_right_eq {A B C : Scheme.{u}} (u : A ⟶ B) {f g : B ⟶ C} (hfg : f = g)
    {k : A ⟶ C} (hk : u ≫ g = k) : u ≫ f = k := by
  rw [hfg]
  exact hk

private theorem comp_assoc_of_comp_eq {A B C D : Scheme.{u}} {u : A ⟶ B} {v : B ⟶ C} {w : A ⟶ C}
    (h : u ≫ v = w) (k : C ⟶ D) : u ≫ v ≫ k = w ≫ k := by
  rw [← Category.assoc, h]

private theorem comap_congr_hom {A B : Scheme.{u}} {u v : A ⟶ B} (h : u = v) (I : B.IdealSheafData) :
    I.comap u = I.comap v := by
  rw [h]

private theorem comap_congr_ideal {A B : Scheme.{u}} (u : A ⟶ B) {I J : B.IdealSheafData}
    (h : I = J) : I.comap u = J.comap u := by
  rw [h]

private noncomputable def pullbackMapOfRightIso {X X' Z Z' : Scheme.{u}} (φ : X' ⟶ X) (f : Z ⟶ X) (g : Z' ⟶ X)
    (θ : Z ≅ Z') (hθ : θ.hom ≫ g = f) : pullback φ f ⟶ pullback φ g :=
  pullback.lift (pullback.fst φ f) (pullback.snd φ f ≫ θ.hom)
    (by rw [Category.assoc, hθ]; exact pullback.condition)

private theorem pullback_map_of_right_iso_fst {X X' Z Z' : Scheme.{u}} (φ : X' ⟶ X) (f : Z ⟶ X) (g : Z' ⟶ X)
    (θ : Z ≅ Z') (hθ : θ.hom ≫ g = f) :
    pullbackMapOfRightIso φ f g θ hθ ≫ pullback.fst φ g = pullback.fst φ f :=
  pullback.lift_fst _ _ _

private theorem pullback_map_of_right_iso_snd {X X' Z Z' : Scheme.{u}} (φ : X' ⟶ X) (f : Z ⟶ X) (g : Z' ⟶ X)
    (θ : Z ≅ Z') (hθ : θ.hom ≫ g = f) :
    pullbackMapOfRightIso φ f g θ hθ ≫ pullback.snd φ g = pullback.snd φ f ≫ θ.hom :=
  pullback.lift_snd _ _ _

private noncomputable def pullbackIsoOfRightIso {X X' Z Z' : Scheme.{u}} (φ : X' ⟶ X) (f : Z ⟶ X) (g : Z' ⟶ X)
    (θ : Z ≅ Z') (hθ : θ.hom ≫ g = f) : pullback φ f ≅ pullback φ g where
  hom := pullbackMapOfRightIso φ f g θ hθ
  inv := pullbackMapOfRightIso φ g f θ.symm (by rw [← hθ, Iso.symm_hom, Iso.inv_hom_id_assoc])
  hom_inv_id := by
    refine pullback.hom_ext ?_ ?_
    · rw [Category.assoc, pullback_map_of_right_iso_fst, pullback_map_of_right_iso_fst, Category.id_comp]
    · rw [Category.assoc, pullback_map_of_right_iso_snd, ← Category.assoc, pullback_map_of_right_iso_snd, Category.assoc, Iso.symm_hom,
        θ.hom_inv_id, Category.comp_id, Category.id_comp]
  inv_hom_id := by
    refine pullback.hom_ext ?_ ?_
    · rw [Category.assoc, pullback_map_of_right_iso_fst, pullback_map_of_right_iso_fst, Category.id_comp]
    · rw [Category.assoc, pullback_map_of_right_iso_snd, ← Category.assoc, pullback_map_of_right_iso_snd, Category.assoc, Iso.symm_hom,
        θ.inv_hom_id, Category.comp_id, Category.id_comp]

private theorem pullback_iso_of_right_iso_hom_fst {X X' Z Z' : Scheme.{u}} (φ : X' ⟶ X) (f : Z ⟶ X) (g : Z' ⟶ X)
    (θ : Z ≅ Z') (hθ : θ.hom ≫ g = f) :
    (pullbackIsoOfRightIso φ f g θ hθ).hom ≫ pullback.fst φ g = pullback.fst φ f :=
  pullback_map_of_right_iso_fst φ f g θ hθ

private theorem pullback_iso_of_right_iso_hom_snd {X X' Z Z' : Scheme.{u}} (φ : X' ⟶ X) (f : Z ⟶ X) (g : Z' ⟶ X)
    (θ : Z ≅ Z') (hθ : θ.hom ≫ g = f) :
    (pullbackIsoOfRightIso φ f g θ hθ).hom ≫ pullback.snd φ g = pullback.snd φ f ≫ θ.hom :=
  pullback_map_of_right_iso_snd φ f g θ hθ

private theorem exists_pullback_iso_of_right_iso {X X' A Z Z' : Scheme.{u}} (φ : X' ⟶ X) (f : Z ⟶ X) (g : Z' ⟶ X)
    (u : A ≅ pullback φ f) (θ : Z ≅ Z') (hθ : θ.hom ≫ g = f) :
    ∃ v : A ≅ pullback φ g,
      v.hom ≫ pullback.fst φ g = u.hom ≫ pullback.fst φ f ∧
      v.hom ≫ pullback.snd φ g = u.hom ≫ pullback.snd φ f ≫ θ.hom := by
  refine ⟨u ≪≫ pullbackIsoOfRightIso φ f g θ hθ, ?_, ?_⟩
  · rw [Iso.trans_hom, Category.assoc, pullback_iso_of_right_iso_hom_fst]
  · rw [Iso.trans_hom, Category.assoc, pullback_iso_of_right_iso_hom_snd]

private theorem pullback_ne_top_iff_of_right_iso {X X' Z Z' : Scheme.{u}} (φ : X' ⟶ X) (f : Z ⟶ X)
    (g : Z' ⟶ X) (θ : Z ≅ Z') (hθ : θ.hom ≫ g = f) (I : Z.IdealSheafData)
    (J : Z'.IdealSheafData) (hIJ : J.comap θ.hom = I) :
    (I.comap (pullback.snd φ f) ≠ ⊤) ↔ (J.comap (pullback.snd φ g) ≠ ⊤) := by
  have hAux : (J.comap (pullback.snd φ g)).comap (pullbackIsoOfRightIso φ f g θ hθ).hom
      = I.comap (pullback.snd φ f) := by
    rw [← Scheme.IdealSheafData.comap_comp, pullback_iso_of_right_iso_hom_snd, Scheme.IdealSheafData.comap_comp, hIJ]
  constructor
  · intro h hc
    apply h
    rw [← hAux, hc, Scheme.IdealSheafData.comap_top]
  · intro h
    rw [← hAux]
    exact comap_iso_ne_top (pullbackIsoOfRightIso φ f g θ hθ) _ h

private theorem retained_center_pullback_ne_top_iff {X X' : Scheme.{u}} (φ : X' ⟶ X) (s : BlowupSequence2 X)
    (i : ℕ) :
    ((s.center (s.retainedIndex i)).comap (pullback.snd φ (s.structureMap2 (s.retainedIndex i))) ≠ ⊤) ↔
      ((s.trimUnitCenters.center i).comap (pullback.snd φ (s.trimUnitCenters.structureMap2 i)) ≠ ⊤) :=
  pullback_ne_top_iff_of_right_iso φ (s.structureMap2 (s.retainedIndex i)) (s.trimUnitCenters.structureMap2 i) (Iso.refl _)
    ((Category.id_comp (s.trimUnitCenters.structureMap2 i)).trans (s.trim_unit_centers_structure_map i))
    (s.center (s.retainedIndex i)) (s.trimUnitCenters.center i) (Scheme.IdealSheafData.comap_id _)

private theorem model_eq_iso_comp_to_base {X : Scheme.{u}} (s : BlowupSequence2 X) {a b : ℕ} (hab : a = b) :
    (eqToIso (congrArg s.modelOver hab)).hom ≫ s.structureMap2 b = s.structureMap2 a := by
  subst hab
  simp

private theorem center_comap_model_eq_iso {X : Scheme.{u}} (s : BlowupSequence2 X) {a b : ℕ} (hab : a = b) :
    (s.center b).comap (eqToIso (congrArg s.modelOver hab)).hom = s.center a := by
  subst hab
  simp

private theorem transition_comp_model_eq_iso {X : Scheme.{u}} (s : BlowupSequence2 X) {p q p' q' : ℕ}
    (hp : p = p') (hq : q = q') (hpq : p ≤ q) (hpq' : p' ≤ q') :
    s.dropUnit hpq ≫ (eqToIso (congrArg s.modelOver hp)).hom
      = (eqToIso (congrArg s.modelOver hq)).hom ≫ s.dropUnit hpq' := by
  subst hp
  subst hq
  simp

private theorem center_pullback_ne_top_of_index_eq {X X' : Scheme.{u}} (φ : X' ⟶ X) (s : BlowupSequence2 X)
    {a b : ℕ} (hab : a = b)
    (h : (s.center b).comap (pullback.snd φ (s.structureMap2 b)) ≠ ⊤) :
    (s.center a).comap (pullback.snd φ (s.structureMap2 a)) ≠ ⊤ := by
  subst hab
  exact h

private theorem pullback_transition_refl2 {X X' : Scheme.{u}} (s : BlowupSequence2 X) (φ : X' ⟶ X) {i : ℕ}
    (h : i ≤ i) : s.pullbackTransition φ h = 𝟙 (pullback φ (s.structureMap2 i)) := by
  refine pullback.hom_ext ?_ ?_
  · rw [s.base_change_transition_comp_fst, Category.id_comp]
  · rw [s.base_change_transition_comp_snd, s.transition_refl, Category.comp_id, Category.id_comp]

private theorem pullback_transition_comp {X X' : Scheme.{u}} (s : BlowupSequence2 X) (φ : X' ⟶ X)
    {a b c : ℕ} (hab : a ≤ b) (hbc : b ≤ c) :
    s.pullbackTransition φ hbc ≫ s.pullbackTransition φ hab = s.pullbackTransition φ (hab.trans hbc) := by
  refine pullback.hom_ext ?_ ?_
  · rw [Category.assoc, s.base_change_transition_comp_fst, s.base_change_transition_comp_fst, s.base_change_transition_comp_fst]
  · rw [Category.assoc, s.base_change_transition_comp_snd, ← Category.assoc, s.base_change_transition_comp_snd, Category.assoc,
      s.transition_comp, s.base_change_transition_comp_snd]

private theorem pullback_transition_comp_assoc2 {X X' : Scheme.{u}} (s : BlowupSequence2 X) (φ : X' ⟶ X)
    {a b c : ℕ} (hab : a ≤ b) (hbc : b ≤ c) {W : Scheme.{u}}
    (k : pullback φ (s.structureMap2 a) ⟶ W) :
    s.pullbackTransition φ hbc ≫ s.pullbackTransition φ hab ≫ k
      = s.pullbackTransition φ (hab.trans hbc) ≫ k := by
  rw [← Category.assoc, pullback_transition_comp]

private theorem pullback_transition_snd_assoc2 {X X' : Scheme.{u}} (s : BlowupSequence2 X) (φ : X' ⟶ X)
    {i i' : ℕ} (h : i ≤ i') {W : Scheme.{u}} (k : s.modelOver i ⟶ W) :
    s.pullbackTransition φ h ≫ pullback.snd φ (s.structureMap2 i) ≫ k
      = pullback.snd φ (s.structureMap2 i') ≫ s.dropUnit h ≫ k := by
  rw [← Category.assoc, s.base_change_transition_comp_snd, Category.assoc]

namespace IsReindexedSequencePullback

theorem trim_unit_centers {X X' : Scheme.{u}} {φ : X' ⟶ X} {s' : BlowupSequence2 X'}
    {s : BlowupSequence2 X} (h : IsReindexedSequencePullback φ s' s) :
    isPullbackAfterOmittingEmptyCenters φ s'.trimUnitCenters s.trimUnitCenters := by
  obtain ⟨r, e, h1, h2, h3, h4, h5, hComm19, h7⟩ := h
  have hle : ∀ j : ℕ, j ≤ s'.trimmedLength → s'.retainedIndex j ≤ s'.length := fun j hj =>
    s'.retained_index_le_length hj
  have hReindexMono : ∀ i i' : ℕ, i ≤ i' → i' ≤ s'.length → r i ≤ r i' := by
    intro i i' hii hi'
    rcases eq_or_lt_of_le hii with rfl | hlt
    · exact le_rfl
    · exact le_of_lt (h2 i i' hi' hlt)
  have hCompare2 : ∀ (i i' : ℕ) (hii' : i ≤ i') (hi' : i' ≤ s'.length) {W : Scheme.{u}}
      (k : pullback φ (s.structureMap2 (r i)) ⟶ W),
      s'.dropUnit hii' ≫ (e i (hii'.trans hi')).hom ≫ k
        = (e i' hi').hom ≫ s.pullbackTransition φ (hReindexMono i i' hii' hi') ≫ k := by
    intro i i' hii'
    induction i', hii' using Nat.le_induction with
    | base =>
      intro hi W k
      rw [s'.transition_refl, Category.id_comp, pullback_transition_refl2, Category.id_comp]
    | succ m hm ih =>
      intro hi W k
      have hm' : m ≤ s'.length := le_trans (Nat.le_succ m) hi
      have hMLt : m < s'.length := lt_of_lt_of_le (Nat.lt_succ_self m) hi
      have hReindexLeSucc : r m ≤ r (m + 1) := hReindexMono m (m + 1) (Nat.le_succ m) hi
      have hIndexLe9 : s'.stepMap2 m ≫ (e m hm').hom
          = (e (m + 1) hi).hom ≫ s.pullbackTransition φ hReindexLeSucc := hComm19 m hMLt hReindexLeSucc
      have hDecomp : s'.dropUnit (hm.trans (Nat.le_succ m)) = s'.stepMap2 m ≫ s'.dropUnit hm := by
        rw [s'.step_eq_transition]
        exact (s'.transition_comp hm (Nat.le_succ m)).symm
      rw [hDecomp, Category.assoc, ih hm' k, ← Category.assoc, hIndexLe9, Category.assoc,
        pullback_transition_comp_assoc2]
  have key : ∀ j : ℕ, ∃ k : ℕ, j ≤ s'.trimmedLength → s.retainedIndex k = r (s'.retainedIndex j) := by
    intro j
    rcases lt_trichotomy j s'.trimmedLength with hj | hj | hj
    · have ha : s'.retainedIndex j < s'.length := s'.retained_index_lt_length hj
      have hc : s'.center (s'.retainedIndex j) ≠ ⊤ := s'.retained_center_ne_top hj
      have hcBound3 : s.center (r (s'.retainedIndex j)) ≠ ⊤ := by
        intro hcc
        apply hc
        rw [h7 (s'.retainedIndex j) ha, hcc, Scheme.IdealSheafData.comap_top]
      obtain ⟨k, _, hRetained⟩ := s.exists_retained_index_of_ne_top (h1 _ ha) hcBound3
      exact ⟨k, fun _ => hRetained⟩
    · refine ⟨s.trimmedLength, fun _ => ?_⟩
      rw [s.retained_trimmed_length_eq_length, hj, s'.retained_trimmed_length_eq_length, h3]
    · exact ⟨0, fun hle' => absurd hle' (not_le.mpr hj)⟩
  choose μ hμ using key
  have hθ : ∀ (j : ℕ) (hj : j ≤ s'.trimmedLength),
      (eqToIso (congrArg s.modelOver (hμ j hj).symm)).hom ≫ s.trimUnitCenters.structureMap2 (μ j)
        = s.structureMap2 (r (s'.retainedIndex j)) := by
    intro j hj
    exact comp_eq_of_right_eq ((eqToIso (congrArg s.modelOver (hμ j hj).symm)).hom)
      (s.trim_unit_centers_structure_map (μ j)) (model_eq_iso_comp_to_base s (hμ j hj).symm)
  have hExistsE : ∀ (j : ℕ) (hj : j ≤ s'.trimmedLength),
      ∃ v : s'.trimUnitCenters.modelOver j ≅ pullback φ (s.trimUnitCenters.structureMap2 (μ j)),
        v.hom ≫ pullback.fst φ (s.trimUnitCenters.structureMap2 (μ j))
            = (e (s'.retainedIndex j) (hle j hj)).hom ≫
                pullback.fst φ (s.structureMap2 (r (s'.retainedIndex j))) ∧
        v.hom ≫ pullback.snd φ (s.trimUnitCenters.structureMap2 (μ j))
            = (e (s'.retainedIndex j) (hle j hj)).hom ≫
                pullback.snd φ (s.structureMap2 (r (s'.retainedIndex j))) ≫
                  (eqToIso (congrArg s.modelOver (hμ j hj).symm)).hom := by
    intro j hj
    exact exists_pullback_iso_of_right_iso φ (s.structureMap2 (r (s'.retainedIndex j))) (s.trimUnitCenters.structureMap2 (μ j))
      (e (s'.retainedIndex j) (hle j hj)) (eqToIso (congrArg s.modelOver (hμ j hj).symm)) (hθ j hj)
  choose E hStageComp hStageIso using hExistsE
  have hIsoCompFst : ∀ (j : ℕ) (hj : j ≤ s'.trimmedLength),
      (E j hj).hom ≫ pullback.fst φ (s.trimUnitCenters.structureMap2 (μ j)) = s'.trimUnitCenters.structureMap2 j := by
    intro j hj
    exact ((hStageComp j hj).trans (h5 (s'.retainedIndex j) (hle j hj))).trans
      (s'.trim_unit_centers_structure_map j).symm
  unfold isPullbackAfterOmittingEmptyCenters
  refine ⟨μ, E, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro j hj
    have hh := hμ j (le_of_lt hj)
    have hlt : s.retainedIndex (μ j) < s.retainedIndex s.trimmedLength := by
      rw [hh, s.retained_trimmed_length_eq_length]
      exact h1 (s'.retainedIndex j) (s'.retained_index_lt_length hj)
    exact s.strict_mono_retained_index.lt_iff_lt.mp hlt
  · intro j k hk hjk
    have hj1 : j ≤ s'.trimmedLength := le_of_lt (lt_of_lt_of_le hjk hk)
    have hlt : s.retainedIndex (μ j) < s.retainedIndex (μ k) := by
      rw [hμ j hj1, hμ k hk]
      exact h2 (s'.retainedIndex j) (s'.retainedIndex k) (hle k hk) (s'.strict_mono_retained_index hjk)
    exact s.strict_mono_retained_index.lt_iff_lt.mp hlt
  · have hh : s.retainedIndex (μ s'.trimmedLength) = s.retainedIndex s.trimmedLength := by
      rw [hμ s'.trimmedLength le_rfl, s'.retained_trimmed_length_eq_length, h3, s.retained_trimmed_length_eq_length]
    exact s.strict_mono_retained_index.injective hh
  · intro i hi
    have hi' : i < s.trimmedLength := hi
    have hiBound : s.retainedIndex i < s.length := s.retained_index_lt_length hi'
    constructor
    · intro hx
      have hNonzero : (s.center (s.retainedIndex i)).comap
          (pullback.snd φ (s.structureMap2 (s.retainedIndex i))) ≠ ⊤ :=
        (retained_center_pullback_ne_top_iff φ s i).mpr ((ne_top_iff_support_nonempty _).mpr hx)
      obtain ⟨hInvJNonneg, hj0, hRj⟩ : ∃ j < s'.length, r j = s.retainedIndex i := by
        by_contra hcon
        exact h4 (s.retainedIndex i) hiBound hcon ((ne_top_iff_support_nonempty _).mp hNonzero)
      have hK : (s.center (r hInvJNonneg)).comap (pullback.snd φ (s.structureMap2 (r hInvJNonneg))) ≠ ⊤ :=
        center_pullback_ne_top_of_index_eq φ s hRj hNonzero
      have hInvariant3 : s'.center hInvJNonneg ≠ ⊤ := by
        rw [h7 hInvJNonneg hj0, Scheme.IdealSheafData.comap_comp]
        exact comap_iso_ne_top (e hInvJNonneg (le_of_lt hj0)) _ hK
      obtain ⟨k, hkBound5, hRetained⟩ := s'.exists_retained_index_of_ne_top hj0 hInvariant3
      refine ⟨k, hkBound5, ?_⟩
      apply s.strict_mono_retained_index.injective
      rw [hμ k (le_of_lt hkBound5), hRetained]
      exact hRj
    · rintro ⟨j, hj, rfl⟩
      refine (ne_top_iff_support_nonempty _).mp ((retained_center_pullback_ne_top_iff φ s (μ j)).mp ?_)
      refine center_pullback_ne_top_of_index_eq φ s (hμ j (le_of_lt hj)) ?_
      intro hcc
      refine s'.retained_center_ne_top hj ?_
      rw [h7 (s'.retainedIndex j) (s'.retained_index_lt_length hj), Scheme.IdealSheafData.comap_comp, hcc,
        Scheme.IdealSheafData.comap_top]
  · exact fun i hi => hIsoCompFst i hi
  · intro j hj hr
    have hj1 : j ≤ s'.trimmedLength := le_of_lt hj
    have hj2 : j + 1 ≤ s'.trimmedLength := hj
    have hSuccIndexLeLength : s'.retainedIndex (j + 1) ≤ s'.length := hle (j + 1) hj2
    have hIndexLe9 : s'.retainedIndex j ≤ s'.retainedIndex (j + 1) := le_of_lt (s'.retained_index_lt_succ j)
    have hrSq : r (s'.retainedIndex j) ≤ r (s'.retainedIndex (j + 1)) :=
      hReindexMono (s'.retainedIndex j) (s'.retainedIndex (j + 1)) hIndexLe9 hSuccIndexLeLength
    refine pullback.hom_ext ?_ ?_
    · have hL : (s'.trimUnitCenters.stepMap2 j ≫ (E j hj1).hom)
          ≫ pullback.fst φ (s.trimUnitCenters.structureMap2 (μ j)) = s'.trimUnitCenters.structureMap2 (j + 1) := by
        rw [Category.assoc, hIsoCompFst j hj1]
        exact (s'.trimUnitCenters.stage_map_succ j).symm
      have hR : ((E (j + 1) hj2).hom ≫ s.trimUnitCenters.pullbackTransition φ hr)
          ≫ pullback.fst φ (s.trimUnitCenters.structureMap2 (μ j)) = s'.trimUnitCenters.structureMap2 (j + 1) := by
        rw [Category.assoc, BlowupSequence2.base_change_transition_comp_fst, hIsoCompFst (j + 1) hj2]
      exact hL.trans hR.symm
    · have hL := (Category.assoc (s'.trimUnitCenters.stepMap2 j) (E j hj1).hom
            (pullback.snd φ (s.trimUnitCenters.structureMap2 (μ j)))).trans
          (((whisker_eq (s'.trimUnitCenters.stepMap2 j) (hStageIso j hj1)).trans
              (eq_whisker (s'.trim_unit_centers_step j) _)).trans
            ((hCompare2 (s'.retainedIndex j) (s'.retainedIndex (j + 1)) hIndexLe9 hSuccIndexLeLength _).trans
              ((whisker_eq _ (pullback_transition_snd_assoc2 s φ hrSq _)).trans
                (whisker_eq _ (whisker_eq _
                  (transition_comp_model_eq_iso s (hμ j hj1).symm (hμ (j + 1) hj2).symm hrSq
                    (s.monotone_retained_index hr)))))))
      have hR := (Category.assoc (E (j + 1) hj2).hom (s.trimUnitCenters.pullbackTransition φ hr)
            (pullback.snd φ (s.trimUnitCenters.structureMap2 (μ j)))).trans
          ((whisker_eq (E (j + 1) hj2).hom
              (BlowupSequence2.base_change_transition_comp_snd s.trimUnitCenters φ hr)).trans
            ((comp_assoc_of_comp_eq (hStageIso (j + 1) hj2) (s.trimUnitCenters.dropUnit hr)).trans
              ((Category.assoc _ _ _).trans
                ((whisker_eq _ (Category.assoc _ _ _)).trans
                  (whisker_eq _ (whisker_eq _
                    (whisker_eq _ (s.trim_unit_centers_transition hr))))))))
      exact hL.trans hR.symm
  · intro j hj
    have hj1 : j ≤ s'.trimmedLength := le_of_lt hj
    have haj : s'.retainedIndex j < s'.length := s'.retained_index_lt_length hj
    refine Eq.trans ?_ (comap_congr_hom (hStageIso j hj1) (s.center (s.retainedIndex (μ j)))).symm
    have hA := (center_comap_model_eq_iso s (hμ j hj1).symm).symm
    have hB := comap_congr_ideal (pullback.snd φ (s.structureMap2 (r (s'.retainedIndex j)))) hA
    have hC := comap_congr_ideal (e (s'.retainedIndex j) (hle j hj1)).hom hB
    have hD : (s.center (r (s'.retainedIndex j))).comap
          ((e (s'.retainedIndex j) (hle j hj1)).hom ≫
            pullback.snd φ (s.structureMap2 (r (s'.retainedIndex j))))
        = ((s.center (r (s'.retainedIndex j))).comap
            (pullback.snd φ (s.structureMap2 (r (s'.retainedIndex j))))).comap
              (e (s'.retainedIndex j) (hle j hj1)).hom := by
      simp [Scheme.IdealSheafData.comap_comp]
    have hTwoLeE : (s.center (s.retainedIndex (μ j))).comap
          ((e (s'.retainedIndex j) (hle j hj1)).hom ≫
            pullback.snd φ (s.structureMap2 (r (s'.retainedIndex j))) ≫
              (eqToIso (congrArg s.modelOver (hμ j hj1).symm)).hom)
        = ((s.center (s.retainedIndex (μ j))).comap
            (pullback.snd φ (s.structureMap2 (r (s'.retainedIndex j))) ≫
              (eqToIso (congrArg s.modelOver (hμ j hj1).symm)).hom)).comap
                (e (s'.retainedIndex j) (hle j hj1)).hom := by
      simp [Scheme.IdealSheafData.comap_comp]
    have hNormSq : ((s.center (s.retainedIndex (μ j))).comap
          (pullback.snd φ (s.structureMap2 (r (s'.retainedIndex j))) ≫
            (eqToIso (congrArg s.modelOver (hμ j hj1).symm)).hom)).comap
              (e (s'.retainedIndex j) (hle j hj1)).hom
        = (((s.center (s.retainedIndex (μ j))).comap
            (eqToIso (congrArg s.modelOver (hμ j hj1).symm)).hom).comap
              (pullback.snd φ (s.structureMap2 (r (s'.retainedIndex j))))).comap
                (e (s'.retainedIndex j) (hle j hj1)).hom := by
      simp [Scheme.IdealSheafData.comap_comp]
    exact (((h7 (s'.retainedIndex j) haj).trans hD).trans hC).trans (hTwoLeE.trans hNormSq).symm

end IsReindexedSequencePullback

namespace isPullbackAfterOmittingEmptyCenters

theorem to_reindexed_sequence_pullback {X X' : Scheme.{u}} {φ : X' ⟶ X} {s' : BlowupSequence2 X'}
    {s : BlowupSequence2 X} (h : isPullbackAfterOmittingEmptyCenters φ s' s) :
    IsReindexedSequencePullback φ s' s := by
  unfold isPullbackAfterOmittingEmptyCenters at h
  obtain ⟨r, e, h1, h2, h3, h4, h5, hComm19, h7⟩ := h
  unfold IsReindexedSequencePullback
  refine ⟨r, e, h1, h2, h3, ?_, h5, hComm19, h7⟩
  intro i hi hno hex
  exact hno ((h4 i hi).mp hex)

end isPullbackAfterOmittingEmptyCenters

end SchemeGeometry
