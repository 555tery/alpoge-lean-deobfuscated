/- Reading edition
Constructs reindexed pullbacks for single blowups and empty sequences, then extends
pullback data across appended blowups whose projected centers the base morphism avoids.
-/

import Mathlib
import R.AdditionalResults.B.BlowupUniversalPropertyBasics
import R.AdditionalResults.B.BlowupExistenceByAffineGluing
import R.AdditionalResults.S.SequenceTowerTransitionIdentities
import R.AdditionalResults.A.AppendingReindexedSequencePullbacks
import R.AdditionalResults.E.ExplicitBlowupSequenceConversions
import R.AdditionalResults.C.ConcatenationOfBlowupSequences
import R.AdditionalResults.C.ControlledBlowupSequences
import R.AdditionalResults.F.FunctorialResolutionByBlowupTowers

universe u

open CategoryTheory AlgebraicGeometry CategoryTheory.Limits

noncomputable section

namespace SchemeGeometry

namespace ReindexedPullbackData

private theorem comp_base_apply2 {A B C : Scheme.{u}} (f : A ⟶ B) (g : B ⟶ C) (x : ↥A) :
    (f ≫ g).base x = g.base (f.base x) := by
  simp

private theorem eqToHom_base_trans {A B C : Scheme.{u}} (h : A = B) (h' : B = C)
    (x : ↥A) : (eqToHom h').base ((eqToHom h).base x) = (eqToHom (h.trans h')).base x := by
  subst h
  subst h'
  simp

private theorem eqToHom_base_self {A : Scheme.{u}} (h : A = A) (x : ↥A) :
    (eqToHom h).base x = x := by
  simp

private theorem iso_inv_base_hom_base {A B : Scheme.{u}} (e : A ≅ B) (x : ↥A) :
    e.inv.base (e.hom.base x) = x := by
  simp

private theorem eqToHom_mem_center_support {X : Scheme.{u}} (d : BlowupSequenceData X) {a b : ℕ}
    (hab : a = b) (h : d.obj a = d.obj b) (z : ↥(d.obj a))
    (hz : z ∈ (d.center a).support) : (eqToHom h).base z ∈ (d.center b).support := by
  subst hab
  simpa using hz

private theorem proj_base_eqToHom {X : Scheme.{u}} (d : BlowupSequenceData X) {a b : ℕ}
    (hab : a = b) (h : d.obj a = d.obj b) (z : ↥(d.obj a)) :
    (d.proj b).base ((eqToHom h).base z) = (d.proj a).base z := by
  subst hab
  simp

section PullbackLemmas

private def singleStepMap {X Y : Scheme.{u}} (g : Y ⟶ X) (t : BlowupSequenceData X) (t' : BlowupSequenceData Y)
    (ht' : t'.length = 1) (q : t'.obj 1 ⟶ t.obj 1) :
    (j : ℕ) → j ≤ t'.toBlowupSequence.length → (t'.toBlowupSequence.modelOver j ⟶ t.toBlowupSequence.modelOver j)
  | 0, _ =>
      eqToHom (t'.toBlowupSequence_modelOver 0) ≫ (t'.isoZero.hom ≫ g ≫ t.isoZero.inv) ≫
        eqToHom (t.toBlowupSequence_modelOver 0).symm
  | 1, _ => eqToHom (t'.toBlowupSequence_modelOver 1) ≫ q ≫ eqToHom (t.toBlowupSequence_modelOver 1).symm
  | (_ + 2), h => absurd h (by rw [BlowupSequenceData.toBlowupSequence_length, ht']; omega)

private theorem single_step_length_eq {X Y : Scheme.{u}} (t : BlowupSequenceData X) (t' : BlowupSequenceData Y)
    (ht : t.length = 1) (ht' : t'.length = 1) : t'.toBlowupSequence.length = t.toBlowupSequence.length := by
  rw [BlowupSequenceData.toBlowupSequence_length, BlowupSequenceData.toBlowupSequence_length, ht', ht]

private theorem single_step_index_lt {X Y : Scheme.{u}} (t : BlowupSequenceData X) (t' : BlowupSequenceData Y)
    (ht : t.length = 1) (ht' : t'.length = 1) :
    ∀ j : ℕ, j < t'.toBlowupSequence.length → j < t.toBlowupSequence.length := by
  intro j hj
  rw [single_step_length_eq t t' ht ht'] at hj
  exact hj

private theorem single_step_index_lt_succ {Y : Scheme.{u}} (t' : BlowupSequenceData Y)
    (hLenOne : t'.length = 1) : ∀ j : ℕ, j < t'.toBlowupSequence.length → j < j + 1 :=
  fun j _ => Nat.lt_succ_self j

private theorem single_step_isPullback {X Y : Scheme.{u}} (g : Y ⟶ X) (t : BlowupSequenceData X)
    (t' : BlowupSequenceData Y) (_ht : t.length = 1) (ht' : t'.length = 1) (q : t'.obj 1 ⟶ t.obj 1)
    (hq : IsPullback q (t'.map 0) (t.map 0) (t'.isoZero.hom ≫ g ≫ t.isoZero.inv)) :
    ∀ (j : ℕ) (hj : j ≤ t'.toBlowupSequence.length),
      IsPullback (singleStepMap g t t' ht' q j hj) (t'.toBlowupSequence.structureMap2 j) (t.toBlowupSequence.structureMap2 j) g := by
  have hlen : t'.toBlowupSequence.length = 1 := by rw [BlowupSequenceData.toBlowupSequence_length, ht']
  have hZeroTerm : IsPullback (t'.isoZero.hom ≫ g ≫ t.isoZero.inv) t'.isoZero.hom
      t.isoZero.hom g := by
    have hsq : CommSq t'.isoZero.hom (t'.isoZero.hom ≫ g ≫ t.isoZero.inv) g t.isoZero.hom := by
      constructor
      simp
    exact (IsPullback.of_horiz_isIso hsq).flip
  have hsPos : t'.toBlowupSequence.structureMap2 0 = t'.isoZero.hom := by
    rw [BlowupSequenceData.toBlowupSequence_proj, BlowupSequenceData.proj_zero3]
  have hs0 : t.toBlowupSequence.structureMap2 0 = t.isoZero.hom := by
    rw [BlowupSequenceData.toBlowupSequence_proj, BlowupSequenceData.proj_zero3]
  have hSupport7 : t'.toBlowupSequence.structureMap2 1 = t'.map 0 ≫ t'.isoZero.hom := by
    rw [BlowupSequenceData.toBlowupSequence_proj]
    show t'.proj (0 + 1) = t'.map 0 ≫ t'.isoZero.hom
    rw [BlowupSequenceData.proj_succ, BlowupSequenceData.proj_zero3]
  have hs1 : t.toBlowupSequence.structureMap2 1 = t.map 0 ≫ t.isoZero.hom := by
    rw [BlowupSequenceData.toBlowupSequence_proj]
    show t.proj (0 + 1) = t.map 0 ≫ t.isoZero.hom
    rw [BlowupSequenceData.proj_succ, BlowupSequenceData.proj_zero3]
  intro j hj
  have hj1 : j = 0 ∨ j = 1 := by omega
  rcases hj1 with rfl | rfl
  · have hStepEq13 : singleStepMap g t t' ht' q 0 hj = t'.isoZero.hom ≫ g ≫ t.isoZero.inv :=
      (Category.id_comp ((t'.isoZero.hom ≫ g ≫ t.isoZero.inv) ≫
          eqToHom (t.toBlowupSequence_modelOver 0).symm)).trans
        (Category.comp_id (t'.isoZero.hom ≫ g ≫ t.isoZero.inv))
    rw [hStepEq13, hs0, hsPos]
    exact hZeroTerm
  · have hStepEq13 : singleStepMap g t t' ht' q 1 hj = q :=
      (Category.id_comp (q ≫ eqToHom (t.toBlowupSequence_modelOver 1).symm)).trans (Category.comp_id q)
    rw [hStepEq13, hs1, hSupport7]
    exact hq.paste_vert hZeroTerm

private theorem single_step_map_compat {X Y : Scheme.{u}} (g : Y ⟶ X) (t : BlowupSequenceData X)
    (t' : BlowupSequenceData Y) (_ht : t.length = 1) (ht' : t'.length = 1) (q : t'.obj 1 ⟶ t.obj 1)
    (hq : IsPullback q (t'.map 0) (t.map 0) (t'.isoZero.hom ≫ g ≫ t.isoZero.inv)) :
    ∀ (j : ℕ) (hj : j < t'.toBlowupSequence.length),
      t'.toBlowupSequence.stepMap2 j ≫ singleStepMap g t t' ht' q j (le_of_lt hj) =
        singleStepMap g t t' ht' q (j + 1) hj ≫
          t.toBlowupSequence.dropUnit (le_of_lt (single_step_index_lt_succ t' ht' j hj)) := by
  intro j hj
  have hlen : t'.toBlowupSequence.length = t'.length := t'.toBlowupSequence_length
  have hj0 : j = 0 := by omega
  subst hj0
  have h1 : t'.toBlowupSequence.stepMap2 0 = t'.map 0 := t'.toBlowupSequence_stepMap 0
  have h2 : t.toBlowupSequence.dropUnit (le_of_lt (single_step_index_lt_succ t' ht' 0 hj)) = t.map 0 :=
    (t.toBlowupSequence.step_eq_transition 0).symm.trans (t.toBlowupSequence_stepMap 0)
  rw [h1, h2]
  show t'.map 0 ≫ (𝟙 (t'.obj 0) ≫ (t'.isoZero.hom ≫ g ≫ t.isoZero.inv) ≫ 𝟙 (t.obj 0)) =
    (𝟙 (t'.obj 1) ≫ q ≫ 𝟙 (t.obj 1)) ≫ t.map 0
  simp only [Category.id_comp, Category.comp_id]
  exact hq.w.symm

private theorem single_step_center_comap {X Y : Scheme.{u}} (g : Y ⟶ X) (t : BlowupSequenceData X)
    (t' : BlowupSequenceData Y) (_ht : t.length = 1) (ht' : t'.length = 1) (q : t'.obj 1 ⟶ t.obj 1)
    (hCenterEq4 : t'.center 0 = (t.center 0).comap (t'.isoZero.hom ≫ g ≫ t.isoZero.inv)) :
    ∀ (j : ℕ) (hj : j < t'.toBlowupSequence.length),
      t'.toBlowupSequence.center j = (t.toBlowupSequence.center j).comap (singleStepMap g t t' ht' q j (le_of_lt hj)) := by
  have hlen : t'.toBlowupSequence.length = 1 := by rw [BlowupSequenceData.toBlowupSequence_length, ht']
  intro j hj
  have hj0 : j = 0 := by omega
  subst hj0
  have hStepEq13 : singleStepMap g t t' ht' q 0 (le_of_lt hj) =
      t'.isoZero.hom ≫ g ≫ t.isoZero.inv :=
    (Category.id_comp ((t'.isoZero.hom ≫ g ≫ t.isoZero.inv) ≫
        eqToHom (t.toBlowupSequence_modelOver 0).symm)).trans
      (Category.comp_id (t'.isoZero.hom ≫ g ≫ t.isoZero.inv))
  rw [hStepEq13, BlowupSequenceData.toBlowupSequence_center, BlowupSequenceData.toBlowupSequence_center]
  exact hCenterEq4

private theorem single_step_center_ne_top {Y : Scheme.{u}} (t' : BlowupSequenceData Y)
    (ht' : t'.length = 1) (hNonzero : t'.center 0 ≠ ⊤) :
    ∀ j : ℕ, j < t'.toBlowupSequence.length → t'.toBlowupSequence.center j ≠ ⊤ := by
  have hlen : t'.toBlowupSequence.length = 1 := by rw [BlowupSequenceData.toBlowupSequence_length, ht']
  intro j hj
  rw [hlen] at hj
  have hj0 : j = 0 := by omega
  subst hj0
  rw [BlowupSequenceData.toBlowupSequence_center]
  exact hNonzero

private theorem single_step_omitted {X Y : Scheme.{u}} (g : Y ⟶ X) (t : BlowupSequenceData X)
    (t' : BlowupSequenceData Y) (ht : t.length = 1) (ht' : t'.length = 1) :
    ∀ i : ℕ, i < t.toBlowupSequence.length → (∀ j : ℕ, j < t'.toBlowupSequence.length → j ≠ i) →
      ∀ z : ↥(t.toBlowupSequence.modelOver i), z ∈ (t.toBlowupSequence.center i).support →
        ∀ x' : ↥Y, g.base x' ≠ (t.toBlowupSequence.structureMap2 i).base z := by
  have hlen : t.toBlowupSequence.length = 1 := t.toBlowupSequence_length.trans ht
  have hlen' : t'.toBlowupSequence.length = 1 := t'.toBlowupSequence_length.trans ht'
  intro i hi hGapIdx
  have hiBound3 : i = 0 := by omega
  have h0 : (0 : ℕ) < t'.toBlowupSequence.length := by omega
  exact absurd hiBound3.symm (hGapIdx 0 h0)

def ofSingleStep {X Y : Scheme.{u}} (g : Y ⟶ X) (t : BlowupSequenceData X) (t' : BlowupSequenceData Y)
    (ht : t.length = 1) (ht' : t'.length = 1) (q : t'.obj 1 ⟶ t.obj 1)
    (hq : IsPullback q (t'.map 0) (t.map 0) (t'.isoZero.hom ≫ g ≫ t.isoZero.inv))
    (hCenterEq4 : t'.center 0 = (t.center 0).comap (t'.isoZero.hom ≫ g ≫ t.isoZero.inv))
    (hNonzero : t'.center 0 ≠ ⊤) :
    ReindexedPullbackData g t'.toBlowupSequence t.toBlowupSequence where
  idx := fun j => j
  map := singleStepMap g t t' ht' q
  lenEq := single_step_length_eq t t' ht ht'
  idxZero := single_step_index_lt t t' ht ht'
  monoStep := single_step_index_lt_succ t' ht'
  isPullback := single_step_isPullback g t t' ht ht' q hq
  step := single_step_map_compat g t t' ht ht' q hq
  centerComap := single_step_center_comap g t t' ht ht' q hCenterEq4
  center_ne_top_of_open_compat := single_step_center_ne_top t' ht' hNonzero
  omitted := single_step_omitted g t t' ht ht'

end PullbackLemmas

theorem comap_eq_top_of_avoids_support2 {X Y T : Scheme.{u}} (g : Y ⟶ X) (π : T ⟶ X)
    (I : T.IdealSheafData)
    (hVanish8 : ∀ z : ↥T, z ∈ I.support → ∀ y : ↥Y, g.base y ≠ π.base z)
    (u : Y ⟶ T) (hu : IsPullback u (𝟙 Y) π g) : I.comap u = ⊤ := by
  have hcomm : u ≫ π = g := by
    have h := hu.w
    rwa [Category.id_comp] at h
  have hb : ∀ y : ↥Y, π.base (u.base y) = g.base y := by
    intro y
    have h1 : (u ≫ π).base y = g.base y := by rw [hcomm]
    simpa using h1
  have hsupp : (I.comap u).support = ⊥ := by
    rw [Scheme.IdealSheafData.support_comap]
    refine le_antisymm ?_ bot_le
    intro y hy
    have hz : u.base y ∈ I.support := hy
    exact absurd (hb y).symm (hVanish8 (u.base y) hz y)
  exact (Scheme.IdealSheafData.support_eq_bot_iff _).mp hsupp

section SupportedOnSlots

private def SupportedOnSlots {X Y : Scheme.{u}} (g : Y ⟶ X) (t : BlowupSequenceData X) : Prop :=
  ∀ i : ℕ, i < t.length → ∀ z : ↥(t.obj i), z ∈ (t.center i).support →
    ∀ y : ↥Y, g.base y ≠ (t.proj i).base z

private theorem isIso_pullback_snd_of_flat_avoidance {X Y : Scheme.{u}} (g : Y ⟶ X) [AlgebraicGeometry.Flat g]
    (t : BlowupSequenceData X) (hVanish8 : SupportedOnSlots g t) (i : ℕ) (hi : i < t.length) (u : Y ⟶ t.obj i)
    (hu : IsPullback u (𝟙 Y) (t.proj i) g) : IsIso (pullback.snd (t.map i) u) := by
  have hB : isBlowup (t.map i) (t.center i) := t.stepSpec i hi
  have htop : (t.center i).comap u = ⊤ :=
    comap_eq_top_of_avoids_support2 g (t.proj i) (t.center i) (hVanish8 i hi) u hu
  have hCartier3 : isEffectiveCartierIdeal ((t.center i).comap u) := by
    rw [htop]
    exact isCartier_top Y
  obtain ⟨k, hk, -⟩ := hB.existsUnique_lift Y u hCartier3
  have hw : k ≫ t.map i = 𝟙 Y ≫ u := by rw [hk, Category.id_comp]
  have hPullIdeal : isEffectiveCartierIdeal ((t.center i).comap (pullback.snd (t.map i) u ≫ u)) := by
    have hc : (t.center i).comap (pullback.snd (t.map i) u ≫ u) =
        ((t.center i).comap u).comap (pullback.snd (t.map i) u) := by
      simp [Scheme.IdealSheafData.comap_comp]
    rw [hc, htop]
    exact isCartier_comap_top _
  refine ⟨⟨pullback.lift k (𝟙 Y) hw, ?_, ?_⟩⟩
  · apply pullback.hom_ext
    · rw [Category.assoc, pullback.lift_fst, Category.id_comp]
      refine hB.generic_point_ext hPullIdeal ?_ pullback.condition
      rw [Category.assoc, hk]
    · rw [Category.assoc, pullback.lift_snd, Category.comp_id, Category.id_comp]
  · rw [pullback.lift_snd]

private noncomputable def flatAvoidanceSuccLift {X Y : Scheme.{u}} (g : Y ⟶ X) [AlgebraicGeometry.Flat g]
    (t : BlowupSequenceData X) (hVanish8 : SupportedOnSlots g t) (i : ℕ) (hi : i < t.length) (u : Y ⟶ t.obj i)
    (hu : IsPullback u (𝟙 Y) (t.proj i) g) : Y ⟶ t.obj (i + 1) :=
  letI := isIso_pullback_snd_of_flat_avoidance g t hVanish8 i hi u hu
  inv (pullback.snd (t.map i) u) ≫ pullback.fst (t.map i) u

private theorem flat_avoidance_succ_isPullback {X Y : Scheme.{u}} (g : Y ⟶ X) [AlgebraicGeometry.Flat g]
    (t : BlowupSequenceData X) (hVanish8 : SupportedOnSlots g t) (i : ℕ) (hi : i < t.length) (u : Y ⟶ t.obj i)
    (hu : IsPullback u (𝟙 Y) (t.proj i) g) :
    IsPullback (flatAvoidanceSuccLift g t hVanish8 i hi u hu) (𝟙 Y) (t.proj (i + 1)) g := by
  have hiso : IsIso (pullback.snd (t.map i) u) := isIso_pullback_snd_of_flat_avoidance g t hVanish8 i hi u hu
  have hsq : IsPullback (inv (pullback.snd (t.map i) u) ≫ pullback.fst (t.map i) u) (𝟙 Y)
      (t.map i) u := by
    refine IsPullback.of_iso_pullback ⟨?_⟩ (asIso (pullback.snd (t.map i) u)).symm ?_ ?_
    · rw [Category.assoc, pullback.condition, IsIso.inv_hom_id_assoc, Category.id_comp]
    · simp
    · simp
  have hPaste := hsq.paste_vert hu
  simp only [Category.comp_id] at hPaste
  rw [BlowupSequenceData.proj_succ]
  exact hPaste

private theorem zero_stage_isPullback {X Y : Scheme.{u}} (g : Y ⟶ X) (t : BlowupSequenceData X) :
    IsPullback (g ≫ t.isoZero.inv) (𝟙 Y) (t.proj 0) g := by
  have hiso : IsIso (t.proj 0) := by
    rw [t.proj_zero3]
    infer_instance
  have hsq : CommSq (𝟙 Y) (g ≫ t.isoZero.inv) g (t.proj 0) := by
    constructor
    simp [t.proj_zero3]
  exact (IsPullback.of_horiz_isIso hsq).flip

private noncomputable def flatAvoidanceStageLift {X Y : Scheme.{u}} (g : Y ⟶ X) [AlgebraicGeometry.Flat g]
    (t : BlowupSequenceData X) (hVanish8 : SupportedOnSlots g t) :
    (i : ℕ) → i ≤ t.length → {u : Y ⟶ t.obj i // IsPullback u (𝟙 Y) (t.proj i) g}
  | 0, _ => ⟨g ≫ t.isoZero.inv, zero_stage_isPullback g t⟩
  | (i + 1), h =>
      let hi : i < t.length := by omega
      let clampedPred := flatAvoidanceStageLift g t hVanish8 i hi.le
      ⟨flatAvoidanceSuccLift g t hVanish8 i hi clampedPred.1 clampedPred.2, flat_avoidance_succ_isPullback g t hVanish8 i hi clampedPred.1 clampedPred.2⟩

private noncomputable def flatAvoidanceFinalLift {X Y : Scheme.{u}} (g : Y ⟶ X) [AlgebraicGeometry.Flat g]
    (t : BlowupSequenceData X) (hVanish8 : SupportedOnSlots g t) : Y ⟶ t.obj t.length :=
  (flatAvoidanceStageLift g t hVanish8 t.length le_rfl).1

private theorem empty_model_eq_obj_zero {Y : Scheme.{u}} (e : BlowupSequenceData Y) (he : e.length = 0) (j : ℕ)
    (hj : j ≤ e.toBlowupSequence.length) : e.toBlowupSequence.modelOver j = e.obj 0 := by
  have hlen : e.toBlowupSequence.length = 0 := e.toBlowupSequence_length.trans he
  have hj0 : j = 0 := by omega
  subst hj0
  exact e.toBlowupSequence_modelOver 0

private noncomputable def flatEmptySequenceMap {X Y : Scheme.{u}} (g : Y ⟶ X) [AlgebraicGeometry.Flat g]
    (t : BlowupSequenceData X) (hVanish8 : SupportedOnSlots g t) (e : BlowupSequenceData Y) (he : e.length = 0)
    (j : ℕ) (hj : j ≤ e.toBlowupSequence.length) : e.toBlowupSequence.modelOver j ⟶ t.toBlowupSequence.modelOver t.length :=
  eqToHom (empty_model_eq_obj_zero e he j hj) ≫ e.isoZero.hom ≫ flatAvoidanceFinalLift g t hVanish8 ≫
    eqToHom (t.toBlowupSequence_modelOver t.length).symm

private theorem length_eq_toBlowupSequence_length {X : Scheme.{u}} (t : BlowupSequenceData X) :
    t.length = t.toBlowupSequence.length := (t.toBlowupSequence_length).symm

private theorem empty_sequence_index_lt {X Y : Scheme.{u}} (t : BlowupSequenceData X) (e : BlowupSequenceData Y)
    (he : e.length = 0) : ∀ j : ℕ, j < e.toBlowupSequence.length → t.length < t.toBlowupSequence.length := by
  intro j hj
  rw [BlowupSequenceData.toBlowupSequence_length, he] at hj
  exact absurd hj (Nat.not_lt_zero j)

private theorem empty_sequence_index_strictMono {X Y : Scheme.{u}} (t : BlowupSequenceData X) (e : BlowupSequenceData Y)
    (he : e.length = 0) : ∀ j : ℕ, j < e.toBlowupSequence.length → t.length < t.length := by
  intro j hj
  rw [BlowupSequenceData.toBlowupSequence_length, he] at hj
  exact absurd hj (Nat.not_lt_zero j)

private theorem flat_empty_map_isPullback {X Y : Scheme.{u}} (g : Y ⟶ X) [AlgebraicGeometry.Flat g]
    (t : BlowupSequenceData X) (hVanish8 : SupportedOnSlots g t) (e : BlowupSequenceData Y) (he : e.length = 0) :
    ∀ (j : ℕ) (hj : j ≤ e.toBlowupSequence.length),
      IsPullback (flatEmptySequenceMap g t hVanish8 e he j hj) (e.toBlowupSequence.structureMap2 j)
        (t.toBlowupSequence.structureMap2 t.length) g := by
  have hlen : e.toBlowupSequence.length = 0 := e.toBlowupSequence_length.trans he
  intro j hj
  have hj0 : j = 0 := by omega
  subst hj0
  have hpb : IsPullback (flatAvoidanceFinalLift g t hVanish8) (𝟙 Y) (t.proj t.length) g :=
    (flatAvoidanceStageLift g t hVanish8 t.length le_rfl).2
  have hiso : IsPullback e.isoZero.hom e.isoZero.hom (𝟙 Y) (𝟙 Y) :=
    IsPullback.of_horiz_isIso ⟨rfl⟩
  have hcomp := hiso.paste_horiz hpb
  simp only [Category.id_comp] at hcomp
  have hStepEq13 : flatEmptySequenceMap g t hVanish8 e he 0 hj = e.isoZero.hom ≫ flatAvoidanceFinalLift g t hVanish8 := by
    show 𝟙 (e.obj 0) ≫ e.isoZero.hom ≫ flatAvoidanceFinalLift g t hVanish8 ≫ 𝟙 (t.obj t.length) =
      e.isoZero.hom ≫ flatAvoidanceFinalLift g t hVanish8
    simp
  have hs : e.toBlowupSequence.structureMap2 0 = e.isoZero.hom :=
    (e.toBlowupSequence_proj 0).trans e.proj_zero3
  have hf : t.toBlowupSequence.structureMap2 t.length = t.proj t.length := t.toBlowupSequence_proj t.length
  rw [hStepEq13, hs, hf]
  exact hcomp

private theorem flat_empty_map_step {X Y : Scheme.{u}} (g : Y ⟶ X) [AlgebraicGeometry.Flat g]
    (t : BlowupSequenceData X) (hVanish8 : SupportedOnSlots g t) (e : BlowupSequenceData Y) (he : e.length = 0) :
    ∀ (j : ℕ) (hj : j < e.toBlowupSequence.length),
      e.toBlowupSequence.stepMap2 j ≫ flatEmptySequenceMap g t hVanish8 e he j (le_of_lt hj) =
        flatEmptySequenceMap g t hVanish8 e he (j + 1) hj ≫
          t.toBlowupSequence.dropUnit (le_of_lt (empty_sequence_index_strictMono t e he j hj)) := by
  intro j hj
  have hlen : e.toBlowupSequence.length = 0 := e.toBlowupSequence_length.trans he
  exact absurd hj (by rw [hlen]; exact Nat.not_lt_zero j)

private theorem flat_empty_center_comap {X Y : Scheme.{u}} (g : Y ⟶ X) [AlgebraicGeometry.Flat g]
    (t : BlowupSequenceData X) (hVanish8 : SupportedOnSlots g t) (e : BlowupSequenceData Y) (he : e.length = 0) :
    ∀ (j : ℕ) (hj : j < e.toBlowupSequence.length),
      e.toBlowupSequence.center j =
        (t.toBlowupSequence.center t.length).comap (flatEmptySequenceMap g t hVanish8 e he j (le_of_lt hj)) := by
  have hlen : e.toBlowupSequence.length = 0 := e.toBlowupSequence_length.trans he
  intro j hj
  exact absurd hj (by omega)

private theorem empty_sequence_center_ne_top {Y : Scheme.{u}} (e : BlowupSequenceData Y) (he : e.length = 0) :
    ∀ j : ℕ, j < e.toBlowupSequence.length → e.toBlowupSequence.center j ≠ ⊤ := by
  intro j hj
  rw [BlowupSequenceData.toBlowupSequence_length, he] at hj
  exact absurd hj (Nat.not_lt_zero j)

private theorem empty_sequence_omitted {X Y : Scheme.{u}} (g : Y ⟶ X) (t : BlowupSequenceData X)
    (hVanish8 : SupportedOnSlots g t) (e : BlowupSequenceData Y) (hLengthZero2 : e.length = 0) :
    ∀ i : ℕ, i < t.toBlowupSequence.length → (∀ j : ℕ, j < e.toBlowupSequence.length → t.length ≠ i) →
      ∀ z : ↥(t.toBlowupSequence.modelOver i), z ∈ (t.toBlowupSequence.center i).support →
        ∀ x' : ↥Y, g.base x' ≠ (t.toBlowupSequence.structureMap2 i).base z := by
  intro i hi hSucc5 z hz x'
  have hi' : i < t.length := by
    rwa [BlowupSequenceData.toBlowupSequence_length] at hi
  have hz' : z ∈ (t.center i).support := by
    rwa [BlowupSequenceData.toBlowupSequence_center] at hz
  have hNonzero := hVanish8 i hi' z hz' x'
  rwa [BlowupSequenceData.toBlowupSequence_proj]

noncomputable def ofFlatAvoidance {X Y : Scheme.{u}} (g : Y ⟶ X) [AlgebraicGeometry.Flat g]
    (t : BlowupSequenceData X)
    (hVanish8 : ∀ i : ℕ, i < t.length → ∀ z : ↥(t.obj i), z ∈ (t.center i).support →
      ∀ y : ↥Y, g.base y ≠ (t.proj i).base z)
    (e : BlowupSequenceData Y) (he : e.length = 0) :
    ReindexedPullbackData g e.toBlowupSequence t.toBlowupSequence where
  idx := fun _ => t.length
  map := flatEmptySequenceMap g t hVanish8 e he
  lenEq := length_eq_toBlowupSequence_length t
  idxZero := empty_sequence_index_lt t e he
  monoStep := empty_sequence_index_strictMono t e he
  isPullback := flat_empty_map_isPullback g t hVanish8 e he
  step := flat_empty_map_step g t hVanish8 e he
  centerComap := flat_empty_center_comap g t hVanish8 e he
  center_ne_top_of_open_compat := empty_sequence_center_ne_top e he
  omitted := empty_sequence_omitted g t hVanish8 e he

end SupportedOnSlots

section Tail

private theorem model_eq_append_model_of_le {X' : Scheme.{u}} (s' : BlowupSequenceData X')
    (n : BlowupSequenceData (s'.obj s'.length)) (j : ℕ) (hj : j ≤ s'.toBlowupSequence.length) :
    s'.toBlowupSequence.modelOver j = (s'.append4 n).toBlowupSequence.modelOver j := by
  rw [BlowupSequenceData.toBlowupSequence_length] at hj
  rw [BlowupSequenceData.toBlowupSequence_modelOver s' j, BlowupSequenceData.toBlowupSequence_modelOver (s'.append4 n) j,
    BlowupSequenceData.append_obj_of_le s' n hj]

private theorem upper_tail_factor_le_quarter {X' : Scheme.{u}} (s' : BlowupSequenceData X')
    (n : BlowupSequenceData (s'.obj s'.length)) (hn : n.length = 0) (j : ℕ) (hj : j ≤ s'.toBlowupSequence.length) :
    j ≤ (s'.append4 n).toBlowupSequence.length := by
  rw [BlowupSequenceData.toBlowupSequence_length] at hj
  rw [BlowupSequenceData.toBlowupSequence_length, BlowupSequenceData.append_length, hn]
  omega

private noncomputable def tailCLM {X X' : Scheme.{u}} (φ : X' ⟶ X) (s' : BlowupSequenceData X')
    (s : BlowupSequence2 X) (n : BlowupSequenceData (s'.obj s'.length)) (hn : n.length = 0)
    (c : ReindexedPullbackData φ (s'.append4 n).toBlowupSequence s) (j : ℕ) (hj : j ≤ s'.toBlowupSequence.length) :
    s'.toBlowupSequence.modelOver j ⟶ s.modelOver (c.idx j) :=
  eqToHom (model_eq_append_model_of_le s' n j hj) ≫ c.map j (upper_tail_factor_le_quarter s' n hn j hj)

private theorem drop_empty_tail_length_eq {X X' : Scheme.{u}} (φ : X' ⟶ X) (s' : BlowupSequenceData X')
    (s : BlowupSequence2 X) (n : BlowupSequenceData (s'.obj s'.length)) (hn : n.length = 0)
    (c : ReindexedPullbackData φ (s'.append4 n).toBlowupSequence s) : c.idx s'.toBlowupSequence.length = s.length := by
  have h1 : (s'.append4 n).toBlowupSequence.length = s'.toBlowupSequence.length := by
    rw [BlowupSequenceData.toBlowupSequence_length, BlowupSequenceData.toBlowupSequence_length, BlowupSequenceData.append_length, hn]
    omega
  rw [← h1]
  exact c.lenEq

private theorem drop_empty_tail_index_lt {X X' : Scheme.{u}} (φ : X' ⟶ X) (s' : BlowupSequenceData X')
    (s : BlowupSequence2 X) (n : BlowupSequenceData (s'.obj s'.length)) (hn : n.length = 0)
    (c : ReindexedPullbackData φ (s'.append4 n).toBlowupSequence s) :
    ∀ j : ℕ, j < s'.toBlowupSequence.length → c.idx j < s.length := by
  intro j hj
  rw [BlowupSequenceData.toBlowupSequence_length] at hj
  have h : j < (s'.append4 n).toBlowupSequence.length := by
    rw [BlowupSequenceData.toBlowupSequence_length, BlowupSequenceData.append_length, hn]
    omega
  exact c.idxZero j h

private theorem drop_empty_tail_index_lt_succ {X X' : Scheme.{u}} (φ : X' ⟶ X) (s' : BlowupSequenceData X')
    (s : BlowupSequence2 X) (n : BlowupSequenceData (s'.obj s'.length)) (hn : n.length = 0)
    (c : ReindexedPullbackData φ (s'.append4 n).toBlowupSequence s) :
    ∀ j : ℕ, j < s'.toBlowupSequence.length → c.idx j < c.idx (j + 1) := by
  intro j hj
  rw [BlowupSequenceData.toBlowupSequence_length] at hj
  refine c.monoStep j ?_
  rw [BlowupSequenceData.toBlowupSequence_length, BlowupSequenceData.append_length, hn]
  omega

private theorem eqToHom_cancel_assoc {A B C : Scheme.{u}} (h : A = B) (h' : B = A)
    (g : A ⟶ C) : eqToHom h ≫ eqToHom h' ≫ g = g := by
  subst h
  simp

private theorem eqToHom_append_proj {X' : Scheme.{u}} (s' : BlowupSequenceData X')
    (n : BlowupSequenceData (s'.obj s'.length)) (j : ℕ) (hj : j ≤ s'.toBlowupSequence.length) :
    eqToHom (model_eq_append_model_of_le s' n j hj) ≫ (s'.append4 n).toBlowupSequence.structureMap2 j = s'.toBlowupSequence.structureMap2 j := by
  have hjl : j ≤ s'.length := by rwa [BlowupSequenceData.toBlowupSequence_length] at hj
  have h1 : (s'.append4 n).toBlowupSequence.structureMap2 j = (s'.append4 n).proj j :=
    BlowupSequenceData.toBlowupSequence_proj (s'.append4 n) j
  have h2 : s'.toBlowupSequence.structureMap2 j = s'.proj j := BlowupSequenceData.toBlowupSequence_proj s' j
  rw [h1, h2, BlowupSequenceData.proj_append_of_le s' n hjl]
  exact eqToHom_cancel_assoc _ _ _

private theorem drop_empty_tail_isPullback {X X' : Scheme.{u}} (φ : X' ⟶ X) (s' : BlowupSequenceData X')
    (s : BlowupSequence2 X) (n : BlowupSequenceData (s'.obj s'.length)) (hn : n.length = 0)
    (c : ReindexedPullbackData φ (s'.append4 n).toBlowupSequence s) :
    ∀ (j : ℕ) (hj : j ≤ s'.toBlowupSequence.length),
      IsPullback (tailCLM φ s' s n hn c j hj) (s'.toBlowupSequence.structureMap2 j) (s.structureMap2 (c.idx j)) φ := by
  intro j hj
  have hc := c.isPullback j (upper_tail_factor_le_quarter s' n hn j hj)
  have hsq : CommSq (eqToHom (model_eq_append_model_of_le s' n j hj)) (s'.toBlowupSequence.structureMap2 j)
      ((s'.append4 n).toBlowupSequence.structureMap2 j) (𝟙 X') := by
    constructor
    rw [Category.comp_id]
    exact eqToHom_append_proj s' n j hj
  have hiso : IsPullback (eqToHom (model_eq_append_model_of_le s' n j hj)) (s'.toBlowupSequence.structureMap2 j)
      ((s'.append4 n).toBlowupSequence.structureMap2 j) (𝟙 X') := IsPullback.of_horiz_isIso hsq
  have hPaste := hiso.paste_horiz hc
  rw [Category.id_comp] at hPaste
  exact hPaste

private theorem eqToHom_comm_of_conjugate {A B A' B' : Scheme.{u}} (f : A ⟶ B) (f' : A' ⟶ B')
    (hA : A = A') (hB : B = B') (h : f' = eqToHom hA.symm ≫ f ≫ eqToHom hB) :
    f ≫ eqToHom hB = eqToHom hA ≫ f' := by
  subst hA
  subst hB
  simp only [eqToHom_refl, Category.id_comp, Category.comp_id] at h ⊢
  exact h.symm

private theorem hCompatible10 {X X' : Scheme.{u}} (φ : X' ⟶ X) (s' : BlowupSequenceData X')
    (s : BlowupSequence2 X) (n : BlowupSequenceData (s'.obj s'.length)) (hn : n.length = 0)
    (c : ReindexedPullbackData φ (s'.append4 n).toBlowupSequence s) :
    ∀ (j : ℕ) (hj : j < s'.toBlowupSequence.length),
      s'.toBlowupSequence.stepMap2 j ≫ tailCLM φ s' s n hn c j (le_of_lt hj) =
        tailCLM φ s' s n hn c (j + 1) hj ≫
          s.dropUnit (le_of_lt (drop_empty_tail_index_lt_succ φ s' s n hn c j hj)) := by
  intro j hj
  have hjl : j < s'.length := by rwa [BlowupSequenceData.toBlowupSequence_length] at hj
  have hjc : j < (s'.append4 n).toBlowupSequence.length := by
    rw [BlowupSequenceData.toBlowupSequence_length, BlowupSequenceData.append_length, hn]
    omega
  have hAux : s'.toBlowupSequence.stepMap2 j ≫ eqToHom (model_eq_append_model_of_le s' n j (le_of_lt hj)) =
      eqToHom (model_eq_append_model_of_le s' n (j + 1) hj) ≫ (s'.append4 n).toBlowupSequence.stepMap2 j := by
    refine eqToHom_comm_of_conjugate (s'.toBlowupSequence.stepMap2 j) ((s'.append4 n).toBlowupSequence.stepMap2 j)
      (model_eq_append_model_of_le s' n (j + 1) hj) (model_eq_append_model_of_le s' n j (le_of_lt hj)) ?_
    rw [BlowupSequenceData.toBlowupSequence_stepMap, BlowupSequenceData.toBlowupSequence_stepMap]
    exact BlowupSequenceData.append_map_of_lt s' n hjl
  have hStep17 : (s'.append4 n).toBlowupSequence.stepMap2 j ≫ c.map j (upper_tail_factor_le_quarter s' n hn j (le_of_lt hj)) =
      c.map (j + 1) (upper_tail_factor_le_quarter s' n hn (j + 1) hj) ≫
        s.dropUnit (le_of_lt (drop_empty_tail_index_lt_succ φ s' s n hn c j hj)) := c.step j hjc
  show s'.toBlowupSequence.stepMap2 j ≫
      eqToHom (model_eq_append_model_of_le s' n j (le_of_lt hj)) ≫ c.map j (upper_tail_factor_le_quarter s' n hn j (le_of_lt hj)) =
    (eqToHom (model_eq_append_model_of_le s' n (j + 1) hj) ≫ c.map (j + 1) (upper_tail_factor_le_quarter s' n hn (j + 1) hj)) ≫
      s.dropUnit (le_of_lt (drop_empty_tail_index_lt_succ φ s' s n hn c j hj))
  rw [← Category.assoc, hAux, Category.assoc, hStep17, Category.assoc]

private theorem comap_eqToHom_cancel {A B : Scheme.{u}} (h : A = B) (h' : B = A)
    (I : A.IdealSheafData) : (I.comap (eqToHom h')).comap (eqToHom h) = I := by
  subst h
  simp

private theorem drop_empty_tail_center_comap {X X' : Scheme.{u}} (φ : X' ⟶ X) (s' : BlowupSequenceData X')
    (s : BlowupSequence2 X) (n : BlowupSequenceData (s'.obj s'.length)) (hn : n.length = 0)
    (c : ReindexedPullbackData φ (s'.append4 n).toBlowupSequence s) :
    ∀ (j : ℕ) (hj : j < s'.toBlowupSequence.length),
      s'.toBlowupSequence.center j = (s.center (c.idx j)).comap (tailCLM φ s' s n hn c j (le_of_lt hj)) := by
  intro j hj
  have hjl : j < s'.length := by rwa [BlowupSequenceData.toBlowupSequence_length] at hj
  have hj' : j < (s'.append4 n).toBlowupSequence.length := by
    rw [BlowupSequenceData.toBlowupSequence_length, BlowupSequenceData.append_length, hn]
    omega
  have hc : (s'.append4 n).toBlowupSequence.center j =
      (s.center (c.idx j)).comap (c.map j (upper_tail_factor_le_quarter s' n hn j (le_of_lt hj))) :=
    c.centerComap j hj'
  show s'.toBlowupSequence.center j =
      (s.center (c.idx j)).comap
        (eqToHom (model_eq_append_model_of_le s' n j (le_of_lt hj)) ≫ c.map j (upper_tail_factor_le_quarter s' n hn j (le_of_lt hj)))
  rw [Scheme.IdealSheafData.comap_comp, ← hc, BlowupSequenceData.toBlowupSequence_center s' j,
    BlowupSequenceData.toBlowupSequence_center (s'.append4 n) j, BlowupSequenceData.append_center_of_lt s' n hjl]
  exact (comap_eqToHom_cancel _ _ _).symm

private theorem drop_empty_tail_center_ne_top {X X' : Scheme.{u}} (φ : X' ⟶ X) (s' : BlowupSequenceData X')
    (s : BlowupSequence2 X) (n : BlowupSequenceData (s'.obj s'.length)) (hn : n.length = 0)
    (c : ReindexedPullbackData φ (s'.append4 n).toBlowupSequence s) :
    ∀ j : ℕ, j < s'.toBlowupSequence.length → s'.toBlowupSequence.center j ≠ ⊤ := by
  intro j hj
  have hjl : j < s'.length := by rwa [BlowupSequenceData.toBlowupSequence_length] at hj
  have hjc : j < (s'.append4 n).toBlowupSequence.length := by
    rw [BlowupSequenceData.toBlowupSequence_length, BlowupSequenceData.append_length, hn]
    omega
  have hNonzero := c.center_ne_top_of_open_compat j hjc
  rw [BlowupSequenceData.toBlowupSequence_center, BlowupSequenceData.append_center_of_lt s' n hjl] at hNonzero
  rw [BlowupSequenceData.toBlowupSequence_center]
  intro htop
  rw [htop] at hNonzero
  exact hNonzero (Scheme.IdealSheafData.comap_top _)

private theorem drop_empty_tail_omitted {X X' : Scheme.{u}} (φ : X' ⟶ X) (s' : BlowupSequenceData X')
    (s : BlowupSequence2 X) (n : BlowupSequenceData (s'.obj s'.length)) (hn : n.length = 0)
    (c : ReindexedPullbackData φ (s'.append4 n).toBlowupSequence s) :
    ∀ i : ℕ, i < s.length → (∀ j : ℕ, j < s'.toBlowupSequence.length → c.idx j ≠ i) →
      ∀ z : ↥(s.modelOver i), z ∈ (s.center i).support →
        ∀ x' : ↥X', φ.base x' ≠ (s.structureMap2 i).base z := by
  intro i hi hGapIdx
  refine c.omitted i hi ?_
  intro j hj
  refine hGapIdx j ?_
  rw [BlowupSequenceData.toBlowupSequence_length, BlowupSequenceData.append_length, hn] at hj
  rw [BlowupSequenceData.toBlowupSequence_length]
  omega

noncomputable def dropEmptySourceTail {X X' : Scheme.{u}} (φ : X' ⟶ X) (s' : BlowupSequenceData X')
    (s : BlowupSequence2 X) (n : BlowupSequenceData (s'.obj s'.length)) (hn : n.length = 0)
    (c : ReindexedPullbackData φ (s'.append4 n).toBlowupSequence s) :
    ReindexedPullbackData φ s'.toBlowupSequence s where
  idx := c.idx
  map := tailCLM φ s' s n hn c
  lenEq := drop_empty_tail_length_eq φ s' s n hn c
  idxZero := drop_empty_tail_index_lt φ s' s n hn c
  monoStep := drop_empty_tail_index_lt_succ φ s' s n hn c
  isPullback := drop_empty_tail_isPullback φ s' s n hn c
  step := hCompatible10 φ s' s n hn c
  centerComap := drop_empty_tail_center_comap φ s' s n hn c
  center_ne_top_of_open_compat := drop_empty_tail_center_ne_top φ s' s n hn c
  omitted := drop_empty_tail_omitted φ s' s n hn c

end Tail

section Lifts

theorem isIso_pullback_snd_of_comap_top {Y T T' : Scheme.{u}} {π : T' ⟶ T}
    {I : T.IdealSheafData} (hB : isBlowup π I) (u : Y ⟶ T) (htop : I.comap u = ⊤) :
    IsIso (pullback.snd π u) := by
  have hCartier3 : isEffectiveCartierIdeal (I.comap u) := by
    rw [htop]
    exact isCartier_top Y
  obtain ⟨k, hk, -⟩ := hB.existsUnique_lift Y u hCartier3
  have hw : k ≫ π = 𝟙 Y ≫ u := by rw [hk, Category.id_comp]
  have hPullIdeal : isEffectiveCartierIdeal (I.comap (pullback.snd π u ≫ u)) := by
    have hc : I.comap (pullback.snd π u ≫ u) = (I.comap u).comap (pullback.snd π u) := by
      simp [Scheme.IdealSheafData.comap_comp]
    rw [hc, htop]
    exact isCartier_comap_top _
  refine ⟨⟨pullback.lift k (𝟙 Y) hw, ?_, ?_⟩⟩
  · apply pullback.hom_ext
    · rw [Category.assoc, pullback.lift_fst, Category.id_comp]
      refine hB.generic_point_ext hPullIdeal ?_ pullback.condition
      rw [Category.assoc, hk]
    · rw [Category.assoc, pullback.lift_snd, Category.comp_id, Category.id_comp]
  · rw [pullback.lift_snd]

theorem exists_blowup_lift_of_comap_top {Y T T' : Scheme.{u}} {π : T' ⟶ T}
    {I : T.IdealSheafData} (hB : isBlowup π I) (u : Y ⟶ T) (htop : I.comap u = ⊤) :
    ∃ v : Y ⟶ T', IsPullback v (𝟙 Y) π u ∧ v ≫ π = u := by
  have hiso : IsIso (pullback.snd π u) := isIso_pullback_snd_of_comap_top hB u htop
  refine ⟨inv (pullback.snd π u) ≫ pullback.fst π u, ?_, ?_⟩
  · refine IsPullback.of_iso_pullback ⟨?_⟩ (asIso (pullback.snd π u)).symm ?_ ?_
    · rw [Category.assoc, pullback.condition, IsIso.inv_hom_id_assoc, Category.id_comp]
    · simp
    · simp
  · rw [Category.assoc, pullback.condition, IsIso.inv_hom_id_assoc]

theorem exists_succ_lift_of_comap_top {X Y : Scheme.{u}} (g : Y ⟶ X)
    (t : BlowupSequenceData X) (i : ℕ) (hi : i < t.length) (u : Y ⟶ t.obj i)
    (hu : IsPullback u (𝟙 Y) (t.proj i) g) (htop : (t.center i).comap u = ⊤) :
    ∃ v : Y ⟶ t.obj (i + 1), IsPullback v (𝟙 Y) (t.proj (i + 1)) g ∧ v ≫ t.map i = u := by
  obtain ⟨v, hWitness, hvc⟩ := exists_blowup_lift_of_comap_top (t.stepSpec i hi) u htop
  refine ⟨v, ?_, hvc⟩
  have hPaste := hWitness.paste_vert hu
  simp only [Category.comp_id] at hPaste
  rw [BlowupSequenceData.proj_succ]
  exact hPaste

theorem exists_stage_lift_of_comap_top {X Y : Scheme.{u}} (g : Y ⟶ X) (t : BlowupSequenceData X)
    (h : ∀ i : ℕ, i < t.length → ∀ u : Y ⟶ t.obj i, IsPullback u (𝟙 Y) (t.proj i) g →
      (t.center i).comap u = ⊤) :
    ∀ i : ℕ, i ≤ t.length → ∃ u : Y ⟶ t.obj i, IsPullback u (𝟙 Y) (t.proj i) g := by
  intro i
  induction i with
  | zero =>
      intro _
      exact ⟨g ≫ t.isoZero.inv, zero_stage_isPullback g t⟩
  | succ i ih =>
      intro hi
      have hi' : i < t.length := by omega
      obtain ⟨u, hu⟩ := ih (le_of_lt hi')
      obtain ⟨v, hWitness, -⟩ :=
        exists_succ_lift_of_comap_top g t i hi' u hu (h i hi' u hu)
      exact ⟨v, hWitness⟩

theorem exists_stage_lift_of_flat_avoidance {X Y : Scheme.{u}} (g : Y ⟶ X) [AlgebraicGeometry.Flat g]
    (t : BlowupSequenceData X)
    (hVanish8 : ∀ i : ℕ, i < t.length → ∀ z : ↥(t.obj i), z ∈ (t.center i).support →
      ∀ y : ↥Y, g.base y ≠ (t.proj i).base z) :
    ∀ i : ℕ, i ≤ t.length → ∃ u : Y ⟶ t.obj i, IsPullback u (𝟙 Y) (t.proj i) g := by
  intro i hi
  exact ⟨(flatAvoidanceStageLift g t hVanish8 i hi).1, (flatAvoidanceStageLift g t hVanish8 i hi).2⟩

theorem avoids_support_of_comap_eq_top {X Y T : Scheme.{u}} (g : Y ⟶ X) (π : T ⟶ X)
    (I : T.IdealSheafData) (u : Y ⟶ T) (hu : IsPullback u (𝟙 Y) π g)
    (htop : I.comap u = ⊤) :
    ∀ z : ↥T, z ∈ I.support → ∀ y : ↥Y, g.base y ≠ π.base z := by
  intro z hz y hy
  obtain ⟨w, hw1, -⟩ := Scheme.Pullback.exists_preimage_pullback z y hy.symm
  have h5 : (hu.isoPullback.inv ≫ u).base w = (pullback.fst π g).base w :=
    congrArg (fun f : pullback π g ⟶ T => f.base w) hu.isoPullback_inv_fst
  have h4 : u.base (hu.isoPullback.inv.base w) = z :=
    ((comp_base_apply2 hu.isoPullback.inv u w).symm.trans h5).trans hw1
  have hmem : hu.isoPullback.inv.base w ∈ (I.comap u).support :=
    Scheme.IdealSheafData.mem_support_comap_iff.mpr (by rw [h4]; exact hz)
  have hsupp : (I.comap u).support = ⊥ :=
    (Scheme.IdealSheafData.support_eq_bot_iff _).mpr htop
  rw [hsupp] at hmem
  have hMem7 : hu.isoPullback.inv.base w ∈ ((⊥ : TopologicalSpace.Closeds ↥Y) : Set ↥Y) := hmem
  rw [TopologicalSpace.Closeds.coe_bot] at hMem7
  simp at hMem7

theorem avoids_centers_of_exists_comap_top {X Y : Scheme.{u}} (g : Y ⟶ X) (t : BlowupSequenceData X)
    (h : ∀ i : ℕ, i < t.length → ∃ u : Y ⟶ t.obj i, IsPullback u (𝟙 Y) (t.proj i) g ∧
      (t.center i).comap u = ⊤) :
    ∀ i : ℕ, i < t.length → ∀ z : ↥(t.obj i), z ∈ (t.center i).support →
      ∀ y : ↥Y, g.base y ≠ (t.proj i).base z := by
  intro i hi
  obtain ⟨u, hu, htop⟩ := h i hi
  exact avoids_support_of_comap_eq_top g (t.proj i) (t.center i) u hu htop

theorem avoids_centers_of_forall_comap_top {X Y : Scheme.{u}} (g : Y ⟶ X) (t : BlowupSequenceData X)
    (h : ∀ i : ℕ, i < t.length → ∀ u : Y ⟶ t.obj i, IsPullback u (𝟙 Y) (t.proj i) g →
      (t.center i).comap u = ⊤) :
    ∀ i : ℕ, i < t.length → ∀ z : ↥(t.obj i), z ∈ (t.center i).support →
      ∀ y : ↥Y, g.base y ≠ (t.proj i).base z := by
  refine avoids_centers_of_exists_comap_top g t ?_
  intro i hi
  obtain ⟨u, hu⟩ := exists_stage_lift_of_comap_top g t h i (le_of_lt hi)
  exact ⟨u, hu, h i hi u hu⟩

end Lifts

section BoundaryLemmas

private theorem exists_append_tail_support_point {X : Scheme.{u}} (s : BlowupSequenceData X)
    (n : BlowupSequenceData (s.obj s.length)) :
    ∀ (i : ℕ) (z : ↥(n.obj i)), z ∈ (n.center i).support →
      ∃ z' : ↥((s.append4 n).obj (s.length + i)),
        z' ∈ ((s.append4 n).center (s.length + i)).support ∧
          ((s.append4 n).proj (s.length + i)).base z' =
            (s.proj s.length).base ((n.proj i).base z) := by
  intro i
  rcases Nat.eq_zero_or_pos i with rfl | hPos31
  · intro z hz
    simp only [Nat.add_zero]
    have hh : (s.append4 n).obj s.length = s.obj s.length :=
      BlowupSequenceData.append_obj_of_le s n (le_refl s.length)
    refine ⟨(eqToHom hh.symm).base (n.isoZero.hom.base z), ?_, ?_⟩
    · rw [BlowupSequenceData.append_center_at_length]
      refine Scheme.IdealSheafData.mem_support_comap_iff.mpr ?_
      rw [eqToHom_base_trans, eqToHom_base_self]
      refine Scheme.IdealSheafData.mem_support_comap_iff.mpr ?_
      rw [iso_inv_base_hom_base]
      exact hz
    · rw [BlowupSequenceData.proj_append_of_le s n (le_refl s.length), comp_base_apply2,
        eqToHom_base_trans, eqToHom_base_self, BlowupSequenceData.proj_zero3]
  · obtain ⟨k, rfl⟩ : ∃ k : ℕ, i = k + 1 := ⟨i - 1, by omega⟩
    intro z hz
    have hgt : s.length < s.length + (k + 1) := by omega
    have h1 : (s.append4 n).obj (s.length + (k + 1)) =
        n.obj (s.length + (k + 1) - s.length) := BlowupSequenceData.append_obj_of_gt s n hgt
    have hsub : s.length + (k + 1) - s.length = k + 1 := by omega
    have hobj : n.obj (k + 1) = (s.append4 n).obj (s.length + (k + 1)) := by
      rw [h1, hsub]
    refine ⟨(eqToHom hobj).base z, ?_, ?_⟩
    · rw [BlowupSequenceData.append_center_of_gt s n hgt]
      refine Scheme.IdealSheafData.mem_support_comap_iff.mpr ?_
      rw [eqToHom_base_trans]
      exact eqToHom_mem_center_support n hsub.symm _ z hz
    · rw [BlowupSequenceData.proj_append_of_gt s n hgt, comp_base_apply2, comp_base_apply2,
        eqToHom_base_trans, proj_base_eqToHom n hsub.symm]

private theorem final_map_avoids_tail_centers {X X' : Scheme.{u}} (φ : X' ⟶ X) (s' : BlowupSequenceData X')
    (s : BlowupSequenceData X) (n : BlowupSequenceData (s.obj s.length))
    (c : ReindexedPullbackData φ s'.toBlowupSequence s.toBlowupSequence)
    (hGapIdx : ∀ i : ℕ, s.length ≤ i → i < s.length + n.length →
      ∀ z : ↥((s.append4 n).obj i), z ∈ ((s.append4 n).center i).support →
        ∀ x' : ↥X', φ.base x' ≠ ((s.append4 n).proj i).base z) :
    SupportedOnSlots c.finalMap n := by
  intro i hi z hz y hyComb
  obtain ⟨z', hz', hp⟩ := exists_append_tail_support_point s n i z hz
  have hst : s.toBlowupSequence.structureMap2 s.toBlowupSequence.length = s.proj s.length :=
    BlowupSequenceData.toBlowupSequence_proj s s.length
  have hw : c.finalMap ≫ s.toBlowupSequence.structureMap2 s.toBlowupSequence.length
      = s'.toBlowupSequence.structureMap2 s'.toBlowupSequence.length ≫ φ := c.is_pullback_final_map.w
  have h0 := congrArg (fun f : s'.toBlowupSequence.modelOver s'.toBlowupSequence.length ⟶ X => f.base y) hw
  have hA := comp_base_apply2 c.finalMap (s.toBlowupSequence.structureMap2 s.toBlowupSequence.length) y
  have hB := comp_base_apply2 (s'.toBlowupSequence.structureMap2 s'.toBlowupSequence.length) φ y
  have h1 : (s.toBlowupSequence.structureMap2 s.toBlowupSequence.length).base (c.finalMap.base y)
      = φ.base ((s'.toBlowupSequence.structureMap2 s'.toBlowupSequence.length).base y) :=
    hA.symm.trans (h0.trans hB)
  have h3 : (s.toBlowupSequence.structureMap2 s.toBlowupSequence.length).base (c.finalMap.base y)
      = (s.proj s.length).base (c.finalMap.base y) :=
    congrArg (fun f : s.obj s.length ⟶ X => f.base (c.finalMap.base y)) hst
  refine hGapIdx (s.length + i) (Nat.le_add_right _ _) (by omega) z' hz'
      ((s'.toBlowupSequence.structureMap2 s'.toBlowupSequence.length).base y) ?_
  exact (h1.symm.trans h3).trans
    ((congrArg (fun w : ↥(s.obj s.length) => (s.proj s.length).base w) hyComb).trans hp.symm)

private theorem exists_final_lift_of_avoidance {X Y : Scheme.{u}} (g : Y ⟶ X) (t : BlowupSequenceData X)
    (hVanish8 : SupportedOnSlots g t) :
    ∃ u : Y ⟶ t.obj t.length, IsPullback u (𝟙 Y) (t.proj t.length) g :=
  exists_stage_lift_of_comap_top g t
    (fun i hi u hu => comap_eq_top_of_avoids_support2 g (t.proj i) (t.center i) (hVanish8 i hi) u hu)
    t.length le_rfl

private noncomputable def avoidanceFinalLift {X Y : Scheme.{u}} (g : Y ⟶ X) (t : BlowupSequenceData X)
    (hVanish8 : SupportedOnSlots g t) : Y ⟶ t.obj t.length :=
  (exists_final_lift_of_avoidance g t hVanish8).choose

private theorem avoidance_final_lift_isPullback {X Y : Scheme.{u}} (g : Y ⟶ X) (t : BlowupSequenceData X)
    (hVanish8 : SupportedOnSlots g t) :
    IsPullback (avoidanceFinalLift g t hVanish8) (𝟙 Y) (t.proj t.length) g :=
  (exists_final_lift_of_avoidance g t hVanish8).choose_spec

private noncomputable def emptySequenceMap {X Y : Scheme.{u}} (g : Y ⟶ X) (t : BlowupSequenceData X)
    (hVanish8 : SupportedOnSlots g t) (e : BlowupSequenceData Y) (he : e.length = 0)
    (j : ℕ) (hj : j ≤ e.toBlowupSequence.length) : e.toBlowupSequence.modelOver j ⟶ t.toBlowupSequence.modelOver t.length :=
  eqToHom (empty_model_eq_obj_zero e he j hj) ≫ e.isoZero.hom ≫ avoidanceFinalLift g t hVanish8 ≫
    eqToHom (t.toBlowupSequence_modelOver t.length).symm

private theorem empty_map_isPullback {X Y : Scheme.{u}} (g : Y ⟶ X) (t : BlowupSequenceData X)
    (hVanish8 : SupportedOnSlots g t) (e : BlowupSequenceData Y) (he : e.length = 0) :
    ∀ (j : ℕ) (hj : j ≤ e.toBlowupSequence.length),
      IsPullback (emptySequenceMap g t hVanish8 e he j hj) (e.toBlowupSequence.structureMap2 j)
        (t.toBlowupSequence.structureMap2 t.length) g := by
  have hlen : e.toBlowupSequence.length = 0 := e.toBlowupSequence_length.trans he
  intro j hj
  have hj0 : j = 0 := by omega
  subst hj0
  have hpb : IsPullback (avoidanceFinalLift g t hVanish8) (𝟙 Y) (t.proj t.length) g :=
    avoidance_final_lift_isPullback g t hVanish8
  have hiso : IsPullback e.isoZero.hom e.isoZero.hom (𝟙 Y) (𝟙 Y) :=
    IsPullback.of_horiz_isIso ⟨rfl⟩
  have hcomp := hiso.paste_horiz hpb
  simp only [Category.id_comp] at hcomp
  have hStepEq13 : emptySequenceMap g t hVanish8 e he 0 hj =
      e.isoZero.hom ≫ avoidanceFinalLift g t hVanish8 := by
    show 𝟙 (e.obj 0) ≫ e.isoZero.hom ≫ avoidanceFinalLift g t hVanish8 ≫ 𝟙 (t.obj t.length) =
      e.isoZero.hom ≫ avoidanceFinalLift g t hVanish8
    simp
  have hs : e.toBlowupSequence.structureMap2 0 = e.isoZero.hom :=
    (e.toBlowupSequence_proj 0).trans e.proj_zero3
  have hf : t.toBlowupSequence.structureMap2 t.length = t.proj t.length := t.toBlowupSequence_proj t.length
  rw [hStepEq13, hs, hf]
  exact hcomp

private theorem empty_map_step {X Y : Scheme.{u}} (g : Y ⟶ X) (t : BlowupSequenceData X)
    (hVanish8 : SupportedOnSlots g t) (e : BlowupSequenceData Y) (he : e.length = 0) :
    ∀ (j : ℕ) (hj : j < e.toBlowupSequence.length),
      e.toBlowupSequence.stepMap2 j ≫ emptySequenceMap g t hVanish8 e he j (le_of_lt hj) =
        emptySequenceMap g t hVanish8 e he (j + 1) hj ≫
          t.toBlowupSequence.dropUnit (le_of_lt (empty_sequence_index_strictMono t e he j hj)) := by
  intro j hj
  have hlen : e.toBlowupSequence.length = 0 := e.toBlowupSequence_length.trans he
  exact absurd hj (by rw [hlen]; exact Nat.not_lt_zero j)

private theorem empty_center_comap {X Y : Scheme.{u}} (g : Y ⟶ X) (t : BlowupSequenceData X)
    (hVanish8 : SupportedOnSlots g t) (e : BlowupSequenceData Y) (he : e.length = 0) :
    ∀ (j : ℕ) (hj : j < e.toBlowupSequence.length),
      e.toBlowupSequence.center j =
        (t.toBlowupSequence.center t.length).comap (emptySequenceMap g t hVanish8 e he j (le_of_lt hj)) := by
  have hlen : e.toBlowupSequence.length = 0 := e.toBlowupSequence_length.trans he
  intro j hj
  exact absurd hj (by omega)

private noncomputable def ofAvoidance {X Y : Scheme.{u}} (g : Y ⟶ X) (t : BlowupSequenceData X)
    (hVanish8 : SupportedOnSlots g t) (e : BlowupSequenceData Y) (he : e.length = 0) :
    ReindexedPullbackData g e.toBlowupSequence t.toBlowupSequence where
  idx := fun _ => t.length
  map := emptySequenceMap g t hVanish8 e he
  lenEq := length_eq_toBlowupSequence_length t
  idxZero := empty_sequence_index_lt t e he
  monoStep := empty_sequence_index_strictMono t e he
  isPullback := empty_map_isPullback g t hVanish8 e he
  step := empty_map_step g t hVanish8 e he
  centerComap := empty_center_comap g t hVanish8 e he
  center_ne_top_of_open_compat := empty_sequence_center_ne_top e he
  omitted := empty_sequence_omitted g t hVanish8 e he

theorem nonempty_append_of_avoids_tail {X X' : Scheme.{u}} (φ : X' ⟶ X) (s' : BlowupSequenceData X')
    (s : BlowupSequenceData X) (n : BlowupSequenceData (s.obj s.length))
    (c : ReindexedPullbackData φ s'.toBlowupSequence s.toBlowupSequence)
    (hGapIdx : ∀ i : ℕ, s.length ≤ i → i < s.length + n.length →
      ∀ z : ↥((s.append4 n).obj i), z ∈ ((s.append4 n).center i).support →
        ∀ x' : ↥X', φ.base x' ≠ ((s.append4 n).proj i).base z) :
    Nonempty (ReindexedPullbackData φ s'.toBlowupSequence (s.append4 n).toBlowupSequence) := by
  have hVanish8 : SupportedOnSlots c.finalMap n := final_map_avoids_tail_centers φ s' s n c hGapIdx
  have hE : (trivialData (s'.obj s'.length)).length = 0 :=
    trivialData_length (s'.obj s'.length)
  have e₀ : ReindexedPullbackData c.finalMap (trivialData (s'.obj s'.length)).toBlowupSequence n.toBlowupSequence :=
    ofAvoidance c.finalMap n hVanish8 (trivialData (s'.obj s'.length)) hE
  exact ⟨dropEmptySourceTail φ s' (s.append4 n).toBlowupSequence (trivialData (s'.obj s'.length)) hE
    (ReindexedPullbackData.append4 s n s' (trivialData (s'.obj s'.length)) c e₀)⟩

noncomputable def appendAvoidedTail {X X' : Scheme.{u}} (φ : X' ⟶ X) (s' : BlowupSequenceData X')
    (s : BlowupSequenceData X) (n : BlowupSequenceData (s.obj s.length))
    (c : ReindexedPullbackData φ s'.toBlowupSequence s.toBlowupSequence)
    (hGapIdx : ∀ i : ℕ, s.length ≤ i → i < s.length + n.length →
      ∀ z : ↥((s.append4 n).obj i), z ∈ ((s.append4 n).center i).support →
        ∀ x' : ↥X', φ.base x' ≠ ((s.append4 n).proj i).base z) :
    ReindexedPullbackData φ s'.toBlowupSequence (s.append4 n).toBlowupSequence :=
  (nonempty_append_of_avoids_tail φ s' s n c hGapIdx).some

end BoundaryLemmas

end ReindexedPullbackData

end SchemeGeometry

end
